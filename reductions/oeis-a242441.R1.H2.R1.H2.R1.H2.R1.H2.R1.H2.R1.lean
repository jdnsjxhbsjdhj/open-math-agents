import OMAReductions.R_oeis_a242441_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a242441.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2598 (cases in [2449, 2598]). -/

namespace OMA.R_oeis_a242441_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_2449 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2449 ∧ p.Prime ∧ p < 2449 ∧ k ^ 2 * p ≡ 1 [MOD 2449] :=
  ⟨6, 2381, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2450 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2450 ∧ p.Prime ∧ p < 2450 ∧ k ^ 2 * p ≡ 1 [MOD 2450] :=
  ⟨13, 29, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2451 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2451 ∧ p.Prime ∧ p < 2451 ∧ k ^ 2 * p ≡ 1 [MOD 2451] :=
  ⟨2, 613, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2452 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2452 ∧ p.Prime ∧ p < 2452 ∧ k ^ 2 * p ≡ 1 [MOD 2452] :=
  ⟨7, 1201, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2453 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2453 ∧ p.Prime ∧ p < 2453 ∧ k ^ 2 * p ≡ 1 [MOD 2453] :=
  ⟨18, 53, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2454 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2454 ∧ p.Prime ∧ p < 2454 ∧ k ^ 2 * p ≡ 1 [MOD 2454] :=
  ⟨7, 601, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2455 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2455 ∧ p.Prime ∧ p < 2455 ∧ k ^ 2 * p ≡ 1 [MOD 2455] :=
  ⟨4, 1381, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2456 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2456 ∧ p.Prime ∧ p < 2456 ∧ k ^ 2 * p ≡ 1 [MOD 2456] :=
  ⟨7, 401, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2457 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2457 ∧ p.Prime ∧ p < 2457 ∧ k ^ 2 * p ≡ 1 [MOD 2457] :=
  ⟨8, 883, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2458 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2458 ∧ p.Prime ∧ p < 2458 ∧ k ^ 2 * p ≡ 1 [MOD 2458] :=
  ⟨21, 1399, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2459 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2459 ∧ p.Prime ∧ p < 2459 ∧ k ^ 2 * p ≡ 1 [MOD 2459] :=
  ⟨3, 1093, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2460 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2460 ∧ p.Prime ∧ p < 2460 ∧ k ^ 2 * p ≡ 1 [MOD 2460] :=
  ⟨11, 61, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2461 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2461 ∧ p.Prime ∧ p < 2461 ∧ k ^ 2 * p ≡ 1 [MOD 2461] :=
  ⟨3, 547, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2462 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2462 ∧ p.Prime ∧ p < 2462 ∧ k ^ 2 * p ≡ 1 [MOD 2462] :=
  ⟨5, 197, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2463 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2463 ∧ p.Prime ∧ p < 2463 ∧ k ^ 2 * p ≡ 1 [MOD 2463] :=
  ⟨13, 787, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2464 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2464 ∧ p.Prime ∧ p < 2464 ∧ k ^ 2 * p ≡ 1 [MOD 2464] :=
  ⟨15, 449, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2465 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2465 ∧ p.Prime ∧ p < 2465 ∧ k ^ 2 * p ≡ 1 [MOD 2465] :=
  ⟨4, 2311, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2466 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2466 ∧ p.Prime ∧ p < 2466 ∧ k ^ 2 * p ≡ 1 [MOD 2466] :=
  ⟨5, 1381, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2467 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2467 ∧ p.Prime ∧ p < 2467 ∧ k ^ 2 * p ≡ 1 [MOD 2467] :=
  ⟨2, 617, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2468 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2468 ∧ p.Prime ∧ p < 2468 ∧ k ^ 2 * p ≡ 1 [MOD 2468] :=
  ⟨3, 1097, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2469 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2469 ∧ p.Prime ∧ p < 2469 ∧ k ^ 2 * p ≡ 1 [MOD 2469] :=
  ⟨4, 463, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2470 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2470 ∧ p.Prime ∧ p < 2470 ∧ k ^ 2 * p ≡ 1 [MOD 2470] :=
  ⟨7, 1109, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2471 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2471 ∧ p.Prime ∧ p < 2471 ∧ k ^ 2 * p ≡ 1 [MOD 2471] :=
  ⟨8, 1583, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2472 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2472 ∧ p.Prime ∧ p < 2472 ∧ k ^ 2 * p ≡ 1 [MOD 2472] :=
  ⟨7, 1009, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2473 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2473 ∧ p.Prime ∧ p < 2473 ∧ k ^ 2 * p ≡ 1 [MOD 2473] :=
  ⟨9, 977, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2474 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2474 ∧ p.Prime ∧ p < 2474 ∧ k ^ 2 * p ≡ 1 [MOD 2474] :=
  ⟨7, 101, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2475 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2475 ∧ p.Prime ∧ p < 2475 ∧ k ^ 2 * p ≡ 1 [MOD 2475] :=
  ⟨2, 619, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2476 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2476 ∧ p.Prime ∧ p < 2476 ∧ k ^ 2 * p ≡ 1 [MOD 2476] :=
  ⟨5, 2377, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2477 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2477 ∧ p.Prime ∧ p < 2477 ∧ k ^ 2 * p ≡ 1 [MOD 2477] :=
  ⟨11, 2129, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2478 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2478 ∧ p.Prime ∧ p < 2478 ∧ k ^ 2 * p ≡ 1 [MOD 2478] :=
  ⟨23, 2389, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2479 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2479 ∧ p.Prime ∧ p < 2479 ∧ k ^ 2 * p ≡ 1 [MOD 2479] :=
  ⟨6, 1997, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2480 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2480 ∧ p.Prime ∧ p < 2480 ∧ k ^ 2 * p ≡ 1 [MOD 2480] :=
  ⟨11, 41, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2481 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2481 ∧ p.Prime ∧ p < 2481 ∧ k ^ 2 * p ≡ 1 [MOD 2481] :=
  ⟨2, 1861, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2482 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2482 ∧ p.Prime ∧ p < 2482 ∧ k ^ 2 * p ≡ 1 [MOD 2482] :=
  ⟨13, 1733, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2483 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2483 ∧ p.Prime ∧ p < 2483 ∧ k ^ 2 * p ≡ 1 [MOD 2483] :=
  ⟨18, 1663, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2484 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2484 ∧ p.Prime ∧ p < 2484 ∧ k ^ 2 * p ≡ 1 [MOD 2484] :=
  ⟨5, 1093, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2485 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2485 ∧ p.Prime ∧ p < 2485 ∧ k ^ 2 * p ≡ 1 [MOD 2485] :=
  ⟨24, 151, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2486 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2486 ∧ p.Prime ∧ p < 2486 ∧ k ^ 2 * p ≡ 1 [MOD 2486] :=
  ⟨29, 1747, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2487 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2487 ∧ p.Prime ∧ p < 2487 ∧ k ^ 2 * p ≡ 1 [MOD 2487] :=
  ⟨4, 1399, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2488 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2488 ∧ p.Prime ∧ p < 2488 ∧ k ^ 2 * p ≡ 1 [MOD 2488] :=
  ⟨7, 457, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2489 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2489 ∧ p.Prime ∧ p < 2489 ∧ k ^ 2 * p ≡ 1 [MOD 2489] :=
  ⟨2, 1867, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2490 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2490 ∧ p.Prime ∧ p < 2490 ∧ k ^ 2 * p ≡ 1 [MOD 2490] :=
  ⟨13, 2269, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2491 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2491 ∧ p.Prime ∧ p < 2491 ∧ k ^ 2 * p ≡ 1 [MOD 2491] :=
  ⟨11, 947, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2492 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2492 ∧ p.Prime ∧ p < 2492 ∧ k ^ 2 * p ≡ 1 [MOD 2492] :=
  ⟨3, 277, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2493 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2493 ∧ p.Prime ∧ p < 2493 ∧ k ^ 2 * p ≡ 1 [MOD 2493] :=
  ⟨23, 2083, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2494 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2494 ∧ p.Prime ∧ p < 2494 ∧ k ^ 2 * p ≡ 1 [MOD 2494] :=
  ⟨7, 509, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2495 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2495 ∧ p.Prime ∧ p < 2495 ∧ k ^ 2 * p ≡ 1 [MOD 2495] :=
  ⟨3, 1109, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2496 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2496 ∧ p.Prime ∧ p < 2496 ∧ k ^ 2 * p ≡ 1 [MOD 2496] :=
  ⟨11, 1609, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2497 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2497 ∧ p.Prime ∧ p < 2497 ∧ k ^ 2 * p ≡ 1 [MOD 2497] :=
  ⟨2, 1873, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2498 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2498 ∧ p.Prime ∧ p < 2498 ∧ k ^ 2 * p ≡ 1 [MOD 2498] :=
  ⟨15, 977, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2499 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2499 ∧ p.Prime ∧ p < 2499 ∧ k ^ 2 * p ≡ 1 [MOD 2499] :=
  ⟨13, 1597, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2500 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2500 ∧ p.Prime ∧ p < 2500 ∧ k ^ 2 * p ≡ 1 [MOD 2500] :=
  ⟨17, 1609, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2501 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2501 ∧ p.Prime ∧ p < 2501 ∧ k ^ 2 * p ≡ 1 [MOD 2501] :=
  ⟨8, 1993, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2502 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2502 ∧ p.Prime ∧ p < 2502 ∧ k ^ 2 * p ≡ 1 [MOD 2502] :=
  ⟨5, 1201, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2503 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2503 ∧ p.Prime ∧ p < 2503 ∧ k ^ 2 * p ≡ 1 [MOD 2503] :=
  ⟨7, 613, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2504 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2504 ∧ p.Prime ∧ p < 2504 ∧ k ^ 2 * p ≡ 1 [MOD 2504] :=
  ⟨5, 601, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2505 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2505 ∧ p.Prime ∧ p < 2505 ∧ k ^ 2 * p ≡ 1 [MOD 2505] :=
  ⟨2, 1879, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2506 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2506 ∧ p.Prime ∧ p < 2506 ∧ k ^ 2 * p ≡ 1 [MOD 2506] :=
  ⟨3, 557, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2507 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2507 ∧ p.Prime ∧ p < 2507 ∧ k ^ 2 * p ≡ 1 [MOD 2507] :=
  ⟨6, 1741, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2508 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2508 ∧ p.Prime ∧ p < 2508 ∧ k ^ 2 * p ≡ 1 [MOD 2508] :=
  ⟨13, 2137, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2509 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2509 ∧ p.Prime ∧ p < 2509 ∧ k ^ 2 * p ≡ 1 [MOD 2509] :=
  ⟨17, 191, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2510 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2510 ∧ p.Prime ∧ p < 2510 ∧ k ^ 2 * p ≡ 1 [MOD 2510] :=
  ⟨9, 31, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2511 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2511 ∧ p.Prime ∧ p < 2511 ∧ k ^ 2 * p ≡ 1 [MOD 2511] :=
  ⟨4, 157, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2512 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2512 ∧ p.Prime ∧ p < 2512 ∧ k ^ 2 * p ≡ 1 [MOD 2512] :=
  ⟨7, 769, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2513 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2513 ∧ p.Prime ∧ p < 2513 ∧ k ^ 2 * p ≡ 1 [MOD 2513] :=
  ⟨3, 1117, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2514 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2514 ∧ p.Prime ∧ p < 2514 ∧ k ^ 2 * p ≡ 1 [MOD 2514] :=
  ⟨5, 1609, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2515 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2515 ∧ p.Prime ∧ p < 2515 ∧ k ^ 2 * p ≡ 1 [MOD 2515] :=
  ⟨16, 1621, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2516 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2516 ∧ p.Prime ∧ p < 2516 ∧ k ^ 2 * p ≡ 1 [MOD 2516] :=
  ⟨5, 1409, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2517 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2517 ∧ p.Prime ∧ p < 2517 ∧ k ^ 2 * p ≡ 1 [MOD 2517] :=
  ⟨28, 61, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2518 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2518 ∧ p.Prime ∧ p < 2518 ∧ k ^ 2 * p ≡ 1 [MOD 2518] :=
  ⟨3, 1399, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2519 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2519 ∧ p.Prime ∧ p < 2519 ∧ k ^ 2 * p ≡ 1 [MOD 2519] :=
  ⟨9, 311, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2520 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2520 ∧ p.Prime ∧ p < 2520 ∧ k ^ 2 * p ≡ 1 [MOD 2520] :=
  ⟨19, 1801, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2521 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2521 ∧ p.Prime ∧ p < 2521 ∧ k ^ 2 * p ≡ 1 [MOD 2521] :=
  ⟨4, 1103, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2522 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2522 ∧ p.Prime ∧ p < 2522 ∧ k ^ 2 * p ≡ 1 [MOD 2522] :=
  ⟨11, 1063, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2523 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2523 ∧ p.Prime ∧ p < 2523 ∧ k ^ 2 * p ≡ 1 [MOD 2523] :=
  ⟨2, 631, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2524 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2524 ∧ p.Prime ∧ p < 2524 ∧ k ^ 2 * p ≡ 1 [MOD 2524] :=
  ⟨5, 101, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2525 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2525 ∧ p.Prime ∧ p < 2525 ∧ k ^ 2 * p ≡ 1 [MOD 2525] :=
  ⟨6, 491, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2526 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2526 ∧ p.Prime ∧ p < 2526 ∧ k ^ 2 * p ≡ 1 [MOD 2526] :=
  ⟨17, 1381, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2527 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2527 ∧ p.Prime ∧ p < 2527 ∧ k ^ 2 * p ≡ 1 [MOD 2527] :=
  ⟨5, 1213, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2528 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2528 ∧ p.Prime ∧ p < 2528 ∧ k ^ 2 * p ≡ 1 [MOD 2528] :=
  ⟨3, 281, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2529 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2529 ∧ p.Prime ∧ p < 2529 ∧ k ^ 2 * p ≡ 1 [MOD 2529] :=
  ⟨4, 2371, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2530 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2530 ∧ p.Prime ∧ p < 2530 ∧ k ^ 2 * p ≡ 1 [MOD 2530] :=
  ⟨7, 1549, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2531 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2531 ∧ p.Prime ∧ p < 2531 ∧ k ^ 2 * p ≡ 1 [MOD 2531] :=
  ⟨19, 631, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2532 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2532 ∧ p.Prime ∧ p < 2532 ∧ k ^ 2 * p ≡ 1 [MOD 2532] :=
  ⟨5, 709, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2533 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2533 ∧ p.Prime ∧ p < 2533 ∧ k ^ 2 * p ≡ 1 [MOD 2533] :=
  ⟨3, 563, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2534 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2534 ∧ p.Prime ∧ p < 2534 ∧ k ^ 2 * p ≡ 1 [MOD 2534] :=
  ⟨37, 1031, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2535 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2535 ∧ p.Prime ∧ p < 2535 ∧ k ^ 2 * p ≡ 1 [MOD 2535] :=
  ⟨7, 1759, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2536 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2536 ∧ p.Prime ∧ p < 2536 ∧ k ^ 2 * p ≡ 1 [MOD 2536] :=
  ⟨3, 1409, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2537 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2537 ∧ p.Prime ∧ p < 2537 ∧ k ^ 2 * p ≡ 1 [MOD 2537] :=
  ⟨9, 877, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2538 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2538 ∧ p.Prime ∧ p < 2538 ∧ k ^ 2 * p ≡ 1 [MOD 2538] :=
  ⟨11, 1699, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2539 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2539 ∧ p.Prime ∧ p < 2539 ∧ k ^ 2 * p ≡ 1 [MOD 2539] :=
  ⟨4, 2063, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2540 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2540 ∧ p.Prime ∧ p < 2540 ∧ k ^ 2 * p ≡ 1 [MOD 2540] :=
  ⟨3, 1129, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2541 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2541 ∧ p.Prime ∧ p < 2541 ∧ k ^ 2 * p ≡ 1 [MOD 2541] :=
  ⟨4, 1747, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2542 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2542 ∧ p.Prime ∧ p < 2542 ∧ k ^ 2 * p ≡ 1 [MOD 2542] :=
  ⟨5, 2237, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2543 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2543 ∧ p.Prime ∧ p < 2543 ∧ k ^ 2 * p ≡ 1 [MOD 2543] :=
  ⟨5, 1831, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2544 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2544 ∧ p.Prime ∧ p < 2544 ∧ k ^ 2 * p ≡ 1 [MOD 2544] :=
  ⟨5, 2137, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2545 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2545 ∧ p.Prime ∧ p < 2545 ∧ k ^ 2 * p ≡ 1 [MOD 2545] :=
  ⟨9, 1571, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2546 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2546 ∧ p.Prime ∧ p < 2546 ∧ k ^ 2 * p ≡ 1 [MOD 2546] :=
  ⟨3, 283, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2547 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2547 ∧ p.Prime ∧ p < 2547 ∧ k ^ 2 * p ≡ 1 [MOD 2547] :=
  ⟨8, 199, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2548 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2548 ∧ p.Prime ∧ p < 2548 ∧ k ^ 2 * p ≡ 1 [MOD 2548] :=
  ⟨11, 1453, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2549 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2549 ∧ p.Prime ∧ p < 2549 ∧ k ^ 2 * p ≡ 1 [MOD 2549] :=
  ⟨13, 181, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2550 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2550 ∧ p.Prime ∧ p < 2550 ∧ k ^ 2 * p ≡ 1 [MOD 2550] :=
  ⟨7, 1249, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2551 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2551 ∧ p.Prime ∧ p < 2551 ∧ k ^ 2 * p ≡ 1 [MOD 2551] :=
  ⟨15, 839, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2552 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2552 ∧ p.Prime ∧ p < 2552 ∧ k ^ 2 * p ≡ 1 [MOD 2552] :=
  ⟨17, 521, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2553 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2553 ∧ p.Prime ∧ p < 2553 ∧ k ^ 2 * p ≡ 1 [MOD 2553] :=
  ⟨4, 1117, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2554 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2554 ∧ p.Prime ∧ p < 2554 ∧ k ^ 2 * p ≡ 1 [MOD 2554] :=
  ⟨5, 613, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2555 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2555 ∧ p.Prime ∧ p < 2555 ∧ k ^ 2 * p ≡ 1 [MOD 2555] :=
  ⟨6, 71, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2556 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2556 ∧ p.Prime ∧ p < 2556 ∧ k ^ 2 * p ≡ 1 [MOD 2556] :=
  ⟨5, 409, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2557 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2557 ∧ p.Prime ∧ p < 2557 ∧ k ^ 2 * p ≡ 1 [MOD 2557] :=
  ⟨3, 2273, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2558 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2558 ∧ p.Prime ∧ p < 2558 ∧ k ^ 2 * p ≡ 1 [MOD 2558] :=
  ⟨5, 307, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2559 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2559 ∧ p.Prime ∧ p < 2559 ∧ k ^ 2 * p ≡ 1 [MOD 2559] :=
  ⟨7, 2089, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2560 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2560 ∧ p.Prime ∧ p < 2560 ∧ k ^ 2 * p ≡ 1 [MOD 2560] :=
  ⟨3, 569, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2561 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2561 ∧ p.Prime ∧ p < 2561 ∧ k ^ 2 * p ≡ 1 [MOD 2561] :=
  ⟨8, 2521, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2562 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2562 ∧ p.Prime ∧ p < 2562 ∧ k ^ 2 * p ≡ 1 [MOD 2562] :=
  ⟨11, 487, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2563 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2563 ∧ p.Prime ∧ p < 2563 ∧ k ^ 2 * p ≡ 1 [MOD 2563] :=
  ⟨2, 641, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2564 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2564 ∧ p.Prime ∧ p < 2564 ∧ k ^ 2 * p ≡ 1 [MOD 2564] :=
  ⟨7, 157, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2565 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2565 ∧ p.Prime ∧ p < 2565 ∧ k ^ 2 * p ≡ 1 [MOD 2565] :=
  ⟨28, 1999, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2566 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2566 ∧ p.Prime ∧ p < 2566 ∧ k ^ 2 * p ≡ 1 [MOD 2566] :=
  ⟨3, 2281, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2567 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2567 ∧ p.Prime ∧ p < 2567 ∧ k ^ 2 * p ≡ 1 [MOD 2567] :=
  ⟨14, 2161, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2568 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2568 ∧ p.Prime ∧ p < 2568 ∧ k ^ 2 * p ≡ 1 [MOD 2568] :=
  ⟨7, 1153, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2569 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2569 ∧ p.Prime ∧ p < 2569 ∧ k ^ 2 * p ≡ 1 [MOD 2569] :=
  ⟨3, 571, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2570 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2570 ∧ p.Prime ∧ p < 2570 ∧ k ^ 2 * p ≡ 1 [MOD 2570] :=
  ⟨3, 1999, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2571 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2571 ∧ p.Prime ∧ p < 2571 ∧ k ^ 2 * p ≡ 1 [MOD 2571] :=
  ⟨2, 643, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2572 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2572 ∧ p.Prime ∧ p < 2572 ∧ k ^ 2 * p ≡ 1 [MOD 2572] :=
  ⟨3, 1429, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2573 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2573 ∧ p.Prime ∧ p < 2573 ∧ k ^ 2 * p ≡ 1 [MOD 2573] :=
  ⟨10, 1621, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2574 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2574 ∧ p.Prime ∧ p < 2574 ∧ k ^ 2 * p ≡ 1 [MOD 2574] :=
  ⟨5, 103, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2575 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2575 ∧ p.Prime ∧ p < 2575 ∧ k ^ 2 * p ≡ 1 [MOD 2575] :=
  ⟨28, 739, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2576 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2576 ∧ p.Prime ∧ p < 2576 ∧ k ^ 2 * p ≡ 1 [MOD 2576] :=
  ⟨5, 2473, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2577 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2577 ∧ p.Prime ∧ p < 2577 ∧ k ^ 2 * p ≡ 1 [MOD 2577] :=
  ⟨2, 1933, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2578 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2578 ∧ p.Prime ∧ p < 2578 ∧ k ^ 2 * p ≡ 1 [MOD 2578] :=
  ⟨11, 1811, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2579 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2579 ∧ p.Prime ∧ p < 2579 ∧ k ^ 2 * p ≡ 1 [MOD 2579] :=
  ⟨5, 619, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2580 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2580 ∧ p.Prime ∧ p < 2580 ∧ k ^ 2 * p ≡ 1 [MOD 2580] :=
  ⟨11, 661, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2581 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2581 ∧ p.Prime ∧ p < 2581 ∧ k ^ 2 * p ≡ 1 [MOD 2581] :=
  ⟨7, 2423, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2582 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2582 ∧ p.Prime ∧ p < 2582 ∧ k ^ 2 * p ≡ 1 [MOD 2582] :=
  ⟨11, 1259, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2583 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2583 ∧ p.Prime ∧ p < 2583 ∧ k ^ 2 * p ≡ 1 [MOD 2583] :=
  ⟨4, 1453, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2584 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2584 ∧ p.Prime ∧ p < 2584 ∧ k ^ 2 * p ≡ 1 [MOD 2584] :=
  ⟨3, 2297, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2585 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2585 ∧ p.Prime ∧ p < 2585 ∧ k ^ 2 * p ≡ 1 [MOD 2585] :=
  ⟨8, 929, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2586 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2586 ∧ p.Prime ∧ p < 2586 ∧ k ^ 2 * p ≡ 1 [MOD 2586] :=
  ⟨11, 919, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2587 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2587 ∧ p.Prime ∧ p < 2587 ∧ k ^ 2 * p ≡ 1 [MOD 2587] :=
  ⟨2, 647, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2588 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2588 ∧ p.Prime ∧ p < 2588 ∧ k ^ 2 * p ≡ 1 [MOD 2588] :=
  ⟨5, 2381, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2589 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2589 ∧ p.Prime ∧ p < 2589 ∧ k ^ 2 * p ≡ 1 [MOD 2589] :=
  ⟨5, 1657, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2590 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2590 ∧ p.Prime ∧ p < 2590 ∧ k ^ 2 * p ≡ 1 [MOD 2590] :=
  ⟨3, 1439, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2591 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2591 ∧ p.Prime ∧ p < 2591 ∧ k ^ 2 * p ≡ 1 [MOD 2591] :=
  ⟨5, 1451, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2592 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2592 ∧ p.Prime ∧ p < 2592 ∧ k ^ 2 * p ≡ 1 [MOD 2592] :=
  ⟨5, 2281, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2593 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2593 ∧ p.Prime ∧ p < 2593 ∧ k ^ 2 * p ≡ 1 [MOD 2593] :=
  ⟨5, 1867, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2594 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2594 ∧ p.Prime ∧ p < 2594 ∧ k ^ 2 * p ≡ 1 [MOD 2594] :=
  ⟨3, 1153, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2595 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2595 ∧ p.Prime ∧ p < 2595 ∧ k ^ 2 * p ≡ 1 [MOD 2595] :=
  ⟨4, 811, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2596 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2596 ∧ p.Prime ∧ p < 2596 ∧ k ^ 2 * p ≡ 1 [MOD 2596] :=
  ⟨3, 577, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2597 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2597 ∧ p.Prime ∧ p < 2597 ∧ k ^ 2 * p ≡ 1 [MOD 2597] :=
  ⟨4, 487, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2598 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2598 ∧ p.Prime ∧ p < 2598 ∧ k ^ 2 * p ≡ 1 [MOD 2598] :=
  ⟨13, 907, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩

private theorem block_2449_2473 (n : ℕ) (hlo : 2449 ≤ n) (hhi : n ≤ 2473) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2449
  · exact exists_2450
  · exact exists_2451
  · exact exists_2452
  · exact exists_2453
  · exact exists_2454
  · exact exists_2455
  · exact exists_2456
  · exact exists_2457
  · exact exists_2458
  · exact exists_2459
  · exact exists_2460
  · exact exists_2461
  · exact exists_2462
  · exact exists_2463
  · exact exists_2464
  · exact exists_2465
  · exact exists_2466
  · exact exists_2467
  · exact exists_2468
  · exact exists_2469
  · exact exists_2470
  · exact exists_2471
  · exact exists_2472
  · exact exists_2473
private theorem block_2474_2498 (n : ℕ) (hlo : 2474 ≤ n) (hhi : n ≤ 2498) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2474
  · exact exists_2475
  · exact exists_2476
  · exact exists_2477
  · exact exists_2478
  · exact exists_2479
  · exact exists_2480
  · exact exists_2481
  · exact exists_2482
  · exact exists_2483
  · exact exists_2484
  · exact exists_2485
  · exact exists_2486
  · exact exists_2487
  · exact exists_2488
  · exact exists_2489
  · exact exists_2490
  · exact exists_2491
  · exact exists_2492
  · exact exists_2493
  · exact exists_2494
  · exact exists_2495
  · exact exists_2496
  · exact exists_2497
  · exact exists_2498
private theorem block_2499_2523 (n : ℕ) (hlo : 2499 ≤ n) (hhi : n ≤ 2523) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2499
  · exact exists_2500
  · exact exists_2501
  · exact exists_2502
  · exact exists_2503
  · exact exists_2504
  · exact exists_2505
  · exact exists_2506
  · exact exists_2507
  · exact exists_2508
  · exact exists_2509
  · exact exists_2510
  · exact exists_2511
  · exact exists_2512
  · exact exists_2513
  · exact exists_2514
  · exact exists_2515
  · exact exists_2516
  · exact exists_2517
  · exact exists_2518
  · exact exists_2519
  · exact exists_2520
  · exact exists_2521
  · exact exists_2522
  · exact exists_2523
private theorem block_2524_2548 (n : ℕ) (hlo : 2524 ≤ n) (hhi : n ≤ 2548) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2524
  · exact exists_2525
  · exact exists_2526
  · exact exists_2527
  · exact exists_2528
  · exact exists_2529
  · exact exists_2530
  · exact exists_2531
  · exact exists_2532
  · exact exists_2533
  · exact exists_2534
  · exact exists_2535
  · exact exists_2536
  · exact exists_2537
  · exact exists_2538
  · exact exists_2539
  · exact exists_2540
  · exact exists_2541
  · exact exists_2542
  · exact exists_2543
  · exact exists_2544
  · exact exists_2545
  · exact exists_2546
  · exact exists_2547
  · exact exists_2548
private theorem block_2549_2573 (n : ℕ) (hlo : 2549 ≤ n) (hhi : n ≤ 2573) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2549
  · exact exists_2550
  · exact exists_2551
  · exact exists_2552
  · exact exists_2553
  · exact exists_2554
  · exact exists_2555
  · exact exists_2556
  · exact exists_2557
  · exact exists_2558
  · exact exists_2559
  · exact exists_2560
  · exact exists_2561
  · exact exists_2562
  · exact exists_2563
  · exact exists_2564
  · exact exists_2565
  · exact exists_2566
  · exact exists_2567
  · exact exists_2568
  · exact exists_2569
  · exact exists_2570
  · exact exists_2571
  · exact exists_2572
  · exact exists_2573
private theorem block_2574_2598 (n : ℕ) (hlo : 2574 ≤ n) (hhi : n ≤ 2598) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2574
  · exact exists_2575
  · exact exists_2576
  · exact exists_2577
  · exact exists_2578
  · exact exists_2579
  · exact exists_2580
  · exact exists_2581
  · exact exists_2582
  · exact exists_2583
  · exact exists_2584
  · exact exists_2585
  · exact exists_2586
  · exact exists_2587
  · exact exists_2588
  · exact exists_2589
  · exact exists_2590
  · exact exists_2591
  · exact exists_2592
  · exact exists_2593
  · exact exists_2594
  · exact exists_2595
  · exact exists_2596
  · exact exists_2597
  · exact exists_2598

private theorem of_range (n : ℕ) (hlo : 2449 ≤ n) (hN : n ≤ 2598) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  rcases Nat.lt_or_ge n 2474 with h2474 | h2474
  · exact block_2449_2473 n hlo (Nat.lt_succ_iff.mp h2474)
  rcases Nat.lt_or_ge n 2499 with h2499 | h2499
  · exact block_2474_2498 n h2474 (Nat.lt_succ_iff.mp h2499)
  rcases Nat.lt_or_ge n 2524 with h2524 | h2524
  · exact block_2499_2523 n h2499 (Nat.lt_succ_iff.mp h2524)
  rcases Nat.lt_or_ge n 2549 with h2549 | h2549
  · exact block_2524_2548 n h2524 (Nat.lt_succ_iff.mp h2549)
  rcases Nat.lt_or_ge n 2574 with h2574 | h2574
  · exact block_2549_2573 n h2549 (Nat.lt_succ_iff.mp h2574)
  exact block_2574_2598 n h2574 hN

def H1 : Prop := ∀ n : ℕ, 2448 < n → n ≤ 2598 → ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

def H2 : Prop := ∀ n : ℕ, 2598 < n → ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2449 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a242441_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2598
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a242441_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
