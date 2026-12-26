import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a196660.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2671 (cases in [2522, 2671]). -/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_2522 (ho : Odd 2522) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2522) ∣ p + 1 ∧ p < 2522 * 2522 :=
  by exact absurd ho (by decide)
private theorem exists_2523 (ho : Odd 2523) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2523) ∣ p + 1 ∧ p < 2523 * 2523 :=
  ⟨10091, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2524 (ho : Odd 2524) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2524) ∣ p + 1 ∧ p < 2524 * 2524 :=
  by exact absurd ho (by decide)
private theorem exists_2525 (ho : Odd 2525) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2525) ∣ p + 1 ∧ p < 2525 * 2525 :=
  ⟨10099, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2526 (ho : Odd 2526) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2526) ∣ p + 1 ∧ p < 2526 * 2526 :=
  by exact absurd ho (by decide)
private theorem exists_2527 (ho : Odd 2527) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2527) ∣ p + 1 ∧ p < 2527 * 2527 :=
  ⟨15161, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2528 (ho : Odd 2528) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2528) ∣ p + 1 ∧ p < 2528 * 2528 :=
  by exact absurd ho (by decide)
private theorem exists_2529 (ho : Odd 2529) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2529) ∣ p + 1 ∧ p < 2529 * 2529 :=
  ⟨15173, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2530 (ho : Odd 2530) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2530) ∣ p + 1 ∧ p < 2530 * 2530 :=
  by exact absurd ho (by decide)
private theorem exists_2531 (ho : Odd 2531) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2531) ∣ p + 1 ∧ p < 2531 * 2531 :=
  ⟨25309, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2532 (ho : Odd 2532) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2532) ∣ p + 1 ∧ p < 2532 * 2532 :=
  by exact absurd ho (by decide)
private theorem exists_2533 (ho : Odd 2533) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2533) ∣ p + 1 ∧ p < 2533 * 2533 :=
  ⟨35461, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2534 (ho : Odd 2534) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2534) ∣ p + 1 ∧ p < 2534 * 2534 :=
  by exact absurd ho (by decide)
private theorem exists_2535 (ho : Odd 2535) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2535) ∣ p + 1 ∧ p < 2535 * 2535 :=
  ⟨10139, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2536 (ho : Odd 2536) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2536) ∣ p + 1 ∧ p < 2536 * 2536 :=
  by exact absurd ho (by decide)
private theorem exists_2537 (ho : Odd 2537) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2537) ∣ p + 1 ∧ p < 2537 * 2537 :=
  ⟨40591, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2538 (ho : Odd 2538) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2538) ∣ p + 1 ∧ p < 2538 * 2538 :=
  by exact absurd ho (by decide)
private theorem exists_2539 (ho : Odd 2539) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2539) ∣ p + 1 ∧ p < 2539 * 2539 :=
  ⟨5077, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2540 (ho : Odd 2540) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2540) ∣ p + 1 ∧ p < 2540 * 2540 :=
  by exact absurd ho (by decide)
private theorem exists_2541 (ho : Odd 2541) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2541) ∣ p + 1 ∧ p < 2541 * 2541 :=
  ⟨5081, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2542 (ho : Odd 2542) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2542) ∣ p + 1 ∧ p < 2542 * 2542 :=
  by exact absurd ho (by decide)
private theorem exists_2543 (ho : Odd 2543) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2543) ∣ p + 1 ∧ p < 2543 * 2543 :=
  ⟨61031, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2544 (ho : Odd 2544) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2544) ∣ p + 1 ∧ p < 2544 * 2544 :=
  by exact absurd ho (by decide)
private theorem exists_2545 (ho : Odd 2545) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2545) ∣ p + 1 ∧ p < 2545 * 2545 :=
  ⟨15269, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2546 (ho : Odd 2546) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2546) ∣ p + 1 ∧ p < 2546 * 2546 :=
  by exact absurd ho (by decide)
private theorem exists_2547 (ho : Odd 2547) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2547) ∣ p + 1 ∧ p < 2547 * 2547 :=
  ⟨25469, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2548 (ho : Odd 2548) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2548) ∣ p + 1 ∧ p < 2548 * 2548 :=
  by exact absurd ho (by decide)
private theorem exists_2549 (ho : Odd 2549) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2549) ∣ p + 1 ∧ p < 2549 * 2549 :=
  ⟨107057, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2550 (ho : Odd 2550) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2550) ∣ p + 1 ∧ p < 2550 * 2550 :=
  by exact absurd ho (by decide)
private theorem exists_2551 (ho : Odd 2551) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2551) ∣ p + 1 ∧ p < 2551 * 2551 :=
  ⟨5101, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2552 (ho : Odd 2552) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2552) ∣ p + 1 ∧ p < 2552 * 2552 :=
  by exact absurd ho (by decide)
private theorem exists_2553 (ho : Odd 2553) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2553) ∣ p + 1 ∧ p < 2553 * 2553 :=
  ⟨10211, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2554 (ho : Odd 2554) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2554) ∣ p + 1 ∧ p < 2554 * 2554 :=
  by exact absurd ho (by decide)
private theorem exists_2555 (ho : Odd 2555) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2555) ∣ p + 1 ∧ p < 2555 * 2555 :=
  ⟨15329, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2556 (ho : Odd 2556) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2556) ∣ p + 1 ∧ p < 2556 * 2556 :=
  by exact absurd ho (by decide)
private theorem exists_2557 (ho : Odd 2557) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2557) ∣ p + 1 ∧ p < 2557 * 2557 :=
  ⟨5113, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2558 (ho : Odd 2558) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2558) ∣ p + 1 ∧ p < 2558 * 2558 :=
  by exact absurd ho (by decide)
private theorem exists_2559 (ho : Odd 2559) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2559) ∣ p + 1 ∧ p < 2559 * 2559 :=
  ⟨25589, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2560 (ho : Odd 2560) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2560) ∣ p + 1 ∧ p < 2560 * 2560 :=
  by exact absurd ho (by decide)
private theorem exists_2561 (ho : Odd 2561) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2561) ∣ p + 1 ∧ p < 2561 * 2561 :=
  ⟨10243, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2562 (ho : Odd 2562) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2562) ∣ p + 1 ∧ p < 2562 * 2562 :=
  by exact absurd ho (by decide)
private theorem exists_2563 (ho : Odd 2563) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2563) ∣ p + 1 ∧ p < 2563 * 2563 :=
  ⟨15377, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2564 (ho : Odd 2564) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2564) ∣ p + 1 ∧ p < 2564 * 2564 :=
  by exact absurd ho (by decide)
private theorem exists_2565 (ho : Odd 2565) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2565) ∣ p + 1 ∧ p < 2565 * 2565 :=
  ⟨10259, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2566 (ho : Odd 2566) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2566) ∣ p + 1 ∧ p < 2566 * 2566 :=
  by exact absurd ho (by decide)
private theorem exists_2567 (ho : Odd 2567) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2567) ∣ p + 1 ∧ p < 2567 * 2567 :=
  ⟨10267, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2568 (ho : Odd 2568) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2568) ∣ p + 1 ∧ p < 2568 * 2568 :=
  by exact absurd ho (by decide)
private theorem exists_2569 (ho : Odd 2569) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2569) ∣ p + 1 ∧ p < 2569 * 2569 :=
  ⟨15413, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2570 (ho : Odd 2570) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2570) ∣ p + 1 ∧ p < 2570 * 2570 :=
  by exact absurd ho (by decide)
private theorem exists_2571 (ho : Odd 2571) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2571) ∣ p + 1 ∧ p < 2571 * 2571 :=
  ⟨30851, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2572 (ho : Odd 2572) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2572) ∣ p + 1 ∧ p < 2572 * 2572 :=
  by exact absurd ho (by decide)
private theorem exists_2573 (ho : Odd 2573) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2573) ∣ p + 1 ∧ p < 2573 * 2573 :=
  ⟨61751, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2574 (ho : Odd 2574) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2574) ∣ p + 1 ∧ p < 2574 * 2574 :=
  by exact absurd ho (by decide)
private theorem exists_2575 (ho : Odd 2575) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2575) ∣ p + 1 ∧ p < 2575 * 2575 :=
  ⟨20599, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2576 (ho : Odd 2576) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2576) ∣ p + 1 ∧ p < 2576 * 2576 :=
  by exact absurd ho (by decide)
private theorem exists_2577 (ho : Odd 2577) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2577) ∣ p + 1 ∧ p < 2577 * 2577 :=
  ⟨5153, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2578 (ho : Odd 2578) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2578) ∣ p + 1 ∧ p < 2578 * 2578 :=
  by exact absurd ho (by decide)
private theorem exists_2579 (ho : Odd 2579) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2579) ∣ p + 1 ∧ p < 2579 * 2579 :=
  ⟨15473, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2580 (ho : Odd 2580) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2580) ∣ p + 1 ∧ p < 2580 * 2580 :=
  by exact absurd ho (by decide)
private theorem exists_2581 (ho : Odd 2581) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2581) ∣ p + 1 ∧ p < 2581 * 2581 :=
  ⟨30971, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2582 (ho : Odd 2582) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2582) ∣ p + 1 ∧ p < 2582 * 2582 :=
  by exact absurd ho (by decide)
private theorem exists_2583 (ho : Odd 2583) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2583) ∣ p + 1 ∧ p < 2583 * 2583 :=
  ⟨10331, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2584 (ho : Odd 2584) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2584) ∣ p + 1 ∧ p < 2584 * 2584 :=
  by exact absurd ho (by decide)
private theorem exists_2585 (ho : Odd 2585) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2585) ∣ p + 1 ∧ p < 2585 * 2585 :=
  ⟨25849, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2586 (ho : Odd 2586) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2586) ∣ p + 1 ∧ p < 2586 * 2586 :=
  by exact absurd ho (by decide)
private theorem exists_2587 (ho : Odd 2587) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2587) ∣ p + 1 ∧ p < 2587 * 2587 :=
  ⟨36217, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2588 (ho : Odd 2588) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2588) ∣ p + 1 ∧ p < 2588 * 2588 :=
  by exact absurd ho (by decide)
private theorem exists_2589 (ho : Odd 2589) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2589) ∣ p + 1 ∧ p < 2589 * 2589 :=
  ⟨25889, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2590 (ho : Odd 2590) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2590) ∣ p + 1 ∧ p < 2590 * 2590 :=
  by exact absurd ho (by decide)
private theorem exists_2591 (ho : Odd 2591) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2591) ∣ p + 1 ∧ p < 2591 * 2591 :=
  ⟨31091, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2592 (ho : Odd 2592) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2592) ∣ p + 1 ∧ p < 2592 * 2592 :=
  by exact absurd ho (by decide)
private theorem exists_2593 (ho : Odd 2593) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2593) ∣ p + 1 ∧ p < 2593 * 2593 :=
  ⟨20743, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2594 (ho : Odd 2594) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2594) ∣ p + 1 ∧ p < 2594 * 2594 :=
  by exact absurd ho (by decide)
private theorem exists_2595 (ho : Odd 2595) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2595) ∣ p + 1 ∧ p < 2595 * 2595 :=
  ⟨5189, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2596 (ho : Odd 2596) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2596) ∣ p + 1 ∧ p < 2596 * 2596 :=
  by exact absurd ho (by decide)
private theorem exists_2597 (ho : Odd 2597) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2597) ∣ p + 1 ∧ p < 2597 * 2597 :=
  ⟨15581, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2598 (ho : Odd 2598) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2598) ∣ p + 1 ∧ p < 2598 * 2598 :=
  by exact absurd ho (by decide)
private theorem exists_2599 (ho : Odd 2599) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2599) ∣ p + 1 ∧ p < 2599 * 2599 :=
  ⟨5197, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2600 (ho : Odd 2600) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2600) ∣ p + 1 ∧ p < 2600 * 2600 :=
  by exact absurd ho (by decide)
private theorem exists_2601 (ho : Odd 2601) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2601) ∣ p + 1 ∧ p < 2601 * 2601 :=
  ⟨20807, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2602 (ho : Odd 2602) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2602) ∣ p + 1 ∧ p < 2602 * 2602 :=
  by exact absurd ho (by decide)
private theorem exists_2603 (ho : Odd 2603) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2603) ∣ p + 1 ∧ p < 2603 * 2603 :=
  ⟨26029, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2604 (ho : Odd 2604) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2604) ∣ p + 1 ∧ p < 2604 * 2604 :=
  by exact absurd ho (by decide)
private theorem exists_2605 (ho : Odd 2605) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2605) ∣ p + 1 ∧ p < 2605 * 2605 :=
  ⟨5209, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2606 (ho : Odd 2606) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2606) ∣ p + 1 ∧ p < 2606 * 2606 :=
  by exact absurd ho (by decide)
private theorem exists_2607 (ho : Odd 2607) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2607) ∣ p + 1 ∧ p < 2607 * 2607 :=
  ⟨10427, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2608 (ho : Odd 2608) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2608) ∣ p + 1 ∧ p < 2608 * 2608 :=
  by exact absurd ho (by decide)
private theorem exists_2609 (ho : Odd 2609) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2609) ∣ p + 1 ∧ p < 2609 * 2609 :=
  ⟨31307, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2610 (ho : Odd 2610) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2610) ∣ p + 1 ∧ p < 2610 * 2610 :=
  by exact absurd ho (by decide)
private theorem exists_2611 (ho : Odd 2611) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2611) ∣ p + 1 ∧ p < 2611 * 2611 :=
  ⟨20887, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2612 (ho : Odd 2612) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2612) ∣ p + 1 ∧ p < 2612 * 2612 :=
  by exact absurd ho (by decide)
private theorem exists_2613 (ho : Odd 2613) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2613) ∣ p + 1 ∧ p < 2613 * 2613 :=
  ⟨20903, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2614 (ho : Odd 2614) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2614) ∣ p + 1 ∧ p < 2614 * 2614 :=
  by exact absurd ho (by decide)
private theorem exists_2615 (ho : Odd 2615) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2615) ∣ p + 1 ∧ p < 2615 * 2615 :=
  ⟨10459, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2616 (ho : Odd 2616) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2616) ∣ p + 1 ∧ p < 2616 * 2616 :=
  by exact absurd ho (by decide)
private theorem exists_2617 (ho : Odd 2617) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2617) ∣ p + 1 ∧ p < 2617 * 2617 :=
  ⟨5233, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2618 (ho : Odd 2618) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2618) ∣ p + 1 ∧ p < 2618 * 2618 :=
  by exact absurd ho (by decide)
private theorem exists_2619 (ho : Odd 2619) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2619) ∣ p + 1 ∧ p < 2619 * 2619 :=
  ⟨5237, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2620 (ho : Odd 2620) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2620) ∣ p + 1 ∧ p < 2620 * 2620 :=
  by exact absurd ho (by decide)
private theorem exists_2621 (ho : Odd 2621) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2621) ∣ p + 1 ∧ p < 2621 * 2621 :=
  ⟨26209, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2622 (ho : Odd 2622) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2622) ∣ p + 1 ∧ p < 2622 * 2622 :=
  by exact absurd ho (by decide)
private theorem exists_2623 (ho : Odd 2623) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2623) ∣ p + 1 ∧ p < 2623 * 2623 :=
  ⟨15737, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2624 (ho : Odd 2624) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2624) ∣ p + 1 ∧ p < 2624 * 2624 :=
  by exact absurd ho (by decide)
private theorem exists_2625 (ho : Odd 2625) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2625) ∣ p + 1 ∧ p < 2625 * 2625 :=
  ⟨10499, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2626 (ho : Odd 2626) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2626) ∣ p + 1 ∧ p < 2626 * 2626 :=
  by exact absurd ho (by decide)
private theorem exists_2627 (ho : Odd 2627) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2627) ∣ p + 1 ∧ p < 2627 * 2627 :=
  ⟨15761, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2628 (ho : Odd 2628) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2628) ∣ p + 1 ∧ p < 2628 * 2628 :=
  by exact absurd ho (by decide)
private theorem exists_2629 (ho : Odd 2629) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2629) ∣ p + 1 ∧ p < 2629 * 2629 :=
  ⟨15773, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2630 (ho : Odd 2630) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2630) ∣ p + 1 ∧ p < 2630 * 2630 :=
  by exact absurd ho (by decide)
private theorem exists_2631 (ho : Odd 2631) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2631) ∣ p + 1 ∧ p < 2631 * 2631 :=
  ⟨5261, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2632 (ho : Odd 2632) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2632) ∣ p + 1 ∧ p < 2632 * 2632 :=
  by exact absurd ho (by decide)
private theorem exists_2633 (ho : Odd 2633) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2633) ∣ p + 1 ∧ p < 2633 * 2633 :=
  ⟨10531, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2634 (ho : Odd 2634) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2634) ∣ p + 1 ∧ p < 2634 * 2634 :=
  by exact absurd ho (by decide)
private theorem exists_2635 (ho : Odd 2635) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2635) ∣ p + 1 ∧ p < 2635 * 2635 :=
  ⟨15809, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2636 (ho : Odd 2636) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2636) ∣ p + 1 ∧ p < 2636 * 2636 :=
  by exact absurd ho (by decide)
private theorem exists_2637 (ho : Odd 2637) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2637) ∣ p + 1 ∧ p < 2637 * 2637 :=
  ⟨5273, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2638 (ho : Odd 2638) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2638) ∣ p + 1 ∧ p < 2638 * 2638 :=
  by exact absurd ho (by decide)
private theorem exists_2639 (ho : Odd 2639) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2639) ∣ p + 1 ∧ p < 2639 * 2639 :=
  ⟨31667, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2640 (ho : Odd 2640) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2640) ∣ p + 1 ∧ p < 2640 * 2640 :=
  by exact absurd ho (by decide)
private theorem exists_2641 (ho : Odd 2641) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2641) ∣ p + 1 ∧ p < 2641 * 2641 :=
  ⟨5281, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2642 (ho : Odd 2642) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2642) ∣ p + 1 ∧ p < 2642 * 2642 :=
  by exact absurd ho (by decide)
private theorem exists_2643 (ho : Odd 2643) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2643) ∣ p + 1 ∧ p < 2643 * 2643 :=
  ⟨21143, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2644 (ho : Odd 2644) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2644) ∣ p + 1 ∧ p < 2644 * 2644 :=
  by exact absurd ho (by decide)
private theorem exists_2645 (ho : Odd 2645) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2645) ∣ p + 1 ∧ p < 2645 * 2645 :=
  ⟨26449, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2646 (ho : Odd 2646) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2646) ∣ p + 1 ∧ p < 2646 * 2646 :=
  by exact absurd ho (by decide)
private theorem exists_2647 (ho : Odd 2647) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2647) ∣ p + 1 ∧ p < 2647 * 2647 :=
  ⟨15881, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2648 (ho : Odd 2648) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2648) ∣ p + 1 ∧ p < 2648 * 2648 :=
  by exact absurd ho (by decide)
private theorem exists_2649 (ho : Odd 2649) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2649) ∣ p + 1 ∧ p < 2649 * 2649 :=
  ⟨5297, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2650 (ho : Odd 2650) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2650) ∣ p + 1 ∧ p < 2650 * 2650 :=
  by exact absurd ho (by decide)
private theorem exists_2651 (ho : Odd 2651) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2651) ∣ p + 1 ∧ p < 2651 * 2651 :=
  ⟨47717, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2652 (ho : Odd 2652) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2652) ∣ p + 1 ∧ p < 2652 * 2652 :=
  by exact absurd ho (by decide)
private theorem exists_2653 (ho : Odd 2653) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2653) ∣ p + 1 ∧ p < 2653 * 2653 :=
  ⟨63671, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2654 (ho : Odd 2654) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2654) ∣ p + 1 ∧ p < 2654 * 2654 :=
  by exact absurd ho (by decide)
private theorem exists_2655 (ho : Odd 2655) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2655) ∣ p + 1 ∧ p < 2655 * 2655 :=
  ⟨5309, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2656 (ho : Odd 2656) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2656) ∣ p + 1 ∧ p < 2656 * 2656 :=
  by exact absurd ho (by decide)
private theorem exists_2657 (ho : Odd 2657) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2657) ∣ p + 1 ∧ p < 2657 * 2657 :=
  ⟨10627, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2658 (ho : Odd 2658) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2658) ∣ p + 1 ∧ p < 2658 * 2658 :=
  by exact absurd ho (by decide)
private theorem exists_2659 (ho : Odd 2659) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2659) ∣ p + 1 ∧ p < 2659 * 2659 :=
  ⟨31907, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2660 (ho : Odd 2660) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2660) ∣ p + 1 ∧ p < 2660 * 2660 :=
  by exact absurd ho (by decide)
private theorem exists_2661 (ho : Odd 2661) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2661) ∣ p + 1 ∧ p < 2661 * 2661 :=
  ⟨37253, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2662 (ho : Odd 2662) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2662) ∣ p + 1 ∧ p < 2662 * 2662 :=
  by exact absurd ho (by decide)
private theorem exists_2663 (ho : Odd 2663) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2663) ∣ p + 1 ∧ p < 2663 * 2663 :=
  ⟨10651, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2664 (ho : Odd 2664) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2664) ∣ p + 1 ∧ p < 2664 * 2664 :=
  by exact absurd ho (by decide)
private theorem exists_2665 (ho : Odd 2665) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2665) ∣ p + 1 ∧ p < 2665 * 2665 :=
  ⟨21319, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2666 (ho : Odd 2666) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2666) ∣ p + 1 ∧ p < 2666 * 2666 :=
  by exact absurd ho (by decide)
private theorem exists_2667 (ho : Odd 2667) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2667) ∣ p + 1 ∧ p < 2667 * 2667 :=
  ⟨5333, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2668 (ho : Odd 2668) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2668) ∣ p + 1 ∧ p < 2668 * 2668 :=
  by exact absurd ho (by decide)
private theorem exists_2669 (ho : Odd 2669) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2669) ∣ p + 1 ∧ p < 2669 * 2669 :=
  ⟨32027, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2670 (ho : Odd 2670) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2670) ∣ p + 1 ∧ p < 2670 * 2670 :=
  by exact absurd ho (by decide)
private theorem exists_2671 (ho : Odd 2671) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2671) ∣ p + 1 ∧ p < 2671 * 2671 :=
  ⟨32051, (by norm_num), by norm_num, by norm_num⟩

private theorem block_2522_2546 (n : ℕ) (hlo : 2522 ≤ n) (hhi : n ≤ 2546) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2522 h0
  · exact exists_2523 h0
  · exact exists_2524 h0
  · exact exists_2525 h0
  · exact exists_2526 h0
  · exact exists_2527 h0
  · exact exists_2528 h0
  · exact exists_2529 h0
  · exact exists_2530 h0
  · exact exists_2531 h0
  · exact exists_2532 h0
  · exact exists_2533 h0
  · exact exists_2534 h0
  · exact exists_2535 h0
  · exact exists_2536 h0
  · exact exists_2537 h0
  · exact exists_2538 h0
  · exact exists_2539 h0
  · exact exists_2540 h0
  · exact exists_2541 h0
  · exact exists_2542 h0
  · exact exists_2543 h0
  · exact exists_2544 h0
  · exact exists_2545 h0
  · exact exists_2546 h0
private theorem block_2547_2571 (n : ℕ) (hlo : 2547 ≤ n) (hhi : n ≤ 2571) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2547 h0
  · exact exists_2548 h0
  · exact exists_2549 h0
  · exact exists_2550 h0
  · exact exists_2551 h0
  · exact exists_2552 h0
  · exact exists_2553 h0
  · exact exists_2554 h0
  · exact exists_2555 h0
  · exact exists_2556 h0
  · exact exists_2557 h0
  · exact exists_2558 h0
  · exact exists_2559 h0
  · exact exists_2560 h0
  · exact exists_2561 h0
  · exact exists_2562 h0
  · exact exists_2563 h0
  · exact exists_2564 h0
  · exact exists_2565 h0
  · exact exists_2566 h0
  · exact exists_2567 h0
  · exact exists_2568 h0
  · exact exists_2569 h0
  · exact exists_2570 h0
  · exact exists_2571 h0
private theorem block_2572_2596 (n : ℕ) (hlo : 2572 ≤ n) (hhi : n ≤ 2596) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2572 h0
  · exact exists_2573 h0
  · exact exists_2574 h0
  · exact exists_2575 h0
  · exact exists_2576 h0
  · exact exists_2577 h0
  · exact exists_2578 h0
  · exact exists_2579 h0
  · exact exists_2580 h0
  · exact exists_2581 h0
  · exact exists_2582 h0
  · exact exists_2583 h0
  · exact exists_2584 h0
  · exact exists_2585 h0
  · exact exists_2586 h0
  · exact exists_2587 h0
  · exact exists_2588 h0
  · exact exists_2589 h0
  · exact exists_2590 h0
  · exact exists_2591 h0
  · exact exists_2592 h0
  · exact exists_2593 h0
  · exact exists_2594 h0
  · exact exists_2595 h0
  · exact exists_2596 h0
private theorem block_2597_2621 (n : ℕ) (hlo : 2597 ≤ n) (hhi : n ≤ 2621) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2597 h0
  · exact exists_2598 h0
  · exact exists_2599 h0
  · exact exists_2600 h0
  · exact exists_2601 h0
  · exact exists_2602 h0
  · exact exists_2603 h0
  · exact exists_2604 h0
  · exact exists_2605 h0
  · exact exists_2606 h0
  · exact exists_2607 h0
  · exact exists_2608 h0
  · exact exists_2609 h0
  · exact exists_2610 h0
  · exact exists_2611 h0
  · exact exists_2612 h0
  · exact exists_2613 h0
  · exact exists_2614 h0
  · exact exists_2615 h0
  · exact exists_2616 h0
  · exact exists_2617 h0
  · exact exists_2618 h0
  · exact exists_2619 h0
  · exact exists_2620 h0
  · exact exists_2621 h0
private theorem block_2622_2646 (n : ℕ) (hlo : 2622 ≤ n) (hhi : n ≤ 2646) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2622 h0
  · exact exists_2623 h0
  · exact exists_2624 h0
  · exact exists_2625 h0
  · exact exists_2626 h0
  · exact exists_2627 h0
  · exact exists_2628 h0
  · exact exists_2629 h0
  · exact exists_2630 h0
  · exact exists_2631 h0
  · exact exists_2632 h0
  · exact exists_2633 h0
  · exact exists_2634 h0
  · exact exists_2635 h0
  · exact exists_2636 h0
  · exact exists_2637 h0
  · exact exists_2638 h0
  · exact exists_2639 h0
  · exact exists_2640 h0
  · exact exists_2641 h0
  · exact exists_2642 h0
  · exact exists_2643 h0
  · exact exists_2644 h0
  · exact exists_2645 h0
  · exact exists_2646 h0
private theorem block_2647_2671 (n : ℕ) (hlo : 2647 ≤ n) (hhi : n ≤ 2671) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2647 h0
  · exact exists_2648 h0
  · exact exists_2649 h0
  · exact exists_2650 h0
  · exact exists_2651 h0
  · exact exists_2652 h0
  · exact exists_2653 h0
  · exact exists_2654 h0
  · exact exists_2655 h0
  · exact exists_2656 h0
  · exact exists_2657 h0
  · exact exists_2658 h0
  · exact exists_2659 h0
  · exact exists_2660 h0
  · exact exists_2661 h0
  · exact exists_2662 h0
  · exact exists_2663 h0
  · exact exists_2664 h0
  · exact exists_2665 h0
  · exact exists_2666 h0
  · exact exists_2667 h0
  · exact exists_2668 h0
  · exact exists_2669 h0
  · exact exists_2670 h0
  · exact exists_2671 h0

private theorem of_range (n : ℕ) (hlo : 2522 ≤ n) (hN : n ≤ 2671) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 2547 with h2547 | h2547
  · exact block_2522_2546 n hlo (Nat.lt_succ_iff.mp h2547) h0
  rcases Nat.lt_or_ge n 2572 with h2572 | h2572
  · exact block_2547_2571 n h2547 (Nat.lt_succ_iff.mp h2572) h0
  rcases Nat.lt_or_ge n 2597 with h2597 | h2597
  · exact block_2572_2596 n h2572 (Nat.lt_succ_iff.mp h2597) h0
  rcases Nat.lt_or_ge n 2622 with h2622 | h2622
  · exact block_2597_2621 n h2597 (Nat.lt_succ_iff.mp h2622) h0
  rcases Nat.lt_or_ge n 2647 with h2647 | h2647
  · exact block_2622_2646 n h2622 (Nat.lt_succ_iff.mp h2647) h0
  exact block_2647_2671 n h2647 hN h0

def H1 : Prop := ∀ n : ℕ, 2521 < n → n ≤ 2671 → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop := ∀ n : ℕ, 2671 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2522 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2671
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
