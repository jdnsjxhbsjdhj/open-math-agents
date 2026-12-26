import OMAReductions.R_oeis_a397155_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a397155.R1.H2.R1.H1.R1 at n = 700 (cases in [551, 700]). -/

namespace OMA.R_oeis_a397155_R1_H2_R1_H1_R1_H2_R1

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

private theorem exists_551 (hm : 551 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 551 ^ 3 = 2 * q + r :=
  ⟨89, 167283973, (by norm_num), (lucas_prime 167283973 2 [2, 2, 3, 3, 4646777] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_552 (hm : 552 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 552 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_553 (hm : 553 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 553 ^ 3 = 2 * q + r :=
  ⟨37, 169112303, (by norm_num), (lucas_prime 169112303 5 [2, 773, 109387] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_554 (hm : 554 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 554 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_555 (hm : 555 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 555 ^ 3 = 2 * q + r :=
  ⟨19, 170953837, (by norm_num), (lucas_prime 170953837 5 [2, 2, 3, 17, 541, 1549] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_556 (hm : 556 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 556 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_557 (hm : 557 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 557 ^ 3 = 2 * q + r :=
  ⟨17, 172808659, (by norm_num), (lucas_prime 172808659 7 [2, 3, 3, 11, 43, 20297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_558 (hm : 558 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 558 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_559 (hm : 559 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 559 ^ 3 = 2 * q + r :=
  ⟨79, 174676721, (by norm_num), (lucas_prime 174676721 3 [2, 2, 2, 2, 5, 23, 94933] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_560 (hm : 560 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 560 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_561 (hm : 561 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 561 ^ 3 = 2 * q + r :=
  ⟨2, 176558477, (by norm_num), (lucas_prime 176558477 2 [2, 2, 53, 137, 6079] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_562 (hm : 562 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 562 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_563 (hm : 563 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 563 ^ 3 = 2 * q + r :=
  ⟨29, 178453489, (by norm_num), (lucas_prime 178453489 13 [2, 2, 2, 2, 3, 17, 383, 571] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_564 (hm : 564 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 564 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_565 (hm : 565 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 565 ^ 3 = 2 * q + r :=
  ⟨7, 180362111, (by norm_num), (lucas_prime 180362111 13 [2, 5, 131, 131, 1051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_566 (hm : 566 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 566 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_567 (hm : 567 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 567 ^ 3 = 2 * q + r :=
  ⟨71, 182284121, (by norm_num), (lucas_prime 182284121 3 [2, 2, 2, 5, 4557103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_568 (hm : 568 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 568 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_569 (hm : 569 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 569 ^ 3 = 2 * q + r :=
  ⟨83, 184219843, (by norm_num), (lucas_prime 184219843 2 [2, 3, 30703307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_570 (hm : 570 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 570 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_571 (hm : 571 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 571 ^ 3 = 2 * q + r :=
  ⟨79, 186169253, (by norm_num), (lucas_prime 186169253 2 [2, 2, 46542313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_572 (hm : 572 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 572 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_573 (hm : 573 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 573 ^ 3 = 2 * q + r :=
  ⟨5, 188132507, (by norm_num), (lucas_prime 188132507 2 [2, 17, 131, 42239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_574 (hm : 574 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 574 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_575 (hm : 575 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 575 ^ 3 = 2 * q + r :=
  ⟨17, 190109341, (by norm_num), (lucas_prime 190109341 13 [2, 2, 3, 3, 5, 89, 11867] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_576 (hm : 576 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 576 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_577 (hm : 577 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 577 ^ 3 = 2 * q + r :=
  ⟨37, 192099959, (by norm_num), (lucas_prime 192099959 7 [2, 96049979] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_578 (hm : 578 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 578 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_579 (hm : 579 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 579 ^ 3 = 2 * q + r :=
  ⟨11, 194104517, (by norm_num), (lucas_prime 194104517 2 [2, 2, 31, 37, 42307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_580 (hm : 580 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 580 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_581 (hm : 581 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 581 ^ 3 = 2 * q + r :=
  ⟨17, 196122907, (by norm_num), (lucas_prime 196122907 3 [2, 3, 3, 7, 1051, 1481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_582 (hm : 582 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 582 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_583 (hm : 583 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 583 ^ 3 = 2 * q + r :=
  ⟨7, 198155273, (by norm_num), (lucas_prime 198155273 3 [2, 2, 2, 7, 571, 6197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_584 (hm : 584 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 584 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_585 (hm : 585 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 585 ^ 3 = 2 * q + r :=
  ⟨2, 200201621, (by norm_num), (lucas_prime 200201621 10 [2, 2, 5, 10010081] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_586 (hm : 586 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 586 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_587 (hm : 587 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 587 ^ 3 = 2 * q + r :=
  ⟨2, 202261999, (by norm_num), (lucas_prime 202261999 3 [2, 3, 33710333] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_588 (hm : 588 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 588 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_589 (hm : 589 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 589 ^ 3 = 2 * q + r :=
  ⟨3, 204336463, (by norm_num), (lucas_prime 204336463 3 [2, 3, 11, 23, 134609] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_590 (hm : 590 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 590 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_591 (hm : 591 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 591 ^ 3 = 2 * q + r :=
  ⟨37, 206424997, (by norm_num), (lucas_prime 206424997 2 [2, 2, 3, 41, 419563] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_592 (hm : 592 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 592 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_593 (hm : 593 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 593 ^ 3 = 2 * q + r :=
  ⟨2, 208527853, (by norm_num), (lucas_prime 208527853 6 [2, 2, 3, 13, 67, 71, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_594 (hm : 594 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 594 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_595 (hm : 595 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 595 ^ 3 = 2 * q + r :=
  ⟨3, 210644869, (by norm_num), (lucas_prime 210644869 10 [2, 2, 3, 7, 19, 59, 2237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_596 (hm : 596 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 596 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_597 (hm : 597 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 597 ^ 3 = 2 * q + r :=
  ⟨5, 212776163, (by norm_num), (lucas_prime 212776163 2 [2, 1151, 92431] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_598 (hm : 598 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 598 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_599 (hm : 599 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 599 ^ 3 = 2 * q + r :=
  ⟨3, 214921793, (by norm_num), (lucas_prime 214921793 3 [2, 2, 2, 2, 2, 2, 557, 6029] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_600 (hm : 600 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 600 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_601 (hm : 601 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 601 ^ 3 = 2 * q + r :=
  ⟨19, 217081763, (by norm_num), (lucas_prime 217081763 2 [2, 29, 3742789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_602 (hm : 602 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 602 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_603 (hm : 603 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 603 ^ 3 = 2 * q + r :=
  ⟨2, 219256223, (by norm_num), (lucas_prime 219256223 5 [2, 47, 2332513] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_604 (hm : 604 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 604 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_605 (hm : 605 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 605 ^ 3 = 2 * q + r :=
  ⟨83, 221444959, (by norm_num), (lucas_prime 221444959 6 [2, 3, 7, 17, 331, 937] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_606 (hm : 606 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 606 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_607 (hm : 607 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 607 ^ 3 = 2 * q + r :=
  ⟨13, 223648517, (by norm_num), (lucas_prime 223648517 2 [2, 2, 7, 13, 13, 151, 313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_608 (hm : 608 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 608 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_609 (hm : 609 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 609 ^ 3 = 2 * q + r :=
  ⟨5, 225866519, (by norm_num), (lucas_prime 225866519 7 [2, 349, 323591] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_610 (hm : 610 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 610 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_611 (hm : 611 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 611 ^ 3 = 2 * q + r :=
  ⟨2, 228099127, (by norm_num), (lucas_prime 228099127 5 [2, 3, 1301, 29221] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_612 (hm : 612 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 612 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_613 (hm : 613 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 613 ^ 3 = 2 * q + r :=
  ⟨13, 230346371, (by norm_num), (lucas_prime 230346371 2 [2, 5, 61, 377617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_614 (hm : 614 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 614 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_615 (hm : 615 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 615 ^ 3 = 2 * q + r :=
  ⟨23, 232608329, (by norm_num), (lucas_prime 232608329 3 [2, 2, 2, 43, 97, 6971] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_616 (hm : 616 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 616 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_617 (hm : 617 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 617 ^ 3 = 2 * q + r :=
  ⟨101, 234884911, (by norm_num), (lucas_prime 234884911 6 [2, 3, 5, 13, 602269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_618 (hm : 618 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 618 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_619 (hm : 619 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 619 ^ 3 = 2 * q + r :=
  ⟨79, 237176501, (by norm_num), (lucas_prime 237176501 2 [2, 2, 5, 5, 5, 11, 29, 1487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_620 (hm : 620 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 620 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_621 (hm : 621 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 621 ^ 3 = 2 * q + r :=
  ⟨5, 239483051, (by norm_num), (lucas_prime 239483051 2 [2, 5, 5, 41, 197, 593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_622 (hm : 622 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 622 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_623 (hm : 623 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 623 ^ 3 = 2 * q + r :=
  ⟨179, 241804009, (by norm_num), (lucas_prime 241804009 7 [2, 2, 2, 3, 3, 3, 643, 1741] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_624 (hm : 624 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 624 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_625 (hm : 625 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 625 ^ 3 = 2 * q + r :=
  ⟨199, 244140227, (by norm_num), (lucas_prime 244140227 5 [2, 11, 1103, 10061] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_626 (hm : 626 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 626 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_627 (hm : 627 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 627 ^ 3 = 2 * q + r :=
  ⟨2, 246491879, (by norm_num), (lucas_prime 246491879 7 [2, 123245939] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_628 (hm : 628 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 628 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_629 (hm : 629 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 629 ^ 3 = 2 * q + r :=
  ⟨83, 248858023, (by norm_num), (lucas_prime 248858023 3 [2, 3, 7, 23, 73, 3529] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_630 (hm : 630 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 630 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_631 (hm : 631 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 631 ^ 3 = 2 * q + r :=
  ⟨37, 251239517, (by norm_num), (lucas_prime 251239517 2 [2, 2, 11, 349, 16361] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_632 (hm : 632 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 632 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_633 (hm : 633 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 633 ^ 3 = 2 * q + r :=
  ⟨43, 253636051, (by norm_num), (lucas_prime 253636051 3 [2, 3, 5, 5, 311, 5437] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_634 (hm : 634 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 634 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_635 (hm : 635 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 635 ^ 3 = 2 * q + r :=
  ⟨11, 256047853, (by norm_num), (lucas_prime 256047853 2 [2, 2, 3, 379, 56299] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_636 (hm : 636 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 636 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_637 (hm : 637 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 637 ^ 3 = 2 * q + r :=
  ⟨3, 258474847, (by norm_num), (lucas_prime 258474847 3 [2, 3, 7, 6154163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_638 (hm : 638 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 638 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_639 (hm : 639 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 639 ^ 3 = 2 * q + r :=
  ⟨13, 260917093, (by norm_num), (lucas_prime 260917093 2 [2, 2, 3, 3, 3, 53, 79, 577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_640 (hm : 640 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 640 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_641 (hm : 641 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 641 ^ 3 = 2 * q + r :=
  ⟨5, 263374711, (by norm_num), (lucas_prime 263374711 3 [2, 3, 5, 17, 516421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_642 (hm : 642 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 642 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_643 (hm : 643 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 643 ^ 3 = 2 * q + r :=
  ⟨7, 265847693, (by norm_num), (lucas_prime 265847693 2 [2, 2, 11, 31, 67, 2909] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_644 (hm : 644 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 644 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_645 (hm : 645 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 645 ^ 3 = 2 * q + r :=
  ⟨7, 268336111, (by norm_num), (lucas_prime 268336111 7 [2, 3, 5, 7, 1277791] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_646 (hm : 646 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 646 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_647 (hm : 647 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 647 ^ 3 = 2 * q + r :=
  ⟨53, 270839917, (by norm_num), (lucas_prime 270839917 6 [2, 2, 3, 3, 3, 2507777] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_648 (hm : 648 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 648 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_649 (hm : 649 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 649 ^ 3 = 2 * q + r :=
  ⟨181, 273359087, (by norm_num), (lucas_prime 273359087 5 [2, 7, 11, 11, 13, 12413] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_650 (hm : 650 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 650 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_651 (hm : 651 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 651 ^ 3 = 2 * q + r :=
  ⟨19, 275894413, (by norm_num), (lucas_prime 275894413 5 [2, 2, 3, 41, 560761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_652 (hm : 652 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 652 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_653 (hm : 653 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 653 ^ 3 = 2 * q + r :=
  ⟨17, 278445043, (by norm_num), (lucas_prime 278445043 7 [2, 3, 3, 2003, 7723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_654 (hm : 654 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 654 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_655 (hm : 655 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 655 ^ 3 = 2 * q + r :=
  ⟨7, 281011361, (by norm_num), (lucas_prime 281011361 3 [2, 2, 2, 2, 2, 5, 7, 17, 14759] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_656 (hm : 656 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 656 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_657 (hm : 657 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 657 ^ 3 = 2 * q + r :=
  ⟨43, 283593307, (by norm_num), (lucas_prime 283593307 2 [2, 3, 47265551] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_658 (hm : 658 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 658 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_659 (hm : 659 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 659 ^ 3 = 2 * q + r :=
  ⟨23, 286191133, (by norm_num), (lucas_prime 286191133 2 [2, 2, 3, 31, 173, 4447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_660 (hm : 660 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 660 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_661 (hm : 661 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 661 ^ 3 = 2 * q + r :=
  ⟨181, 288804419, (by norm_num), (lucas_prime 288804419 2 [2, 7, 20628887] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_662 (hm : 662 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 662 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_663 (hm : 663 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 663 ^ 3 = 2 * q + r :=
  ⟨43, 291434161, (by norm_num), (lucas_prime 291434161 11 [2, 2, 2, 2, 3, 5, 19, 79, 809] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_664 (hm : 664 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 664 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_665 (hm : 665 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 665 ^ 3 = 2 * q + r :=
  ⟨11, 294079603, (by norm_num), (lucas_prime 294079603 2 [2, 3, 109, 449663] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_666 (hm : 666 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 666 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_667 (hm : 667 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 667 ^ 3 = 2 * q + r :=
  ⟨31, 296740901, (by norm_num), (lucas_prime 296740901 2 [2, 2, 5, 5, 2967409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_668 (hm : 668 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 668 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_669 (hm : 669 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 669 ^ 3 = 2 * q + r :=
  ⟨19, 299418271, (by norm_num), (lucas_prime 299418271 11 [2, 3, 5, 193, 51713] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_670 (hm : 670 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 670 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_671 (hm : 671 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 671 ^ 3 = 2 * q + r :=
  ⟨5, 302111701, (by norm_num), (lucas_prime 302111701 6 [2, 2, 3, 5, 5, 11, 83, 1103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_672 (hm : 672 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 672 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_673 (hm : 673 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 673 ^ 3 = 2 * q + r :=
  ⟨13, 304821191, (by norm_num), (lucas_prime 304821191 11 [2, 5, 67, 601, 757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_674 (hm : 674 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 674 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_675 (hm : 675 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 675 ^ 3 = 2 * q + r :=
  ⟨2, 307546871, (by norm_num), (lucas_prime 307546871 7 [2, 5, 823, 37369] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_676 (hm : 676 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 676 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_677 (hm : 677 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 677 ^ 3 = 2 * q + r :=
  ⟨5, 310288723, (by norm_num), (lucas_prime 310288723 2 [2, 3, 23, 2248469] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_678 (hm : 678 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 678 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_679 (hm : 679 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 679 ^ 3 = 2 * q + r :=
  ⟨31, 313046777, (by norm_num), (lucas_prime 313046777 3 [2, 2, 2, 7, 73, 73, 1049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_680 (hm : 680 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 680 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_681 (hm : 681 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 681 ^ 3 = 2 * q + r :=
  ⟨7, 315821227, (by norm_num), (lucas_prime 315821227 3 [2, 3, 7, 7519553] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_682 (hm : 682 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 682 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_683 (hm : 683 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 683 ^ 3 = 2 * q + r :=
  ⟨29, 318611929, (by norm_num), (lucas_prime 318611929 7 [2, 2, 2, 3, 839, 15823] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_684 (hm : 684 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 684 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_685 (hm : 685 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 685 ^ 3 = 2 * q + r :=
  ⟨13, 321419099, (by norm_num), (lucas_prime 321419099 2 [2, 7, 11, 13, 31, 5179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_686 (hm : 686 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 686 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_687 (hm : 687 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 687 ^ 3 = 2 * q + r :=
  ⟨7, 324242689, (by norm_num), (lucas_prime 324242689 34 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 11, 5483] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_688 (hm : 688 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 688 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_689 (hm : 689 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 689 ^ 3 = 2 * q + r :=
  ⟨5, 327082759, (by norm_num), (lucas_prime 327082759 3 [2, 3, 19, 521, 5507] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_690 (hm : 690 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 690 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_691 (hm : 691 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 691 ^ 3 = 2 * q + r :=
  ⟨19, 329939333, (by norm_num), (lucas_prime 329939333 2 [2, 2, 17, 19, 255371] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_692 (hm : 692 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 692 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_693 (hm : 693 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 693 ^ 3 = 2 * q + r :=
  ⟨23, 332812511, (by norm_num), (lucas_prime 332812511 11 [2, 5, 59, 564089] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_694 (hm : 694 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 694 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_695 (hm : 695 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 695 ^ 3 = 2 * q + r :=
  ⟨197, 335701981, (by norm_num), (lucas_prime 335701981 2 [2, 2, 3, 3, 5, 1865011] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_696 (hm : 696 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 696 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_697 (hm : 697 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 697 ^ 3 = 2 * q + r :=
  ⟨37, 338608799, (by norm_num), (lucas_prime 338608799 7 [2, 11, 71, 216779] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_698 (hm : 698 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 698 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)
private theorem exists_699 (hm : 699 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 699 ^ 3 = 2 * q + r :=
  ⟨41, 341532017, (by norm_num), (lucas_prime 341532017 6 [2, 2, 2, 2, 7, 107, 28499] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_700 (hm : 700 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 700 ^ 3 = 2 * q + r :=
  absurd hm (by norm_num)

private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
  · exact exists_554 h0
  · exact exists_555 h0
  · exact exists_556 h0
  · exact exists_557 h0
  · exact exists_558 h0
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
  · exact exists_563 h0
  · exact exists_564 h0
  · exact exists_565 h0
  · exact exists_566 h0
  · exact exists_567 h0
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
  · exact exists_592 h0
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0

private theorem of_range (n : ℕ) (hlo : 551 ≤ n) (hN : n ≤ 700) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n hlo (Nat.lt_succ_iff.mp h576) h0
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601) h0
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626) h0
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0
  exact block_676_700 n h676 hN h0

def H1 : Prop := ∀ n : ℕ, 550 < n → n ≤ 700 → n % 2 = 1 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

def H2 : Prop := ∀ n : ℕ, 700 < n → n % 2 = 1 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 551 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a397155_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 700
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a397155_R1_H2_R1_H1_R1_H2_R1
