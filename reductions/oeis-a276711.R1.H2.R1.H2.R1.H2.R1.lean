import OMAReductions.R_oeis_a276711_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a276711.R1.H2.R1.H2.R1 at n = 5650 (cases in [5501, 5650]). -/

namespace OMA.R_oeis_a276711_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_5501 (hne : 5501 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5501 :=
  ⟨5437, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5502 (hne : 5502 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5502 :=
  ⟨5477, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5503 (hne : 5503 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5503 :=
  ⟨5179, 18, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5504 (hne : 5504 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5504 :=
  ⟨5479, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5505 (hne : 5505 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5505 :=
  ⟨5501, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5506 (hne : 5506 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5506 :=
  ⟨5281, 15, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5507 (hne : 5507 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5507 :=
  ⟨5503, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5508 (hne : 5508 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5508 :=
  ⟨5483, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5509 (hne : 5509 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5509 :=
  ⟨4933, 24, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5510 (hne : 5510 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5510 :=
  ⟨5501, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5511 (hne : 5511 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5511 :=
  ⟨5507, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5512 (hne : 5512 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5512 :=
  ⟨5503, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5513 (hne : 5513 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5513 :=
  ⟨5477, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5514 (hne : 5514 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5514 :=
  ⟨5393, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5515 (hne : 5515 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5515 :=
  ⟨5479, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5516 (hne : 5516 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5516 :=
  ⟨5507, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5517 (hne : 5517 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5517 :=
  ⟨5501, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5518 (hne : 5518 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5518 :=
  ⟨5437, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5519 (hne : 5519 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5519 :=
  ⟨5503, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5520 (hne : 5520 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5520 :=
  ⟨5471, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5521 (hne : 5521 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5521 :=
  ⟨5197, 18, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5522 (hne : 5522 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5522 :=
  ⟨5441, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5523 (hne : 5523 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5523 :=
  ⟨5519, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5524 (hne : 5524 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5524 :=
  ⟨5443, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5525 (hne : 5525 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5525 :=
  ⟨5521, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5526 (hne : 5526 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5526 :=
  ⟨5501, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5527 (hne : 5527 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5527 :=
  ⟨4951, 24, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5528 (hne : 5528 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5528 :=
  ⟨5519, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5529 (hne : 5529 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5529 :=
  ⟨5333, 14, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5530 (hne : 5530 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5530 :=
  ⟨5521, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5531 (hne : 5531 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5531 :=
  ⟨5527, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5532 (hne : 5532 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5532 :=
  ⟨5507, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5533 (hne : 5533 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5533 :=
  ⟨5209, 18, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5534 (hne : 5534 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5534 :=
  ⟨5413, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5535 (hne : 5535 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5535 :=
  ⟨5531, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5536 (hne : 5536 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5536 :=
  ⟨5527, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5537 (hne : 5537 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5537 :=
  ⟨5521, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5538 (hne : 5538 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5538 :=
  ⟨5417, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5539 (hne : 5539 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5539 :=
  ⟨5503, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5540 (hne : 5540 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5540 :=
  ⟨5531, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5541 (hne : 5541 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5541 :=
  ⟨5477, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5542 (hne : 5542 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5542 :=
  ⟨5101, 21, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5543 (hne : 5543 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5543 :=
  ⟨5527, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5544 (hne : 5544 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5544 :=
  ⟨5519, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5545 (hne : 5545 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5545 :=
  ⟨4969, 24, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5546 (hne : 5546 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5546 :=
  ⟨5521, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5547 (hne : 5547 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5547 :=
  ⟨5531, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5548 (hne : 5548 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5548 :=
  ⟨5323, 15, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5549 (hne : 5549 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5549 :=
  ⟨5449, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5550 (hne : 5550 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5550 :=
  ⟨5501, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5551 (hne : 5551 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5551 :=
  ⟨5407, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5552 (hne : 5552 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5552 :=
  ⟨5527, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5553 (hne : 5553 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5553 :=
  ⟨5297, 16, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5554 (hne : 5554 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5554 :=
  ⟨5113, 21, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5555 (hne : 5555 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5555 :=
  ⟨5519, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5556 (hne : 5556 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5556 :=
  ⟨5531, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5557 (hne : 5557 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5557 :=
  ⟨5521, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5558 (hne : 5558 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5558 :=
  ⟨5477, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5559 (hne : 5559 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5559 :=
  ⟨5303, 16, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5560 (hne : 5560 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5560 :=
  ⟨5479, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5561 (hne : 5561 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5561 :=
  ⟨5557, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5562 (hne : 5562 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5562 :=
  ⟨5441, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5563 (hne : 5563 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5563 :=
  ⟨5527, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5564 (hne : 5564 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5564 :=
  ⟨5483, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5565 (hne : 5565 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5565 :=
  ⟨5501, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5566 (hne : 5566 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5566 :=
  ⟨5557, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5567 (hne : 5567 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5567 :=
  ⟨5563, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5568 (hne : 5568 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5568 :=
  ⟨5519, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5569 (hne : 5569 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5569 :=
  ⟨4993, 24, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5570 (hne : 5570 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5570 :=
  ⟨5521, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5571 (hne : 5571 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5571 :=
  ⟨5507, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5572 (hne : 5572 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5572 :=
  ⟨5563, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5573 (hne : 5573 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5573 :=
  ⟨5569, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5574 (hne : 5574 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5574 :=
  ⟨4733, 29, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5575 (hne : 5575 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5575 :=
  ⟨5431, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5576 (hne : 5576 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5576 :=
  ⟨5527, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5577 (hne : 5577 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5577 :=
  ⟨5573, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5578 (hne : 5578 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5578 :=
  ⟨5569, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5579 (hne : 5579 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5579 :=
  ⟨5563, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5580 (hne : 5580 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5580 :=
  ⟨5531, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5581 (hne : 5581 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5581 :=
  ⟨5437, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5582 (hne : 5582 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5582 :=
  ⟨5573, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5583 (hne : 5583 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5583 :=
  ⟨5519, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5584 (hne : 5584 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5584 :=
  ⟨5503, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5585 (hne : 5585 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5585 :=
  ⟨5581, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5586 (hne : 5586 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5586 :=
  ⟨5417, 13, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5587 (hne : 5587 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5587 :=
  ⟨5443, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5588 (hne : 5588 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5588 :=
  ⟨5563, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5589 (hne : 5589 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5589 :=
  ⟨5573, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5590 (hne : 5590 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5590 :=
  ⟨5581, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5591 (hne : 5591 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5591 :=
  ⟨5527, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5592 (hne : 5592 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5592 :=
  ⟨5471, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5593 (hne : 5593 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5593 :=
  ⟨5557, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5594 (hne : 5594 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5594 :=
  ⟨5569, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5595 (hne : 5595 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5595 :=
  ⟨5591, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5596 (hne : 5596 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5596 :=
  ⟨4507, 33, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5597 (hne : 5597 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5597 :=
  ⟨5581, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5598 (hne : 5598 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5598 :=
  ⟨5573, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5599 (hne : 5599 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5599 :=
  ⟨5563, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5600 (hne : 5600 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5600 :=
  ⟨5591, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5601 (hne : 5601 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5601 :=
  ⟨5501, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5602 (hne : 5602 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5602 :=
  ⟨5521, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5603 (hne : 5603 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5603 :=
  ⟨5503, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5604 (hne : 5604 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5604 :=
  ⟨5483, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5605 (hne : 5605 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5605 :=
  ⟨5569, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5606 (hne : 5606 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5606 :=
  ⟨5581, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5607 (hne : 5607 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5607 :=
  ⟨5591, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5608 (hne : 5608 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5608 :=
  ⟨5527, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5609 (hne : 5609 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5609 :=
  ⟨5573, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5610 (hne : 5610 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5610 :=
  ⟨5441, 13, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5611 (hne : 5611 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5611 :=
  ⟨3847, 42, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5612 (hne : 5612 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5612 :=
  ⟨5563, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5613 (hne : 5613 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5613 :=
  ⟨5417, 14, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5614 (hne : 5614 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5614 :=
  ⟨4093, 39, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5615 (hne : 5615 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5615 :=
  ⟨5471, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5616 (hne : 5616 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5616 :=
  ⟨5591, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5617 (hne : 5617 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5617 :=
  ⟨5581, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5618 (hne : 5618 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5618 :=
  ⟨5569, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5619 (hne : 5619 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5619 :=
  ⟨5519, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5620 (hne : 5620 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5620 :=
  ⟨5179, 21, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5621 (hne : 5621 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5621 :=
  ⟨5557, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5622 (hne : 5622 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5622 :=
  ⟨5573, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5623 (hne : 5623 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5623 :=
  ⟨5479, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5624 (hne : 5624 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5624 :=
  ⟨5503, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5625 (hne : 5625 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5625 :=
  ⟨149, 74, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5626 (hne : 5626 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5626 :=
  ⟨2377, 57, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5627 (hne : 5627 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5627 :=
  ⟨5623, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5628 (hne : 5628 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5628 :=
  ⟨5507, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5629 (hne : 5629 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5629 :=
  ⟨4729, 30, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5630 (hne : 5630 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5630 :=
  ⟨5581, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5631 (hne : 5631 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5631 :=
  ⟨5531, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5632 (hne : 5632 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5632 :=
  ⟨5623, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5633 (hne : 5633 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5633 :=
  ⟨5569, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5634 (hne : 5634 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5634 :=
  ⟨5273, 19, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5635 (hne : 5635 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5635 :=
  ⟨5059, 24, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5636 (hne : 5636 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5636 :=
  ⟨5347, 17, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5637 (hne : 5637 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5637 :=
  ⟨5573, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5638 (hne : 5638 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5638 :=
  ⟨5557, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5639 (hne : 5639 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5639 :=
  ⟨5623, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5640 (hne : 5640 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5640 :=
  ⟨5591, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5641 (hne : 5641 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5641 :=
  ⟨3877, 42, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5642 (hne : 5642 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5642 :=
  ⟨5521, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5643 (hne : 5643 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5643 :=
  ⟨5639, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5644 (hne : 5644 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5644 :=
  ⟨5563, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5645 (hne : 5645 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5645 :=
  ⟨5641, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5646 (hne : 5646 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5646 :=
  ⟨5477, 13, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5647 (hne : 5647 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5647 :=
  ⟨5503, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5648 (hne : 5648 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5648 :=
  ⟨5639, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5649 (hne : 5649 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5649 :=
  ⟨5393, 16, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5650 (hne : 5650 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5650 :=
  ⟨5641, 3, 2, (by norm_num), by norm_num, by norm_num⟩

private theorem block_5501_5525 (n : ℕ) (hlo : 5501 ≤ n) (hhi : n ≤ 5525) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5501 h0
  · exact exists_5502 h0
  · exact exists_5503 h0
  · exact exists_5504 h0
  · exact exists_5505 h0
  · exact exists_5506 h0
  · exact exists_5507 h0
  · exact exists_5508 h0
  · exact exists_5509 h0
  · exact exists_5510 h0
  · exact exists_5511 h0
  · exact exists_5512 h0
  · exact exists_5513 h0
  · exact exists_5514 h0
  · exact exists_5515 h0
  · exact exists_5516 h0
  · exact exists_5517 h0
  · exact exists_5518 h0
  · exact exists_5519 h0
  · exact exists_5520 h0
  · exact exists_5521 h0
  · exact exists_5522 h0
  · exact exists_5523 h0
  · exact exists_5524 h0
  · exact exists_5525 h0
private theorem block_5526_5550 (n : ℕ) (hlo : 5526 ≤ n) (hhi : n ≤ 5550) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5526 h0
  · exact exists_5527 h0
  · exact exists_5528 h0
  · exact exists_5529 h0
  · exact exists_5530 h0
  · exact exists_5531 h0
  · exact exists_5532 h0
  · exact exists_5533 h0
  · exact exists_5534 h0
  · exact exists_5535 h0
  · exact exists_5536 h0
  · exact exists_5537 h0
  · exact exists_5538 h0
  · exact exists_5539 h0
  · exact exists_5540 h0
  · exact exists_5541 h0
  · exact exists_5542 h0
  · exact exists_5543 h0
  · exact exists_5544 h0
  · exact exists_5545 h0
  · exact exists_5546 h0
  · exact exists_5547 h0
  · exact exists_5548 h0
  · exact exists_5549 h0
  · exact exists_5550 h0
private theorem block_5551_5575 (n : ℕ) (hlo : 5551 ≤ n) (hhi : n ≤ 5575) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5551 h0
  · exact exists_5552 h0
  · exact exists_5553 h0
  · exact exists_5554 h0
  · exact exists_5555 h0
  · exact exists_5556 h0
  · exact exists_5557 h0
  · exact exists_5558 h0
  · exact exists_5559 h0
  · exact exists_5560 h0
  · exact exists_5561 h0
  · exact exists_5562 h0
  · exact exists_5563 h0
  · exact exists_5564 h0
  · exact exists_5565 h0
  · exact exists_5566 h0
  · exact exists_5567 h0
  · exact exists_5568 h0
  · exact exists_5569 h0
  · exact exists_5570 h0
  · exact exists_5571 h0
  · exact exists_5572 h0
  · exact exists_5573 h0
  · exact exists_5574 h0
  · exact exists_5575 h0
private theorem block_5576_5600 (n : ℕ) (hlo : 5576 ≤ n) (hhi : n ≤ 5600) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5576 h0
  · exact exists_5577 h0
  · exact exists_5578 h0
  · exact exists_5579 h0
  · exact exists_5580 h0
  · exact exists_5581 h0
  · exact exists_5582 h0
  · exact exists_5583 h0
  · exact exists_5584 h0
  · exact exists_5585 h0
  · exact exists_5586 h0
  · exact exists_5587 h0
  · exact exists_5588 h0
  · exact exists_5589 h0
  · exact exists_5590 h0
  · exact exists_5591 h0
  · exact exists_5592 h0
  · exact exists_5593 h0
  · exact exists_5594 h0
  · exact exists_5595 h0
  · exact exists_5596 h0
  · exact exists_5597 h0
  · exact exists_5598 h0
  · exact exists_5599 h0
  · exact exists_5600 h0
private theorem block_5601_5625 (n : ℕ) (hlo : 5601 ≤ n) (hhi : n ≤ 5625) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5601 h0
  · exact exists_5602 h0
  · exact exists_5603 h0
  · exact exists_5604 h0
  · exact exists_5605 h0
  · exact exists_5606 h0
  · exact exists_5607 h0
  · exact exists_5608 h0
  · exact exists_5609 h0
  · exact exists_5610 h0
  · exact exists_5611 h0
  · exact exists_5612 h0
  · exact exists_5613 h0
  · exact exists_5614 h0
  · exact exists_5615 h0
  · exact exists_5616 h0
  · exact exists_5617 h0
  · exact exists_5618 h0
  · exact exists_5619 h0
  · exact exists_5620 h0
  · exact exists_5621 h0
  · exact exists_5622 h0
  · exact exists_5623 h0
  · exact exists_5624 h0
  · exact exists_5625 h0
private theorem block_5626_5650 (n : ℕ) (hlo : 5626 ≤ n) (hhi : n ≤ 5650) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5626 h0
  · exact exists_5627 h0
  · exact exists_5628 h0
  · exact exists_5629 h0
  · exact exists_5630 h0
  · exact exists_5631 h0
  · exact exists_5632 h0
  · exact exists_5633 h0
  · exact exists_5634 h0
  · exact exists_5635 h0
  · exact exists_5636 h0
  · exact exists_5637 h0
  · exact exists_5638 h0
  · exact exists_5639 h0
  · exact exists_5640 h0
  · exact exists_5641 h0
  · exact exists_5642 h0
  · exact exists_5643 h0
  · exact exists_5644 h0
  · exact exists_5645 h0
  · exact exists_5646 h0
  · exact exists_5647 h0
  · exact exists_5648 h0
  · exact exists_5649 h0
  · exact exists_5650 h0

private theorem of_range (n : ℕ) (hlo : 5501 ≤ n) (hN : n ≤ 5650) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  rcases Nat.lt_or_ge n 5526 with h5526 | h5526
  · exact block_5501_5525 n hlo (Nat.lt_succ_iff.mp h5526) h0
  rcases Nat.lt_or_ge n 5551 with h5551 | h5551
  · exact block_5526_5550 n h5526 (Nat.lt_succ_iff.mp h5551) h0
  rcases Nat.lt_or_ge n 5576 with h5576 | h5576
  · exact block_5551_5575 n h5551 (Nat.lt_succ_iff.mp h5576) h0
  rcases Nat.lt_or_ge n 5601 with h5601 | h5601
  · exact block_5576_5600 n h5576 (Nat.lt_succ_iff.mp h5601) h0
  rcases Nat.lt_or_ge n 5626 with h5626 | h5626
  · exact block_5601_5625 n h5601 (Nat.lt_succ_iff.mp h5626) h0
  exact block_5626_5650 n h5626 hN h0

def H1 : Prop := ∀ n : ℕ, 5500 < n → n ≤ 5650 → n ≠ 11 ^ 6 → ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n

def H2 : Prop := ∀ n : ℕ, 5650 < n → n ≠ 11 ^ 6 → ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 5501 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a276711_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 5650
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a276711_R1_H2_R1_H2_R1_H2_R1
