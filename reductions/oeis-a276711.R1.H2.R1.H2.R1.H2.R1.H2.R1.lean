import OMAReductions.R_oeis_a276711_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a276711.R1.H2.R1.H2.R1.H2.R1 at n = 5800 (cases in [5651, 5800]). -/

namespace OMA.R_oeis_a276711_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_5651 (hne : 5651 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5651 :=
  ⟨5647, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5652 (hne : 5652 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5652 :=
  ⟨5531, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5653 (hne : 5653 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5653 :=
  ⟨5077, 24, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5654 (hne : 5654 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5654 :=
  ⟨5573, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5655 (hne : 5655 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5655 :=
  ⟨5651, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5656 (hne : 5656 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5656 :=
  ⟨5647, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5657 (hne : 5657 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5657 :=
  ⟨5653, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5658 (hne : 5658 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5658 :=
  ⟨5297, 19, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5659 (hne : 5659 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5659 :=
  ⟨5623, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5660 (hne : 5660 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5660 :=
  ⟨5651, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5661 (hne : 5661 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5661 :=
  ⟨5657, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5662 (hne : 5662 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5662 :=
  ⟨5653, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5663 (hne : 5663 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5663 :=
  ⟨5659, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5664 (hne : 5664 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5664 :=
  ⟨5639, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5665 (hne : 5665 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5665 :=
  ⟨5521, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5666 (hne : 5666 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5666 :=
  ⟨5657, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5667 (hne : 5667 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5667 :=
  ⟨5651, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5668 (hne : 5668 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5668 :=
  ⟨5659, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5669 (hne : 5669 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5669 :=
  ⟨5653, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5670 (hne : 5670 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5670 :=
  ⟨5501, 13, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5671 (hne : 5671 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5671 :=
  ⟨5527, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5672 (hne : 5672 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5672 :=
  ⟨5647, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5673 (hne : 5673 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5673 :=
  ⟨5669, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5674 (hne : 5674 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5674 :=
  ⟨5449, 15, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5675 (hne : 5675 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5675 :=
  ⟨5659, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5676 (hne : 5676 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5676 :=
  ⟨5651, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5677 (hne : 5677 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5677 :=
  ⟨5641, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5678 (hne : 5678 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5678 :=
  ⟨5669, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5679 (hne : 5679 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5679 :=
  ⟨5483, 14, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5680 (hne : 5680 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5680 :=
  ⟨4951, 27, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5681 (hne : 5681 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5681 :=
  ⟨5581, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5682 (hne : 5682 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5682 :=
  ⟨5657, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5683 (hne : 5683 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5683 :=
  ⟨5647, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5684 (hne : 5684 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5684 :=
  ⟨5659, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5685 (hne : 5685 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5685 :=
  ⟨5669, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5686 (hne : 5686 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5686 :=
  ⟨4957, 27, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5687 (hne : 5687 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5687 :=
  ⟨5683, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5688 (hne : 5688 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5688 :=
  ⟨5639, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5689 (hne : 5689 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5689 :=
  ⟨5653, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5690 (hne : 5690 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5690 :=
  ⟨5641, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5691 (hne : 5691 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5691 :=
  ⟨5591, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5692 (hne : 5692 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5692 :=
  ⟨5683, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5693 (hne : 5693 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5693 :=
  ⟨5689, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5694 (hne : 5694 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5694 :=
  ⟨5669, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5695 (hne : 5695 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5695 :=
  ⟨5659, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5696 (hne : 5696 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5696 :=
  ⟨5647, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5697 (hne : 5697 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5697 :=
  ⟨5693, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5698 (hne : 5698 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5698 :=
  ⟨5689, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5699 (hne : 5699 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5699 :=
  ⟨5683, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5700 (hne : 5700 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5700 :=
  ⟨5651, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5701 (hne : 5701 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5701 :=
  ⟨5557, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5702 (hne : 5702 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5702 :=
  ⟨5693, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5703 (hne : 5703 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5703 :=
  ⟨5639, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5704 (hne : 5704 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5704 :=
  ⟨5623, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5705 (hne : 5705 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5705 :=
  ⟨5701, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5706 (hne : 5706 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5706 :=
  ⟨5657, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5707 (hne : 5707 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5707 :=
  ⟨5563, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5708 (hne : 5708 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5708 :=
  ⟨5683, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5709 (hne : 5709 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5709 :=
  ⟨5693, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5710 (hne : 5710 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5710 :=
  ⟨5701, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5711 (hne : 5711 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5711 :=
  ⟨5647, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5712 (hne : 5712 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5712 :=
  ⟨5591, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5713 (hne : 5713 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5713 :=
  ⟨5569, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5714 (hne : 5714 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5714 :=
  ⟨5689, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5715 (hne : 5715 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5715 :=
  ⟨5711, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5716 (hne : 5716 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5716 :=
  ⟨4987, 27, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5717 (hne : 5717 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5717 :=
  ⟨5701, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5718 (hne : 5718 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5718 :=
  ⟨5693, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5719 (hne : 5719 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5719 :=
  ⟨5683, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5720 (hne : 5720 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5720 :=
  ⟨5711, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5721 (hne : 5721 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5721 :=
  ⟨5717, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5722 (hne : 5722 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5722 :=
  ⟨5641, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5723 (hne : 5723 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5723 :=
  ⟨5659, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5724 (hne : 5724 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5724 :=
  ⟨5099, 25, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5725 (hne : 5725 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5725 :=
  ⟨5689, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5726 (hne : 5726 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5726 :=
  ⟨5717, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5727 (hne : 5727 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5727 :=
  ⟨5711, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5728 (hne : 5728 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5728 :=
  ⟨5647, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5729 (hne : 5729 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5729 :=
  ⟨5693, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5730 (hne : 5730 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5730 :=
  ⟨5441, 17, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5731 (hne : 5731 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5731 :=
  ⟨5407, 18, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5732 (hne : 5732 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5732 :=
  ⟨5683, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5733 (hne : 5733 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5733 :=
  ⟨5717, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5734 (hne : 5734 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5734 :=
  ⟨5653, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5735 (hne : 5735 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5735 :=
  ⟨5591, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5736 (hne : 5736 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5736 :=
  ⟨5711, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5737 (hne : 5737 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5737 :=
  ⟨5701, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5738 (hne : 5738 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5738 :=
  ⟨5689, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5739 (hne : 5739 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5739 :=
  ⟨5639, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5740 (hne : 5740 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5740 :=
  ⟨5659, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5741 (hne : 5741 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5741 :=
  ⟨5737, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5742 (hne : 5742 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5742 :=
  ⟨5717, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5743 (hne : 5743 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5743 :=
  ⟨5419, 18, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5744 (hne : 5744 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5744 :=
  ⟨5623, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5745 (hne : 5745 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5745 :=
  ⟨5741, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5746 (hne : 5746 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5746 :=
  ⟨5737, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5747 (hne : 5747 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5747 :=
  ⟨5743, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5748 (hne : 5748 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5748 :=
  ⟨5387, 19, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5749 (hne : 5749 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5749 :=
  ⟨2833, 54, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5750 (hne : 5750 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5750 :=
  ⟨5741, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5751 (hne : 5751 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5751 :=
  ⟨5651, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5752 (hne : 5752 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5752 :=
  ⟨5743, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5753 (hne : 5753 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5753 :=
  ⟨5749, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5754 (hne : 5754 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5754 :=
  ⟨5393, 19, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5755 (hne : 5755 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5755 :=
  ⟨5431, 18, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5756 (hne : 5756 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5756 :=
  ⟨5531, 15, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5757 (hne : 5757 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5757 :=
  ⟨5741, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5758 (hne : 5758 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5758 :=
  ⟨5749, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5759 (hne : 5759 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5759 :=
  ⟨5743, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5760 (hne : 5760 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5760 :=
  ⟨5711, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5761 (hne : 5761 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5761 :=
  ⟨5437, 18, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5762 (hne : 5762 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5762 :=
  ⟨5737, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5763 (hne : 5763 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5763 :=
  ⟨5507, 16, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5764 (hne : 5764 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5764 :=
  ⟨5683, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5765 (hne : 5765 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5765 :=
  ⟨5749, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5766 (hne : 5766 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5766 :=
  ⟨5741, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5767 (hne : 5767 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5767 :=
  ⟨5623, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5768 (hne : 5768 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5768 :=
  ⟨5743, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5769 (hne : 5769 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5769 :=
  ⟨5669, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5770 (hne : 5770 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5770 :=
  ⟨5689, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5771 (hne : 5771 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5771 :=
  ⟨4987, 28, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5772 (hne : 5772 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5772 :=
  ⟨5651, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5773 (hne : 5773 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5773 :=
  ⟨5737, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5774 (hne : 5774 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5774 :=
  ⟨5749, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5775 (hne : 5775 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5775 :=
  ⟨5711, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5776 (hne : 5776 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5776 :=
  ⟨151, 75, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5777 (hne : 5777 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5777 :=
  ⟨5741, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5778 (hne : 5778 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5778 :=
  ⟨5657, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5779 (hne : 5779 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5779 :=
  ⟨5743, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5780 (hne : 5780 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5780 :=
  ⟨5659, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5781 (hne : 5781 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5781 :=
  ⟨5717, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5782 (hne : 5782 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5782 :=
  ⟨5701, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5783 (hne : 5783 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5783 :=
  ⟨5779, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5784 (hne : 5784 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5784 :=
  ⟨4943, 29, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5785 (hne : 5785 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5785 :=
  ⟨5749, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5786 (hne : 5786 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5786 :=
  ⟨5737, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5787 (hne : 5787 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5787 :=
  ⟨5783, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5788 (hne : 5788 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5788 :=
  ⟨5779, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5789 (hne : 5789 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5789 :=
  ⟨5689, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5790 (hne : 5790 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5790 :=
  ⟨5741, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5791 (hne : 5791 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5791 :=
  ⟨5647, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5792 (hne : 5792 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5792 :=
  ⟨5783, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5793 (hne : 5793 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5793 :=
  ⟨5693, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5794 (hne : 5794 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5794 :=
  ⟨5569, 15, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5795 (hne : 5795 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5795 :=
  ⟨5791, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5796 (hne : 5796 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5796 :=
  ⟨5507, 17, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5797 (hne : 5797 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5797 :=
  ⟨5653, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5798 (hne : 5798 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5798 :=
  ⟨5749, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5799 (hne : 5799 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5799 :=
  ⟨5783, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5800 (hne : 5800 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5800 :=
  ⟨5791, 3, 2, (by norm_num), by norm_num, by norm_num⟩

private theorem block_5651_5675 (n : ℕ) (hlo : 5651 ≤ n) (hhi : n ≤ 5675) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5651 h0
  · exact exists_5652 h0
  · exact exists_5653 h0
  · exact exists_5654 h0
  · exact exists_5655 h0
  · exact exists_5656 h0
  · exact exists_5657 h0
  · exact exists_5658 h0
  · exact exists_5659 h0
  · exact exists_5660 h0
  · exact exists_5661 h0
  · exact exists_5662 h0
  · exact exists_5663 h0
  · exact exists_5664 h0
  · exact exists_5665 h0
  · exact exists_5666 h0
  · exact exists_5667 h0
  · exact exists_5668 h0
  · exact exists_5669 h0
  · exact exists_5670 h0
  · exact exists_5671 h0
  · exact exists_5672 h0
  · exact exists_5673 h0
  · exact exists_5674 h0
  · exact exists_5675 h0
private theorem block_5676_5700 (n : ℕ) (hlo : 5676 ≤ n) (hhi : n ≤ 5700) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5676 h0
  · exact exists_5677 h0
  · exact exists_5678 h0
  · exact exists_5679 h0
  · exact exists_5680 h0
  · exact exists_5681 h0
  · exact exists_5682 h0
  · exact exists_5683 h0
  · exact exists_5684 h0
  · exact exists_5685 h0
  · exact exists_5686 h0
  · exact exists_5687 h0
  · exact exists_5688 h0
  · exact exists_5689 h0
  · exact exists_5690 h0
  · exact exists_5691 h0
  · exact exists_5692 h0
  · exact exists_5693 h0
  · exact exists_5694 h0
  · exact exists_5695 h0
  · exact exists_5696 h0
  · exact exists_5697 h0
  · exact exists_5698 h0
  · exact exists_5699 h0
  · exact exists_5700 h0
private theorem block_5701_5725 (n : ℕ) (hlo : 5701 ≤ n) (hhi : n ≤ 5725) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5701 h0
  · exact exists_5702 h0
  · exact exists_5703 h0
  · exact exists_5704 h0
  · exact exists_5705 h0
  · exact exists_5706 h0
  · exact exists_5707 h0
  · exact exists_5708 h0
  · exact exists_5709 h0
  · exact exists_5710 h0
  · exact exists_5711 h0
  · exact exists_5712 h0
  · exact exists_5713 h0
  · exact exists_5714 h0
  · exact exists_5715 h0
  · exact exists_5716 h0
  · exact exists_5717 h0
  · exact exists_5718 h0
  · exact exists_5719 h0
  · exact exists_5720 h0
  · exact exists_5721 h0
  · exact exists_5722 h0
  · exact exists_5723 h0
  · exact exists_5724 h0
  · exact exists_5725 h0
private theorem block_5726_5750 (n : ℕ) (hlo : 5726 ≤ n) (hhi : n ≤ 5750) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5726 h0
  · exact exists_5727 h0
  · exact exists_5728 h0
  · exact exists_5729 h0
  · exact exists_5730 h0
  · exact exists_5731 h0
  · exact exists_5732 h0
  · exact exists_5733 h0
  · exact exists_5734 h0
  · exact exists_5735 h0
  · exact exists_5736 h0
  · exact exists_5737 h0
  · exact exists_5738 h0
  · exact exists_5739 h0
  · exact exists_5740 h0
  · exact exists_5741 h0
  · exact exists_5742 h0
  · exact exists_5743 h0
  · exact exists_5744 h0
  · exact exists_5745 h0
  · exact exists_5746 h0
  · exact exists_5747 h0
  · exact exists_5748 h0
  · exact exists_5749 h0
  · exact exists_5750 h0
private theorem block_5751_5775 (n : ℕ) (hlo : 5751 ≤ n) (hhi : n ≤ 5775) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5751 h0
  · exact exists_5752 h0
  · exact exists_5753 h0
  · exact exists_5754 h0
  · exact exists_5755 h0
  · exact exists_5756 h0
  · exact exists_5757 h0
  · exact exists_5758 h0
  · exact exists_5759 h0
  · exact exists_5760 h0
  · exact exists_5761 h0
  · exact exists_5762 h0
  · exact exists_5763 h0
  · exact exists_5764 h0
  · exact exists_5765 h0
  · exact exists_5766 h0
  · exact exists_5767 h0
  · exact exists_5768 h0
  · exact exists_5769 h0
  · exact exists_5770 h0
  · exact exists_5771 h0
  · exact exists_5772 h0
  · exact exists_5773 h0
  · exact exists_5774 h0
  · exact exists_5775 h0
private theorem block_5776_5800 (n : ℕ) (hlo : 5776 ≤ n) (hhi : n ≤ 5800) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5776 h0
  · exact exists_5777 h0
  · exact exists_5778 h0
  · exact exists_5779 h0
  · exact exists_5780 h0
  · exact exists_5781 h0
  · exact exists_5782 h0
  · exact exists_5783 h0
  · exact exists_5784 h0
  · exact exists_5785 h0
  · exact exists_5786 h0
  · exact exists_5787 h0
  · exact exists_5788 h0
  · exact exists_5789 h0
  · exact exists_5790 h0
  · exact exists_5791 h0
  · exact exists_5792 h0
  · exact exists_5793 h0
  · exact exists_5794 h0
  · exact exists_5795 h0
  · exact exists_5796 h0
  · exact exists_5797 h0
  · exact exists_5798 h0
  · exact exists_5799 h0
  · exact exists_5800 h0

private theorem of_range (n : ℕ) (hlo : 5651 ≤ n) (hN : n ≤ 5800) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  rcases Nat.lt_or_ge n 5676 with h5676 | h5676
  · exact block_5651_5675 n hlo (Nat.lt_succ_iff.mp h5676) h0
  rcases Nat.lt_or_ge n 5701 with h5701 | h5701
  · exact block_5676_5700 n h5676 (Nat.lt_succ_iff.mp h5701) h0
  rcases Nat.lt_or_ge n 5726 with h5726 | h5726
  · exact block_5701_5725 n h5701 (Nat.lt_succ_iff.mp h5726) h0
  rcases Nat.lt_or_ge n 5751 with h5751 | h5751
  · exact block_5726_5750 n h5726 (Nat.lt_succ_iff.mp h5751) h0
  rcases Nat.lt_or_ge n 5776 with h5776 | h5776
  · exact block_5751_5775 n h5751 (Nat.lt_succ_iff.mp h5776) h0
  exact block_5776_5800 n h5776 hN h0

def H1 : Prop := ∀ n : ℕ, 5650 < n → n ≤ 5800 → n ≠ 11 ^ 6 → ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n

def H2 : Prop := ∀ n : ℕ, 5800 < n → n ≠ 11 ^ 6 → ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 5651 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a276711_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 5800
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a276711_R1_H2_R1_H2_R1_H2_R1_H2_R1
