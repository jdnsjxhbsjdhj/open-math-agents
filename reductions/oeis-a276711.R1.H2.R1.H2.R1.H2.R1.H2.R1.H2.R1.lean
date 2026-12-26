import OMAReductions.R_oeis_a276711_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a276711.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 5950 (cases in [5801, 5950]). -/

namespace OMA.R_oeis_a276711_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_5801 (hne : 5801 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5801 :=
  ⟨5737, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5802 (hne : 5802 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5802 :=
  ⟨5441, 19, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5803 (hne : 5803 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5803 :=
  ⟨5659, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5804 (hne : 5804 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5804 :=
  ⟨5779, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5805 (hne : 5805 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5805 :=
  ⟨5801, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5806 (hne : 5806 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5806 :=
  ⟨5581, 15, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5807 (hne : 5807 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5807 :=
  ⟨5791, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5808 (hne : 5808 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5808 :=
  ⟨5783, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5809 (hne : 5809 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5809 :=
  ⟨5233, 24, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5810 (hne : 5810 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5810 :=
  ⟨5801, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5811 (hne : 5811 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5811 :=
  ⟨5807, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5812 (hne : 5812 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5812 :=
  ⟨4723, 33, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5813 (hne : 5813 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5813 :=
  ⟨5749, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5814 (hne : 5814 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5814 :=
  ⟨5693, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5815 (hne : 5815 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5815 :=
  ⟨5779, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5816 (hne : 5816 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5816 :=
  ⟨5807, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5817 (hne : 5817 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5817 :=
  ⟨5813, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5818 (hne : 5818 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5818 :=
  ⟨5737, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5819 (hne : 5819 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5819 :=
  ⟨5783, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5820 (hne : 5820 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5820 :=
  ⟨5651, 13, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5821 (hne : 5821 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5821 :=
  ⟨4057, 42, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5822 (hne : 5822 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5822 :=
  ⟨5813, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5823 (hne : 5823 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5823 :=
  ⟨5807, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5824 (hne : 5824 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5824 :=
  ⟨5743, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5825 (hne : 5825 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5825 :=
  ⟨5821, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5826 (hne : 5826 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5826 :=
  ⟨5801, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5827 (hne : 5827 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5827 :=
  ⟨5791, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5828 (hne : 5828 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5828 :=
  ⟨5779, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5829 (hne : 5829 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5829 :=
  ⟨5813, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5830 (hne : 5830 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5830 :=
  ⟨5821, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5831 (hne : 5831 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5831 :=
  ⟨5827, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5832 (hne : 5832 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5832 :=
  ⟨5807, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5833 (hne : 5833 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5833 :=
  ⟨5689, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5834 (hne : 5834 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5834 :=
  ⟨5393, 21, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5835 (hne : 5835 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5835 :=
  ⟨5639, 14, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5836 (hne : 5836 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5836 :=
  ⟨5827, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5837 (hne : 5837 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5837 :=
  ⟨5821, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5838 (hne : 5838 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5838 :=
  ⟨5813, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5839 (hne : 5839 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5839 :=
  ⟨2239, 60, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5840 (hne : 5840 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5840 :=
  ⟨5791, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5841 (hne : 5841 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5841 :=
  ⟨5741, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5842 (hne : 5842 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5842 :=
  ⟨5113, 27, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5843 (hne : 5843 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5843 :=
  ⟨5839, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5844 (hne : 5844 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5844 :=
  ⟨5483, 19, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5845 (hne : 5845 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5845 :=
  ⟨5701, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5846 (hne : 5846 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5846 :=
  ⟨5821, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5847 (hne : 5847 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5847 :=
  ⟨5843, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5848 (hne : 5848 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5848 :=
  ⟨5839, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5849 (hne : 5849 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5849 :=
  ⟨5813, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5850 (hne : 5850 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5850 :=
  ⟨5801, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5851 (hne : 5851 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5851 :=
  ⟨5527, 18, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5852 (hne : 5852 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5852 :=
  ⟨5843, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5853 (hne : 5853 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5853 :=
  ⟨5849, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5854 (hne : 5854 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5854 :=
  ⟨5413, 21, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5855 (hne : 5855 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5855 :=
  ⟨5851, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5856 (hne : 5856 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5856 :=
  ⟨5807, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5857 (hne : 5857 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5857 :=
  ⟨5821, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5858 (hne : 5858 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5858 :=
  ⟨5849, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5859 (hne : 5859 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5859 :=
  ⟨5843, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5860 (hne : 5860 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5860 :=
  ⟨5851, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5861 (hne : 5861 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5861 :=
  ⟨5857, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5862 (hne : 5862 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5862 :=
  ⟨5813, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5863 (hne : 5863 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5863 :=
  ⟨5827, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5864 (hne : 5864 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5864 :=
  ⟨5839, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5865 (hne : 5865 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5865 :=
  ⟨5861, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5866 (hne : 5866 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5866 :=
  ⟨5857, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5867 (hne : 5867 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5867 :=
  ⟨5851, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5868 (hne : 5868 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5868 :=
  ⟨5843, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5869 (hne : 5869 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5869 :=
  ⟨4969, 30, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5870 (hne : 5870 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5870 :=
  ⟨5861, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5871 (hne : 5871 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5871 :=
  ⟨5867, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5872 (hne : 5872 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5872 :=
  ⟨5791, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5873 (hne : 5873 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5873 :=
  ⟨5869, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5874 (hne : 5874 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5874 :=
  ⟨5849, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5875 (hne : 5875 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5875 :=
  ⟨5839, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5876 (hne : 5876 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5876 :=
  ⟨5867, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5877 (hne : 5877 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5877 :=
  ⟨5861, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5878 (hne : 5878 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5878 :=
  ⟨5869, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5879 (hne : 5879 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5879 :=
  ⟨5843, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5880 (hne : 5880 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5880 :=
  ⟨5711, 13, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5881 (hne : 5881 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5881 :=
  ⟨5737, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5882 (hne : 5882 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5882 :=
  ⟨5857, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5883 (hne : 5883 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5883 :=
  ⟨5879, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5884 (hne : 5884 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5884 :=
  ⟨5659, 15, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5885 (hne : 5885 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5885 :=
  ⟨5881, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5886 (hne : 5886 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5886 :=
  ⟨5861, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5887 (hne : 5887 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5887 :=
  ⟨5851, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5888 (hne : 5888 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5888 :=
  ⟨5879, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5889 (hne : 5889 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5889 :=
  ⟨5693, 14, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5890 (hne : 5890 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5890 :=
  ⟨5881, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5891 (hne : 5891 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5891 :=
  ⟨5827, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5892 (hne : 5892 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5892 :=
  ⟨5867, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5893 (hne : 5893 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5893 :=
  ⟨5857, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5894 (hne : 5894 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5894 :=
  ⟨5869, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5895 (hne : 5895 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5895 :=
  ⟨5879, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5896 (hne : 5896 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5896 :=
  ⟨5167, 27, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5897 (hne : 5897 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5897 :=
  ⟨5881, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5898 (hne : 5898 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5898 :=
  ⟨5849, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5899 (hne : 5899 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5899 :=
  ⟨5323, 24, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5900 (hne : 5900 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5900 :=
  ⟨5851, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5901 (hne : 5901 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5901 :=
  ⟨5897, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5902 (hne : 5902 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5902 :=
  ⟨5821, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5903 (hne : 5903 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5903 :=
  ⟨5867, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5904 (hne : 5904 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5904 :=
  ⟨5879, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5905 (hne : 5905 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5905 :=
  ⟨5869, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5906 (hne : 5906 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5906 :=
  ⟨5897, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5907 (hne : 5907 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5907 :=
  ⟨5903, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5908 (hne : 5908 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5908 :=
  ⟨5827, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5909 (hne : 5909 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5909 :=
  ⟨5653, 16, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5910 (hne : 5910 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5910 :=
  ⟨5861, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5911 (hne : 5911 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5911 :=
  ⟨5011, 30, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5912 (hne : 5912 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5912 :=
  ⟨5903, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5913 (hne : 5913 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5913 :=
  ⟨5897, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5914 (hne : 5914 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5914 :=
  ⟨5689, 15, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5915 (hne : 5915 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5915 :=
  ⟨5879, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5916 (hne : 5916 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5916 :=
  ⟨5867, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5917 (hne : 5917 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5917 :=
  ⟨5881, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5918 (hne : 5918 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5918 :=
  ⟨5869, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5919 (hne : 5919 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5919 :=
  ⟨5903, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5920 (hne : 5920 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5920 :=
  ⟨5839, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5921 (hne : 5921 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5921 :=
  ⟨5857, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5922 (hne : 5922 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5922 :=
  ⟨5897, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5923 (hne : 5923 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5923 :=
  ⟨5779, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5924 (hne : 5924 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5924 :=
  ⟨5843, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5925 (hne : 5925 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5925 :=
  ⟨5861, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5926 (hne : 5926 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5926 :=
  ⟨5701, 15, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5927 (hne : 5927 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5927 :=
  ⟨5923, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5928 (hne : 5928 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5928 :=
  ⟨5903, 5, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5929 (hne : 5929 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5929 :=
  ⟨5417, 8, 3, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5930 (hne : 5930 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5930 :=
  ⟨5881, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5931 (hne : 5931 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5931 :=
  ⟨5927, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5932 (hne : 5932 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5932 :=
  ⟨5923, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5933 (hne : 5933 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5933 :=
  ⟨5897, 6, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5934 (hne : 5934 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5934 :=
  ⟨5813, 11, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5935 (hne : 5935 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5935 :=
  ⟨5791, 12, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5936 (hne : 5936 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5936 :=
  ⟨5927, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5937 (hne : 5937 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5937 :=
  ⟨5741, 14, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5938 (hne : 5938 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5938 :=
  ⟨5857, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5939 (hne : 5939 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5939 :=
  ⟨5923, 4, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5940 (hne : 5940 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5940 :=
  ⟨5651, 17, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5941 (hne : 5941 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5941 :=
  ⟨4177, 42, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5942 (hne : 5942 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5942 :=
  ⟨5861, 9, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5943 (hne : 5943 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5943 :=
  ⟨5939, 2, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5944 (hne : 5944 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5944 :=
  ⟨5503, 21, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5945 (hne : 5945 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5945 :=
  ⟨5881, 8, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5946 (hne : 5946 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5946 :=
  ⟨5897, 7, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5947 (hne : 5947 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5947 :=
  ⟨5623, 18, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5948 (hne : 5948 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5948 :=
  ⟨5939, 3, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5949 (hne : 5949 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5949 :=
  ⟨5849, 10, 2, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_5950 (hne : 5950 ≠ 11 ^ 6) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5950 :=
  ⟨5869, 9, 2, (by norm_num), by norm_num, by norm_num⟩

private theorem block_5801_5825 (n : ℕ) (hlo : 5801 ≤ n) (hhi : n ≤ 5825) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5801 h0
  · exact exists_5802 h0
  · exact exists_5803 h0
  · exact exists_5804 h0
  · exact exists_5805 h0
  · exact exists_5806 h0
  · exact exists_5807 h0
  · exact exists_5808 h0
  · exact exists_5809 h0
  · exact exists_5810 h0
  · exact exists_5811 h0
  · exact exists_5812 h0
  · exact exists_5813 h0
  · exact exists_5814 h0
  · exact exists_5815 h0
  · exact exists_5816 h0
  · exact exists_5817 h0
  · exact exists_5818 h0
  · exact exists_5819 h0
  · exact exists_5820 h0
  · exact exists_5821 h0
  · exact exists_5822 h0
  · exact exists_5823 h0
  · exact exists_5824 h0
  · exact exists_5825 h0
private theorem block_5826_5850 (n : ℕ) (hlo : 5826 ≤ n) (hhi : n ≤ 5850) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5826 h0
  · exact exists_5827 h0
  · exact exists_5828 h0
  · exact exists_5829 h0
  · exact exists_5830 h0
  · exact exists_5831 h0
  · exact exists_5832 h0
  · exact exists_5833 h0
  · exact exists_5834 h0
  · exact exists_5835 h0
  · exact exists_5836 h0
  · exact exists_5837 h0
  · exact exists_5838 h0
  · exact exists_5839 h0
  · exact exists_5840 h0
  · exact exists_5841 h0
  · exact exists_5842 h0
  · exact exists_5843 h0
  · exact exists_5844 h0
  · exact exists_5845 h0
  · exact exists_5846 h0
  · exact exists_5847 h0
  · exact exists_5848 h0
  · exact exists_5849 h0
  · exact exists_5850 h0
private theorem block_5851_5875 (n : ℕ) (hlo : 5851 ≤ n) (hhi : n ≤ 5875) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5851 h0
  · exact exists_5852 h0
  · exact exists_5853 h0
  · exact exists_5854 h0
  · exact exists_5855 h0
  · exact exists_5856 h0
  · exact exists_5857 h0
  · exact exists_5858 h0
  · exact exists_5859 h0
  · exact exists_5860 h0
  · exact exists_5861 h0
  · exact exists_5862 h0
  · exact exists_5863 h0
  · exact exists_5864 h0
  · exact exists_5865 h0
  · exact exists_5866 h0
  · exact exists_5867 h0
  · exact exists_5868 h0
  · exact exists_5869 h0
  · exact exists_5870 h0
  · exact exists_5871 h0
  · exact exists_5872 h0
  · exact exists_5873 h0
  · exact exists_5874 h0
  · exact exists_5875 h0
private theorem block_5876_5900 (n : ℕ) (hlo : 5876 ≤ n) (hhi : n ≤ 5900) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5876 h0
  · exact exists_5877 h0
  · exact exists_5878 h0
  · exact exists_5879 h0
  · exact exists_5880 h0
  · exact exists_5881 h0
  · exact exists_5882 h0
  · exact exists_5883 h0
  · exact exists_5884 h0
  · exact exists_5885 h0
  · exact exists_5886 h0
  · exact exists_5887 h0
  · exact exists_5888 h0
  · exact exists_5889 h0
  · exact exists_5890 h0
  · exact exists_5891 h0
  · exact exists_5892 h0
  · exact exists_5893 h0
  · exact exists_5894 h0
  · exact exists_5895 h0
  · exact exists_5896 h0
  · exact exists_5897 h0
  · exact exists_5898 h0
  · exact exists_5899 h0
  · exact exists_5900 h0
private theorem block_5901_5925 (n : ℕ) (hlo : 5901 ≤ n) (hhi : n ≤ 5925) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5901 h0
  · exact exists_5902 h0
  · exact exists_5903 h0
  · exact exists_5904 h0
  · exact exists_5905 h0
  · exact exists_5906 h0
  · exact exists_5907 h0
  · exact exists_5908 h0
  · exact exists_5909 h0
  · exact exists_5910 h0
  · exact exists_5911 h0
  · exact exists_5912 h0
  · exact exists_5913 h0
  · exact exists_5914 h0
  · exact exists_5915 h0
  · exact exists_5916 h0
  · exact exists_5917 h0
  · exact exists_5918 h0
  · exact exists_5919 h0
  · exact exists_5920 h0
  · exact exists_5921 h0
  · exact exists_5922 h0
  · exact exists_5923 h0
  · exact exists_5924 h0
  · exact exists_5925 h0
private theorem block_5926_5950 (n : ℕ) (hlo : 5926 ≤ n) (hhi : n ≤ 5950) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5926 h0
  · exact exists_5927 h0
  · exact exists_5928 h0
  · exact exists_5929 h0
  · exact exists_5930 h0
  · exact exists_5931 h0
  · exact exists_5932 h0
  · exact exists_5933 h0
  · exact exists_5934 h0
  · exact exists_5935 h0
  · exact exists_5936 h0
  · exact exists_5937 h0
  · exact exists_5938 h0
  · exact exists_5939 h0
  · exact exists_5940 h0
  · exact exists_5941 h0
  · exact exists_5942 h0
  · exact exists_5943 h0
  · exact exists_5944 h0
  · exact exists_5945 h0
  · exact exists_5946 h0
  · exact exists_5947 h0
  · exact exists_5948 h0
  · exact exists_5949 h0
  · exact exists_5950 h0

private theorem of_range (n : ℕ) (hlo : 5801 ≤ n) (hN : n ≤ 5950) (h0 : n ≠ 11 ^ 6) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  rcases Nat.lt_or_ge n 5826 with h5826 | h5826
  · exact block_5801_5825 n hlo (Nat.lt_succ_iff.mp h5826) h0
  rcases Nat.lt_or_ge n 5851 with h5851 | h5851
  · exact block_5826_5850 n h5826 (Nat.lt_succ_iff.mp h5851) h0
  rcases Nat.lt_or_ge n 5876 with h5876 | h5876
  · exact block_5851_5875 n h5851 (Nat.lt_succ_iff.mp h5876) h0
  rcases Nat.lt_or_ge n 5901 with h5901 | h5901
  · exact block_5876_5900 n h5876 (Nat.lt_succ_iff.mp h5901) h0
  rcases Nat.lt_or_ge n 5926 with h5926 | h5926
  · exact block_5901_5925 n h5901 (Nat.lt_succ_iff.mp h5926) h0
  exact block_5926_5950 n h5926 hN h0

def H1 : Prop := ∀ n : ℕ, 5800 < n → n ≤ 5950 → n ≠ 11 ^ 6 → ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n

def H2 : Prop := ∀ n : ℕ, 5950 < n → n ≠ 11 ^ 6 → ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 5801 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a276711_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 5950
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a276711_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
