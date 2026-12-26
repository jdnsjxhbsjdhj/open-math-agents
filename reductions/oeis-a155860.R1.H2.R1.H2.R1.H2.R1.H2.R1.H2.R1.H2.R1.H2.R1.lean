import OMAReductions.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155860.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_801 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 801 + 1) : ∃ a b : ℕ, (6 * 801 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_802 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 802 + 1) : ∃ a b : ℕ, (6 * 802 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_803 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 803 + 1) : ∃ a b : ℕ, (6 * 803 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_804 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 804 + 1) : ∃ a b : ℕ, (6 * 804 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_805 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 805 + 1) : ∃ a b : ℕ, (6 * 805 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_806 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 806 + 1) : ∃ a b : ℕ, (6 * 806 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_807 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 807 + 1) : ∃ a b : ℕ, (6 * 807 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_808 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 808 + 1) : ∃ a b : ℕ, (6 * 808 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_809 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 809 + 1) : ∃ a b : ℕ, (6 * 809 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨1, 3, (by norm_num)⟩
private theorem exists_810 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 810 + 1) : ∃ a b : ℕ, (6 * 810 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, (by norm_num)⟩
private theorem exists_811 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 811 + 1) : ∃ a b : ℕ, (6 * 811 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_812 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 812 + 1) : ∃ a b : ℕ, (6 * 812 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_813 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 813 + 1) : ∃ a b : ℕ, (6 * 813 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_814 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 814 + 1) : ∃ a b : ℕ, (6 * 814 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_815 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 815 + 1) : ∃ a b : ℕ, (6 * 815 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_816 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 816 + 1) : ∃ a b : ℕ, (6 * 816 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_817 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 817 + 1) : ∃ a b : ℕ, (6 * 817 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_818 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 818 + 1) : ∃ a b : ℕ, (6 * 818 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 6, (by norm_num)⟩
private theorem exists_819 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 819 + 1) : ∃ a b : ℕ, (6 * 819 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_820 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 820 + 1) : ∃ a b : ℕ, (6 * 820 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_821 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 821 + 1) : ∃ a b : ℕ, (6 * 821 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_822 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 822 + 1) : ∃ a b : ℕ, (6 * 822 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_823 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 823 + 1) : ∃ a b : ℕ, (6 * 823 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_824 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 824 + 1) : ∃ a b : ℕ, (6 * 824 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_825 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 825 + 1) : ∃ a b : ℕ, (6 * 825 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_826 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 826 + 1) : ∃ a b : ℕ, (6 * 826 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_827 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 827 + 1) : ∃ a b : ℕ, (6 * 827 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_828 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 828 + 1) : ∃ a b : ℕ, (6 * 828 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_829 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 829 + 1) : ∃ a b : ℕ, (6 * 829 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_830 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 830 + 1) : ∃ a b : ℕ, (6 * 830 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_831 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 831 + 1) : ∃ a b : ℕ, (6 * 831 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_832 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 832 + 1) : ∃ a b : ℕ, (6 * 832 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_833 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 833 + 1) : ∃ a b : ℕ, (6 * 833 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_834 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 834 + 1) : ∃ a b : ℕ, (6 * 834 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 8, (by norm_num)⟩
private theorem exists_835 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 835 + 1) : ∃ a b : ℕ, (6 * 835 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_836 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 836 + 1) : ∃ a b : ℕ, (6 * 836 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_837 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 837 + 1) : ∃ a b : ℕ, (6 * 837 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_838 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 838 + 1) : ∃ a b : ℕ, (6 * 838 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_839 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 839 + 1) : ∃ a b : ℕ, (6 * 839 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_840 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 840 + 1) : ∃ a b : ℕ, (6 * 840 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_841 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 841 + 1) : ∃ a b : ℕ, (6 * 841 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_842 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 842 + 1) : ∃ a b : ℕ, (6 * 842 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_843 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 843 + 1) : ∃ a b : ℕ, (6 * 843 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_844 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 844 + 1) : ∃ a b : ℕ, (6 * 844 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_845 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 845 + 1) : ∃ a b : ℕ, (6 * 845 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_846 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 846 + 1) : ∃ a b : ℕ, (6 * 846 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_847 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 847 + 1) : ∃ a b : ℕ, (6 * 847 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_848 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 848 + 1) : ∃ a b : ℕ, (6 * 848 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_849 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 849 + 1) : ∃ a b : ℕ, (6 * 849 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_850 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 850 + 1) : ∃ a b : ℕ, (6 * 850 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_851 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 851 + 1) : ∃ a b : ℕ, (6 * 851 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_852 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 852 + 1) : ∃ a b : ℕ, (6 * 852 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_853 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 853 + 1) : ∃ a b : ℕ, (6 * 853 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_854 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 854 + 1) : ∃ a b : ℕ, (6 * 854 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_855 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 855 + 1) : ∃ a b : ℕ, (6 * 855 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_856 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 856 + 1) : ∃ a b : ℕ, (6 * 856 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_857 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 857 + 1) : ∃ a b : ℕ, (6 * 857 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, (by norm_num)⟩
private theorem exists_858 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 858 + 1) : ∃ a b : ℕ, (6 * 858 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_859 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 859 + 1) : ∃ a b : ℕ, (6 * 859 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_860 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 860 + 1) : ∃ a b : ℕ, (6 * 860 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_861 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 861 + 1) : ∃ a b : ℕ, (6 * 861 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_862 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 862 + 1) : ∃ a b : ℕ, (6 * 862 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_863 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 863 + 1) : ∃ a b : ℕ, (6 * 863 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_864 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 864 + 1) : ∃ a b : ℕ, (6 * 864 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_865 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 865 + 1) : ∃ a b : ℕ, (6 * 865 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, (by norm_num)⟩
private theorem exists_866 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 866 + 1) : ∃ a b : ℕ, (6 * 866 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_867 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 867 + 1) : ∃ a b : ℕ, (6 * 867 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_868 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 868 + 1) : ∃ a b : ℕ, (6 * 868 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 8, (by norm_num)⟩
private theorem exists_869 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 869 + 1) : ∃ a b : ℕ, (6 * 869 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_870 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 870 + 1) : ∃ a b : ℕ, (6 * 870 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_871 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 871 + 1) : ∃ a b : ℕ, (6 * 871 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, (by norm_num)⟩
private theorem exists_872 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 872 + 1) : ∃ a b : ℕ, (6 * 872 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_873 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 873 + 1) : ∃ a b : ℕ, (6 * 873 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_874 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 874 + 1) : ∃ a b : ℕ, (6 * 874 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_875 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 875 + 1) : ∃ a b : ℕ, (6 * 875 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_876 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 876 + 1) : ∃ a b : ℕ, (6 * 876 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_877 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 877 + 1) : ∃ a b : ℕ, (6 * 877 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_878 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 878 + 1) : ∃ a b : ℕ, (6 * 878 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_879 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 879 + 1) : ∃ a b : ℕ, (6 * 879 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_880 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 880 + 1) : ∃ a b : ℕ, (6 * 880 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_881 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 881 + 1) : ∃ a b : ℕ, (6 * 881 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_882 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 882 + 1) : ∃ a b : ℕ, (6 * 882 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_883 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 883 + 1) : ∃ a b : ℕ, (6 * 883 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_884 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 884 + 1) : ∃ a b : ℕ, (6 * 884 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_885 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 885 + 1) : ∃ a b : ℕ, (6 * 885 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_886 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 886 + 1) : ∃ a b : ℕ, (6 * 886 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_887 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 887 + 1) : ∃ a b : ℕ, (6 * 887 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_888 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 888 + 1) : ∃ a b : ℕ, (6 * 888 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_889 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 889 + 1) : ∃ a b : ℕ, (6 * 889 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_890 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 890 + 1) : ∃ a b : ℕ, (6 * 890 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_891 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 891 + 1) : ∃ a b : ℕ, (6 * 891 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_892 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 892 + 1) : ∃ a b : ℕ, (6 * 892 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_893 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 893 + 1) : ∃ a b : ℕ, (6 * 893 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_894 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 894 + 1) : ∃ a b : ℕ, (6 * 894 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_895 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 895 + 1) : ∃ a b : ℕ, (6 * 895 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_896 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 896 + 1) : ∃ a b : ℕ, (6 * 896 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_897 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 897 + 1) : ∃ a b : ℕ, (6 * 897 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_898 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 898 + 1) : ∃ a b : ℕ, (6 * 898 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_899 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 899 + 1) : ∃ a b : ℕ, (6 * 899 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_900 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 900 + 1) : ∃ a b : ℕ, (6 * 900 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_901 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 901 + 1) : ∃ a b : ℕ, (6 * 901 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_902 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 902 + 1) : ∃ a b : ℕ, (6 * 902 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_903 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 903 + 1) : ∃ a b : ℕ, (6 * 903 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_904 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 904 + 1) : ∃ a b : ℕ, (6 * 904 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_905 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 905 + 1) : ∃ a b : ℕ, (6 * 905 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_906 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 906 + 1) : ∃ a b : ℕ, (6 * 906 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_907 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 907 + 1) : ∃ a b : ℕ, (6 * 907 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_908 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 908 + 1) : ∃ a b : ℕ, (6 * 908 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_909 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 909 + 1) : ∃ a b : ℕ, (6 * 909 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_910 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 910 + 1) : ∃ a b : ℕ, (6 * 910 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, (by norm_num)⟩
private theorem exists_911 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 911 + 1) : ∃ a b : ℕ, (6 * 911 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_912 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 912 + 1) : ∃ a b : ℕ, (6 * 912 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_913 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 913 + 1) : ∃ a b : ℕ, (6 * 913 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_914 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 914 + 1) : ∃ a b : ℕ, (6 * 914 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_915 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 915 + 1) : ∃ a b : ℕ, (6 * 915 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_916 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 916 + 1) : ∃ a b : ℕ, (6 * 916 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_917 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 917 + 1) : ∃ a b : ℕ, (6 * 917 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_918 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 918 + 1) : ∃ a b : ℕ, (6 * 918 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_919 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 919 + 1) : ∃ a b : ℕ, (6 * 919 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_920 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 920 + 1) : ∃ a b : ℕ, (6 * 920 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_921 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 921 + 1) : ∃ a b : ℕ, (6 * 921 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_922 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 922 + 1) : ∃ a b : ℕ, (6 * 922 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_923 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 923 + 1) : ∃ a b : ℕ, (6 * 923 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_924 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 924 + 1) : ∃ a b : ℕ, (6 * 924 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_925 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 925 + 1) : ∃ a b : ℕ, (6 * 925 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_926 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 926 + 1) : ∃ a b : ℕ, (6 * 926 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_927 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 927 + 1) : ∃ a b : ℕ, (6 * 927 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, (by norm_num)⟩
private theorem exists_928 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 928 + 1) : ∃ a b : ℕ, (6 * 928 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_929 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 929 + 1) : ∃ a b : ℕ, (6 * 929 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_930 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 930 + 1) : ∃ a b : ℕ, (6 * 930 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_931 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 931 + 1) : ∃ a b : ℕ, (6 * 931 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_932 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 932 + 1) : ∃ a b : ℕ, (6 * 932 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_933 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 933 + 1) : ∃ a b : ℕ, (6 * 933 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_934 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 934 + 1) : ∃ a b : ℕ, (6 * 934 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_935 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 935 + 1) : ∃ a b : ℕ, (6 * 935 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_936 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 936 + 1) : ∃ a b : ℕ, (6 * 936 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_937 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 937 + 1) : ∃ a b : ℕ, (6 * 937 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_938 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 938 + 1) : ∃ a b : ℕ, (6 * 938 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_939 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 939 + 1) : ∃ a b : ℕ, (6 * 939 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_940 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 940 + 1) : ∃ a b : ℕ, (6 * 940 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_941 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 941 + 1) : ∃ a b : ℕ, (6 * 941 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_942 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 942 + 1) : ∃ a b : ℕ, (6 * 942 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_943 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 943 + 1) : ∃ a b : ℕ, (6 * 943 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_944 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 944 + 1) : ∃ a b : ℕ, (6 * 944 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_945 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 945 + 1) : ∃ a b : ℕ, (6 * 945 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_946 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 946 + 1) : ∃ a b : ℕ, (6 * 946 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_947 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 947 + 1) : ∃ a b : ℕ, (6 * 947 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_948 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 948 + 1) : ∃ a b : ℕ, (6 * 948 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_949 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 949 + 1) : ∃ a b : ℕ, (6 * 949 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_950 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 950 + 1) : ∃ a b : ℕ, (6 * 950 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩

private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
  · exact exists_805 h0
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
  · exact exists_855 h0
  · exact exists_856 h0
  · exact exists_857 h0
  · exact exists_858 h0
  · exact exists_859 h0
  · exact exists_860 h0
  · exact exists_861 h0
  · exact exists_862 h0
  · exact exists_863 h0
  · exact exists_864 h0
  · exact exists_865 h0
  · exact exists_866 h0
  · exact exists_867 h0
  · exact exists_868 h0
  · exact exists_869 h0
  · exact exists_870 h0
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0

private theorem of_range (n : ℕ) (hlo : 801 ≤ n) (hN : n ≤ 950) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n hlo (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0
  exact block_926_950 n h926 hN h0

def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 950 → (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) → ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 950 < n → (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) → ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 801 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 950
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
