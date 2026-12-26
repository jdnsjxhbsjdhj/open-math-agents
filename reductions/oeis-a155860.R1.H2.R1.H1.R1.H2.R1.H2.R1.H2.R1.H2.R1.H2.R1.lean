import OMAReductions.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155860.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_801 : ∃ a b : ℕ, (6 * 801 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 801 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_802 : ∃ a b : ℕ, (6 * 802 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 802 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_803 : ∃ a b : ℕ, (6 * 803 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 803 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_804 : ∃ a b : ℕ, (6 * 804 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 804 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_805 : ∃ a b : ℕ, (6 * 805 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 805 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_806 : ∃ a b : ℕ, (6 * 806 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 806 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_807 : ∃ a b : ℕ, (6 * 807 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 807 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_808 : ∃ a b : ℕ, (6 * 808 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 808 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_809 : ∃ a b : ℕ, (6 * 809 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 809 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_810 : ∃ a b : ℕ, (6 * 810 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 810 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_811 : ∃ a b : ℕ, (6 * 811 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 811 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_812 : ∃ a b : ℕ, (6 * 812 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 812 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_813 : ∃ a b : ℕ, (6 * 813 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 813 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_814 : ∃ a b : ℕ, (6 * 814 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 814 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_815 : ∃ a b : ℕ, (6 * 815 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 815 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_816 : ∃ a b : ℕ, (6 * 816 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 816 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_817 : ∃ a b : ℕ, (6 * 817 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 817 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_818 : ∃ a b : ℕ, (6 * 818 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 818 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_819 : ∃ a b : ℕ, (6 * 819 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 819 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_820 : ∃ a b : ℕ, (6 * 820 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 820 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_821 : ∃ a b : ℕ, (6 * 821 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 821 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_822 : ∃ a b : ℕ, (6 * 822 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 822 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_823 : ∃ a b : ℕ, (6 * 823 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 823 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_824 : ∃ a b : ℕ, (6 * 824 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 824 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_825 : ∃ a b : ℕ, (6 * 825 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 825 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_826 : ∃ a b : ℕ, (6 * 826 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 826 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_827 : ∃ a b : ℕ, (6 * 827 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 827 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_828 : ∃ a b : ℕ, (6 * 828 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 828 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_829 : ∃ a b : ℕ, (6 * 829 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 829 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_830 : ∃ a b : ℕ, (6 * 830 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 830 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_831 : ∃ a b : ℕ, (6 * 831 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 831 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_832 : ∃ a b : ℕ, (6 * 832 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 832 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_833 : ∃ a b : ℕ, (6 * 833 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 833 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_834 : ∃ a b : ℕ, (6 * 834 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 834 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_835 : ∃ a b : ℕ, (6 * 835 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 835 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_836 : ∃ a b : ℕ, (6 * 836 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 836 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_837 : ∃ a b : ℕ, (6 * 837 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 837 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_838 : ∃ a b : ℕ, (6 * 838 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 838 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_839 : ∃ a b : ℕ, (6 * 839 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 839 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_840 : ∃ a b : ℕ, (6 * 840 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 840 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_841 : ∃ a b : ℕ, (6 * 841 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 841 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_842 : ∃ a b : ℕ, (6 * 842 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 842 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_843 : ∃ a b : ℕ, (6 * 843 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 843 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_844 : ∃ a b : ℕ, (6 * 844 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 844 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_845 : ∃ a b : ℕ, (6 * 845 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 845 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_846 : ∃ a b : ℕ, (6 * 846 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 846 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_847 : ∃ a b : ℕ, (6 * 847 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 847 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_848 : ∃ a b : ℕ, (6 * 848 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 848 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_849 : ∃ a b : ℕ, (6 * 849 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 849 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_850 : ∃ a b : ℕ, (6 * 850 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 850 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_851 : ∃ a b : ℕ, (6 * 851 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 851 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_852 : ∃ a b : ℕ, (6 * 852 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 852 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_853 : ∃ a b : ℕ, (6 * 853 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 853 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_854 : ∃ a b : ℕ, (6 * 854 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 854 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_855 : ∃ a b : ℕ, (6 * 855 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 855 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_856 : ∃ a b : ℕ, (6 * 856 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 856 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_857 : ∃ a b : ℕ, (6 * 857 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 857 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_858 : ∃ a b : ℕ, (6 * 858 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 858 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_859 : ∃ a b : ℕ, (6 * 859 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 859 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_860 : ∃ a b : ℕ, (6 * 860 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 860 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_861 : ∃ a b : ℕ, (6 * 861 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 861 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_862 : ∃ a b : ℕ, (6 * 862 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 862 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_863 : ∃ a b : ℕ, (6 * 863 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 863 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_864 : ∃ a b : ℕ, (6 * 864 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 864 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_865 : ∃ a b : ℕ, (6 * 865 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 865 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_866 : ∃ a b : ℕ, (6 * 866 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 866 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_867 : ∃ a b : ℕ, (6 * 867 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 867 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_868 : ∃ a b : ℕ, (6 * 868 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 868 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_869 : ∃ a b : ℕ, (6 * 869 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 869 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_870 : ∃ a b : ℕ, (6 * 870 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 870 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_871 : ∃ a b : ℕ, (6 * 871 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 871 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_872 : ∃ a b : ℕ, (6 * 872 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 872 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_873 : ∃ a b : ℕ, (6 * 873 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 873 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_874 : ∃ a b : ℕ, (6 * 874 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 874 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_875 : ∃ a b : ℕ, (6 * 875 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 875 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_876 : ∃ a b : ℕ, (6 * 876 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 876 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_877 : ∃ a b : ℕ, (6 * 877 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 877 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_878 : ∃ a b : ℕ, (6 * 878 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 878 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_879 : ∃ a b : ℕ, (6 * 879 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 879 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_880 : ∃ a b : ℕ, (6 * 880 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 880 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_881 : ∃ a b : ℕ, (6 * 881 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 881 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_882 : ∃ a b : ℕ, (6 * 882 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 882 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_883 : ∃ a b : ℕ, (6 * 883 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 883 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_884 : ∃ a b : ℕ, (6 * 884 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 884 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_885 : ∃ a b : ℕ, (6 * 885 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 885 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_886 : ∃ a b : ℕ, (6 * 886 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 886 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_887 : ∃ a b : ℕ, (6 * 887 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 887 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_888 : ∃ a b : ℕ, (6 * 888 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 888 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_889 : ∃ a b : ℕ, (6 * 889 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 889 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_890 : ∃ a b : ℕ, (6 * 890 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 890 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_891 : ∃ a b : ℕ, (6 * 891 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 891 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_892 : ∃ a b : ℕ, (6 * 892 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 892 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_893 : ∃ a b : ℕ, (6 * 893 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 893 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_894 : ∃ a b : ℕ, (6 * 894 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 894 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_895 : ∃ a b : ℕ, (6 * 895 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 895 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_896 : ∃ a b : ℕ, (6 * 896 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 896 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_897 : ∃ a b : ℕ, (6 * 897 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 897 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_898 : ∃ a b : ℕ, (6 * 898 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 898 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_899 : ∃ a b : ℕ, (6 * 899 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 899 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_900 : ∃ a b : ℕ, (6 * 900 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 900 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_901 : ∃ a b : ℕ, (6 * 901 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 901 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_902 : ∃ a b : ℕ, (6 * 902 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 902 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_903 : ∃ a b : ℕ, (6 * 903 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 903 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_904 : ∃ a b : ℕ, (6 * 904 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 904 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_905 : ∃ a b : ℕ, (6 * 905 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 905 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_906 : ∃ a b : ℕ, (6 * 906 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 906 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_907 : ∃ a b : ℕ, (6 * 907 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 907 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_908 : ∃ a b : ℕ, (6 * 908 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 908 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_909 : ∃ a b : ℕ, (6 * 909 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 909 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_910 : ∃ a b : ℕ, (6 * 910 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 910 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_911 : ∃ a b : ℕ, (6 * 911 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 911 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_912 : ∃ a b : ℕ, (6 * 912 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 912 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_913 : ∃ a b : ℕ, (6 * 913 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 913 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_914 : ∃ a b : ℕ, (6 * 914 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 914 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_915 : ∃ a b : ℕ, (6 * 915 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 915 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_916 : ∃ a b : ℕ, (6 * 916 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 916 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_917 : ∃ a b : ℕ, (6 * 917 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 917 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_918 : ∃ a b : ℕ, (6 * 918 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 918 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_919 : ∃ a b : ℕ, (6 * 919 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 919 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_920 : ∃ a b : ℕ, (6 * 920 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 920 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_921 : ∃ a b : ℕ, (6 * 921 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 921 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_922 : ∃ a b : ℕ, (6 * 922 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 922 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_923 : ∃ a b : ℕ, (6 * 923 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 923 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_924 : ∃ a b : ℕ, (6 * 924 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 924 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_925 : ∃ a b : ℕ, (6 * 925 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 925 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_926 : ∃ a b : ℕ, (6 * 926 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 926 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_927 : ∃ a b : ℕ, (6 * 927 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 927 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_928 : ∃ a b : ℕ, (6 * 928 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 928 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_929 : ∃ a b : ℕ, (6 * 929 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 929 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_930 : ∃ a b : ℕ, (6 * 930 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 930 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_931 : ∃ a b : ℕ, (6 * 931 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 931 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_932 : ∃ a b : ℕ, (6 * 932 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 932 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_933 : ∃ a b : ℕ, (6 * 933 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 933 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_934 : ∃ a b : ℕ, (6 * 934 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 934 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_935 : ∃ a b : ℕ, (6 * 935 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 935 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_936 : ∃ a b : ℕ, (6 * 936 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 936 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_937 : ∃ a b : ℕ, (6 * 937 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 937 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_938 : ∃ a b : ℕ, (6 * 938 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 938 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_939 : ∃ a b : ℕ, (6 * 939 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 939 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_940 : ∃ a b : ℕ, (6 * 940 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 940 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_941 : ∃ a b : ℕ, (6 * 941 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 941 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_942 : ∃ a b : ℕ, (6 * 942 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 942 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_943 : ∃ a b : ℕ, (6 * 943 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 943 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_944 : ∃ a b : ℕ, (6 * 944 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 944 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_945 : ∃ a b : ℕ, (6 * 945 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 945 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_946 : ∃ a b : ℕ, (6 * 946 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 946 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_947 : ∃ a b : ℕ, (6 * 947 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 947 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_948 : ∃ a b : ℕ, (6 * 948 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 948 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_949 : ∃ a b : ℕ, (6 * 949 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 949 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_950 : ∃ a b : ℕ, (6 * 950 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 950 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩

private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_926
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950

private theorem of_range (n : ℕ) (hlo : 801 ≤ n) (hN : n ≤ 950) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n hlo (Nat.lt_succ_iff.mp h826)
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851)
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876)
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901)
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926)
  exact block_926_950 n h926 hN

def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 950 → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 950 < n → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 801 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 950
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
