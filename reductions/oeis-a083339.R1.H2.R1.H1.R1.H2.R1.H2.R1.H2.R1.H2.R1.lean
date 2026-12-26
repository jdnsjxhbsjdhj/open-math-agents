import OMAReductions.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083339.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at k = 908 (cases in [759, 908]). -/

namespace OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_759 (hm : 759 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 759 :=
  ⟨7, 1511, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (hm : 760 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 760 :=
  absurd hm (by decide)
private theorem exists_761 (hm : 761 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 761 :=
  absurd hm (by decide)
private theorem exists_762 (hm : 762 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 762 :=
  absurd hm (by decide)
private theorem exists_763 (hm : 763 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 763 :=
  absurd hm (by decide)
private theorem exists_764 (hm : 764 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 764 :=
  absurd hm (by decide)
private theorem exists_765 (hm : 765 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 765 :=
  ⟨7, 1523, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (hm : 766 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 766 :=
  absurd hm (by decide)
private theorem exists_767 (hm : 767 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 767 :=
  absurd hm (by decide)
private theorem exists_768 (hm : 768 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 768 :=
  absurd hm (by decide)
private theorem exists_769 (hm : 769 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 769 :=
  absurd hm (by decide)
private theorem exists_770 (hm : 770 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 770 :=
  absurd hm (by decide)
private theorem exists_771 (hm : 771 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 771 :=
  ⟨19, 1523, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (hm : 772 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 772 :=
  absurd hm (by decide)
private theorem exists_773 (hm : 773 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 773 :=
  absurd hm (by decide)
private theorem exists_774 (hm : 774 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 774 :=
  absurd hm (by decide)
private theorem exists_775 (hm : 775 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 775 :=
  absurd hm (by decide)
private theorem exists_776 (hm : 776 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 776 :=
  absurd hm (by decide)
private theorem exists_777 (hm : 777 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 777 :=
  ⟨31, 1523, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (hm : 778 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 778 :=
  absurd hm (by decide)
private theorem exists_779 (hm : 779 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 779 :=
  absurd hm (by decide)
private theorem exists_780 (hm : 780 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 780 :=
  absurd hm (by decide)
private theorem exists_781 (hm : 781 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 781 :=
  absurd hm (by decide)
private theorem exists_782 (hm : 782 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 782 :=
  absurd hm (by decide)
private theorem exists_783 (hm : 783 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 783 :=
  ⟨7, 1559, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 (hm : 784 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 784 :=
  absurd hm (by decide)
private theorem exists_785 (hm : 785 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 785 :=
  absurd hm (by decide)
private theorem exists_786 (hm : 786 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 786 :=
  absurd hm (by decide)
private theorem exists_787 (hm : 787 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 787 :=
  absurd hm (by decide)
private theorem exists_788 (hm : 788 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 788 :=
  absurd hm (by decide)
private theorem exists_789 (hm : 789 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 789 :=
  ⟨7, 1571, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (hm : 790 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 790 :=
  absurd hm (by decide)
private theorem exists_791 (hm : 791 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 791 :=
  absurd hm (by decide)
private theorem exists_792 (hm : 792 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 792 :=
  absurd hm (by decide)
private theorem exists_793 (hm : 793 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 793 :=
  absurd hm (by decide)
private theorem exists_794 (hm : 794 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 794 :=
  absurd hm (by decide)
private theorem exists_795 (hm : 795 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 795 :=
  ⟨7, 1583, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (hm : 796 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 796 :=
  absurd hm (by decide)
private theorem exists_797 (hm : 797 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 797 :=
  absurd hm (by decide)
private theorem exists_798 (hm : 798 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 798 :=
  absurd hm (by decide)
private theorem exists_799 (hm : 799 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 799 :=
  absurd hm (by decide)
private theorem exists_800 (hm : 800 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 800 :=
  absurd hm (by decide)
private theorem exists_801 (hm : 801 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 801 :=
  ⟨19, 1583, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 (hm : 802 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 802 :=
  absurd hm (by decide)
private theorem exists_803 (hm : 803 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 803 :=
  absurd hm (by decide)
private theorem exists_804 (hm : 804 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 804 :=
  absurd hm (by decide)
private theorem exists_805 (hm : 805 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 805 :=
  absurd hm (by decide)
private theorem exists_806 (hm : 806 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 806 :=
  absurd hm (by decide)
private theorem exists_807 (hm : 807 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 807 :=
  ⟨7, 1607, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 (hm : 808 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 808 :=
  absurd hm (by decide)
private theorem exists_809 (hm : 809 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 809 :=
  absurd hm (by decide)
private theorem exists_810 (hm : 810 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 810 :=
  absurd hm (by decide)
private theorem exists_811 (hm : 811 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 811 :=
  absurd hm (by decide)
private theorem exists_812 (hm : 812 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 812 :=
  absurd hm (by decide)
private theorem exists_813 (hm : 813 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 813 :=
  ⟨7, 1619, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 (hm : 814 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 814 :=
  absurd hm (by decide)
private theorem exists_815 (hm : 815 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 815 :=
  absurd hm (by decide)
private theorem exists_816 (hm : 816 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 816 :=
  absurd hm (by decide)
private theorem exists_817 (hm : 817 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 817 :=
  absurd hm (by decide)
private theorem exists_818 (hm : 818 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 818 :=
  absurd hm (by decide)
private theorem exists_819 (hm : 819 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 819 :=
  ⟨19, 1619, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 (hm : 820 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 820 :=
  absurd hm (by decide)
private theorem exists_821 (hm : 821 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 821 :=
  absurd hm (by decide)
private theorem exists_822 (hm : 822 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 822 :=
  absurd hm (by decide)
private theorem exists_823 (hm : 823 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 823 :=
  absurd hm (by decide)
private theorem exists_824 (hm : 824 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 824 :=
  absurd hm (by decide)
private theorem exists_825 (hm : 825 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 825 :=
  ⟨13, 1637, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 (hm : 826 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 826 :=
  absurd hm (by decide)
private theorem exists_827 (hm : 827 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 827 :=
  absurd hm (by decide)
private theorem exists_828 (hm : 828 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 828 :=
  absurd hm (by decide)
private theorem exists_829 (hm : 829 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 829 :=
  absurd hm (by decide)
private theorem exists_830 (hm : 830 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 830 :=
  absurd hm (by decide)
private theorem exists_831 (hm : 831 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 831 :=
  ⟨43, 1619, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 (hm : 832 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 832 :=
  absurd hm (by decide)
private theorem exists_833 (hm : 833 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 833 :=
  absurd hm (by decide)
private theorem exists_834 (hm : 834 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 834 :=
  absurd hm (by decide)
private theorem exists_835 (hm : 835 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 835 :=
  absurd hm (by decide)
private theorem exists_836 (hm : 836 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 836 :=
  absurd hm (by decide)
private theorem exists_837 (hm : 837 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 837 :=
  ⟨7, 1667, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 (hm : 838 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 838 :=
  absurd hm (by decide)
private theorem exists_839 (hm : 839 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 839 :=
  absurd hm (by decide)
private theorem exists_840 (hm : 840 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 840 :=
  absurd hm (by decide)
private theorem exists_841 (hm : 841 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 841 :=
  absurd hm (by decide)
private theorem exists_842 (hm : 842 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 842 :=
  absurd hm (by decide)
private theorem exists_843 (hm : 843 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 843 :=
  ⟨19, 1667, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 (hm : 844 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 844 :=
  absurd hm (by decide)
private theorem exists_845 (hm : 845 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 845 :=
  absurd hm (by decide)
private theorem exists_846 (hm : 846 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 846 :=
  absurd hm (by decide)
private theorem exists_847 (hm : 847 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 847 :=
  absurd hm (by decide)
private theorem exists_848 (hm : 848 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 848 :=
  absurd hm (by decide)
private theorem exists_849 (hm : 849 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 849 :=
  ⟨31, 1667, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 (hm : 850 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 850 :=
  absurd hm (by decide)
private theorem exists_851 (hm : 851 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 851 :=
  absurd hm (by decide)
private theorem exists_852 (hm : 852 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 852 :=
  absurd hm (by decide)
private theorem exists_853 (hm : 853 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 853 :=
  absurd hm (by decide)
private theorem exists_854 (hm : 854 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 854 :=
  absurd hm (by decide)
private theorem exists_855 (hm : 855 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 855 :=
  ⟨13, 1697, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (hm : 856 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 856 :=
  absurd hm (by decide)
private theorem exists_857 (hm : 857 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 857 :=
  absurd hm (by decide)
private theorem exists_858 (hm : 858 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 858 :=
  absurd hm (by decide)
private theorem exists_859 (hm : 859 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 859 :=
  absurd hm (by decide)
private theorem exists_860 (hm : 860 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 860 :=
  absurd hm (by decide)
private theorem exists_861 (hm : 861 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 861 :=
  ⟨13, 1709, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (hm : 862 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 862 :=
  absurd hm (by decide)
private theorem exists_863 (hm : 863 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 863 :=
  absurd hm (by decide)
private theorem exists_864 (hm : 864 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 864 :=
  absurd hm (by decide)
private theorem exists_865 (hm : 865 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 865 :=
  absurd hm (by decide)
private theorem exists_866 (hm : 866 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 866 :=
  absurd hm (by decide)
private theorem exists_867 (hm : 867 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 867 :=
  ⟨13, 1721, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (hm : 868 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 868 :=
  absurd hm (by decide)
private theorem exists_869 (hm : 869 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 869 :=
  absurd hm (by decide)
private theorem exists_870 (hm : 870 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 870 :=
  absurd hm (by decide)
private theorem exists_871 (hm : 871 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 871 :=
  absurd hm (by decide)
private theorem exists_872 (hm : 872 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 872 :=
  absurd hm (by decide)
private theorem exists_873 (hm : 873 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 873 :=
  ⟨13, 1733, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 (hm : 874 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 874 :=
  absurd hm (by decide)
private theorem exists_875 (hm : 875 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 875 :=
  absurd hm (by decide)
private theorem exists_876 (hm : 876 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 876 :=
  absurd hm (by decide)
private theorem exists_877 (hm : 877 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 877 :=
  absurd hm (by decide)
private theorem exists_878 (hm : 878 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 878 :=
  absurd hm (by decide)
private theorem exists_879 (hm : 879 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 879 :=
  ⟨37, 1721, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 (hm : 880 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 880 :=
  absurd hm (by decide)
private theorem exists_881 (hm : 881 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 881 :=
  absurd hm (by decide)
private theorem exists_882 (hm : 882 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 882 :=
  absurd hm (by decide)
private theorem exists_883 (hm : 883 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 883 :=
  absurd hm (by decide)
private theorem exists_884 (hm : 884 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 884 :=
  absurd hm (by decide)
private theorem exists_885 (hm : 885 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 885 :=
  ⟨37, 1733, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 (hm : 886 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 886 :=
  absurd hm (by decide)
private theorem exists_887 (hm : 887 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 887 :=
  absurd hm (by decide)
private theorem exists_888 (hm : 888 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 888 :=
  absurd hm (by decide)
private theorem exists_889 (hm : 889 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 889 :=
  absurd hm (by decide)
private theorem exists_890 (hm : 890 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 890 :=
  absurd hm (by decide)
private theorem exists_891 (hm : 891 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 891 :=
  ⟨61, 1721, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (hm : 892 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 892 :=
  absurd hm (by decide)
private theorem exists_893 (hm : 893 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 893 :=
  absurd hm (by decide)
private theorem exists_894 (hm : 894 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 894 :=
  absurd hm (by decide)
private theorem exists_895 (hm : 895 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 895 :=
  absurd hm (by decide)
private theorem exists_896 (hm : 896 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 896 :=
  absurd hm (by decide)
private theorem exists_897 (hm : 897 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 897 :=
  ⟨7, 1787, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 (hm : 898 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 898 :=
  absurd hm (by decide)
private theorem exists_899 (hm : 899 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 899 :=
  absurd hm (by decide)
private theorem exists_900 (hm : 900 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 900 :=
  absurd hm (by decide)
private theorem exists_901 (hm : 901 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 901 :=
  absurd hm (by decide)
private theorem exists_902 (hm : 902 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 902 :=
  absurd hm (by decide)
private theorem exists_903 (hm : 903 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 903 :=
  ⟨19, 1787, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 (hm : 904 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 904 :=
  absurd hm (by decide)
private theorem exists_905 (hm : 905 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 905 :=
  absurd hm (by decide)
private theorem exists_906 (hm : 906 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 906 :=
  absurd hm (by decide)
private theorem exists_907 (hm : 907 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 907 :=
  absurd hm (by decide)
private theorem exists_908 (hm : 908 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 908 :=
  absurd hm (by decide)

private theorem block_759_783 (k : ℕ) (hlo : 759 ≤ k) (hhi : k ≤ 783) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_759 h0
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0
  · exact exists_763 h0
  · exact exists_764 h0
  · exact exists_765 h0
  · exact exists_766 h0
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0
private theorem block_784_808 (k : ℕ) (hlo : 784 ≤ k) (hhi : k ≤ 808) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
  · exact exists_805 h0
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
private theorem block_809_833 (k : ℕ) (hlo : 809 ≤ k) (hhi : k ≤ 833) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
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
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
private theorem block_834_858 (k : ℕ) (hlo : 834 ≤ k) (hhi : k ≤ 858) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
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
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
  · exact exists_855 h0
  · exact exists_856 h0
  · exact exists_857 h0
  · exact exists_858 h0
private theorem block_859_883 (k : ℕ) (hlo : 859 ≤ k) (hhi : k ≤ 883) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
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
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
private theorem block_884_908 (k : ℕ) (hlo : 884 ≤ k) (hhi : k ≤ 908) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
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
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0

private theorem of_range (k : ℕ) (hlo : 759 ≤ k) (hN : k ≤ 908) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  rcases Nat.lt_or_ge k 784 with h784 | h784
  · exact block_759_783 k hlo (Nat.lt_succ_iff.mp h784) h0
  rcases Nat.lt_or_ge k 809 with h809 | h809
  · exact block_784_808 k h784 (Nat.lt_succ_iff.mp h809) h0
  rcases Nat.lt_or_ge k 834 with h834 | h834
  · exact block_809_833 k h809 (Nat.lt_succ_iff.mp h834) h0
  rcases Nat.lt_or_ge k 859 with h859 | h859
  · exact block_834_858 k h834 (Nat.lt_succ_iff.mp h859) h0
  rcases Nat.lt_or_ge k 884 with h884 | h884
  · exact block_859_883 k h859 (Nat.lt_succ_iff.mp h884) h0
  exact block_884_908 k h884 hN h0

def H1 : Prop := ∀ k : ℕ, 758 < k → k ≤ 908 → k % 6 = 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k

def H2 : Prop := ∀ k : ℕ, 908 < k → k % 6 = 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 759 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 908
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
