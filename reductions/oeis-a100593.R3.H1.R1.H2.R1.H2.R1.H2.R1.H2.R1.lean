import OMAReductions.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a100593.R3.H1.R1.H2.R1.H2.R1.H2.R1 at n = 917 (cases in [768, 917]). -/

namespace OMA.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_768 (he : Even 768) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 768 :=
  ⟨7, 761, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_769 (he : Even 769) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 769 :=
  absurd he (by decide)
private theorem exists_770 (he : Even 770) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 770 :=
  ⟨13, 757, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_771 (he : Even 771) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 771 :=
  absurd he (by decide)
private theorem exists_772 (he : Even 772) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 772 :=
  ⟨3, 769, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_773 (he : Even 773) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 773 :=
  absurd he (by decide)
private theorem exists_774 (he : Even 774) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 774 :=
  ⟨5, 769, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_775 (he : Even 775) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 775 :=
  absurd he (by decide)
private theorem exists_776 (he : Even 776) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 776 :=
  ⟨3, 773, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_777 (he : Even 777) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 777 :=
  absurd he (by decide)
private theorem exists_778 (he : Even 778) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 778 :=
  ⟨5, 773, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_779 (he : Even 779) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 779 :=
  absurd he (by decide)
private theorem exists_780 (he : Even 780) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 780 :=
  ⟨7, 773, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_781 (he : Even 781) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 781 :=
  absurd he (by decide)
private theorem exists_782 (he : Even 782) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 782 :=
  ⟨13, 769, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_783 (he : Even 783) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 783 :=
  absurd he (by decide)
private theorem exists_784 (he : Even 784) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 784 :=
  ⟨11, 773, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_785 (he : Even 785) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 785 :=
  absurd he (by decide)
private theorem exists_786 (he : Even 786) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 786 :=
  ⟨13, 773, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_787 (he : Even 787) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 787 :=
  absurd he (by decide)
private theorem exists_788 (he : Even 788) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 788 :=
  ⟨19, 769, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_789 (he : Even 789) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 789 :=
  absurd he (by decide)
private theorem exists_790 (he : Even 790) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 790 :=
  ⟨3, 787, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_791 (he : Even 791) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 791 :=
  absurd he (by decide)
private theorem exists_792 (he : Even 792) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 792 :=
  ⟨5, 787, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_793 (he : Even 793) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 793 :=
  absurd he (by decide)
private theorem exists_794 (he : Even 794) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 794 :=
  ⟨7, 787, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_795 (he : Even 795) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 795 :=
  absurd he (by decide)
private theorem exists_796 (he : Even 796) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 796 :=
  ⟨23, 773, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_797 (he : Even 797) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 797 :=
  absurd he (by decide)
private theorem exists_798 (he : Even 798) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 798 :=
  ⟨11, 787, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_799 (he : Even 799) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 799 :=
  absurd he (by decide)
private theorem exists_800 (he : Even 800) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 800 :=
  ⟨3, 797, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_801 (he : Even 801) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 801 :=
  absurd he (by decide)
private theorem exists_802 (he : Even 802) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 802 :=
  ⟨5, 797, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_803 (he : Even 803) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 803 :=
  absurd he (by decide)
private theorem exists_804 (he : Even 804) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 804 :=
  ⟨7, 797, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_805 (he : Even 805) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 805 :=
  absurd he (by decide)
private theorem exists_806 (he : Even 806) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 806 :=
  ⟨19, 787, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_807 (he : Even 807) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 807 :=
  absurd he (by decide)
private theorem exists_808 (he : Even 808) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 808 :=
  ⟨11, 797, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_809 (he : Even 809) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 809 :=
  absurd he (by decide)
private theorem exists_810 (he : Even 810) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 810 :=
  ⟨13, 797, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_811 (he : Even 811) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 811 :=
  absurd he (by decide)
private theorem exists_812 (he : Even 812) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 812 :=
  ⟨3, 809, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_813 (he : Even 813) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 813 :=
  absurd he (by decide)
private theorem exists_814 (he : Even 814) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 814 :=
  ⟨3, 811, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_815 (he : Even 815) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 815 :=
  absurd he (by decide)
private theorem exists_816 (he : Even 816) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 816 :=
  ⟨5, 811, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_817 (he : Even 817) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 817 :=
  absurd he (by decide)
private theorem exists_818 (he : Even 818) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 818 :=
  ⟨7, 811, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_819 (he : Even 819) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 819 :=
  absurd he (by decide)
private theorem exists_820 (he : Even 820) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 820 :=
  ⟨11, 809, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_821 (he : Even 821) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 821 :=
  absurd he (by decide)
private theorem exists_822 (he : Even 822) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 822 :=
  ⟨11, 811, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_823 (he : Even 823) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 823 :=
  absurd he (by decide)
private theorem exists_824 (he : Even 824) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 824 :=
  ⟨3, 821, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_825 (he : Even 825) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 825 :=
  absurd he (by decide)
private theorem exists_826 (he : Even 826) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 826 :=
  ⟨3, 823, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_827 (he : Even 827) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 827 :=
  absurd he (by decide)
private theorem exists_828 (he : Even 828) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 828 :=
  ⟨5, 823, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_829 (he : Even 829) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 829 :=
  absurd he (by decide)
private theorem exists_830 (he : Even 830) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 830 :=
  ⟨3, 827, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_831 (he : Even 831) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 831 :=
  absurd he (by decide)
private theorem exists_832 (he : Even 832) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 832 :=
  ⟨3, 829, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_833 (he : Even 833) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 833 :=
  absurd he (by decide)
private theorem exists_834 (he : Even 834) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 834 :=
  ⟨5, 829, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_835 (he : Even 835) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 835 :=
  absurd he (by decide)
private theorem exists_836 (he : Even 836) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 836 :=
  ⟨7, 829, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_837 (he : Even 837) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 837 :=
  absurd he (by decide)
private theorem exists_838 (he : Even 838) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 838 :=
  ⟨11, 827, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_839 (he : Even 839) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 839 :=
  absurd he (by decide)
private theorem exists_840 (he : Even 840) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 840 :=
  ⟨11, 829, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_841 (he : Even 841) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 841 :=
  absurd he (by decide)
private theorem exists_842 (he : Even 842) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 842 :=
  ⟨3, 839, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_843 (he : Even 843) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 843 :=
  absurd he (by decide)
private theorem exists_844 (he : Even 844) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 844 :=
  ⟨5, 839, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_845 (he : Even 845) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 845 :=
  absurd he (by decide)
private theorem exists_846 (he : Even 846) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 846 :=
  ⟨7, 839, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_847 (he : Even 847) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 847 :=
  absurd he (by decide)
private theorem exists_848 (he : Even 848) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 848 :=
  ⟨19, 829, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_849 (he : Even 849) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 849 :=
  absurd he (by decide)
private theorem exists_850 (he : Even 850) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 850 :=
  ⟨11, 839, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_851 (he : Even 851) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 851 :=
  absurd he (by decide)
private theorem exists_852 (he : Even 852) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 852 :=
  ⟨13, 839, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_853 (he : Even 853) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 853 :=
  absurd he (by decide)
private theorem exists_854 (he : Even 854) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 854 :=
  ⟨31, 823, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_855 (he : Even 855) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 855 :=
  absurd he (by decide)
private theorem exists_856 (he : Even 856) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 856 :=
  ⟨3, 853, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_857 (he : Even 857) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 857 :=
  absurd he (by decide)
private theorem exists_858 (he : Even 858) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 858 :=
  ⟨5, 853, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_859 (he : Even 859) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 859 :=
  absurd he (by decide)
private theorem exists_860 (he : Even 860) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 860 :=
  ⟨3, 857, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_861 (he : Even 861) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 861 :=
  absurd he (by decide)
private theorem exists_862 (he : Even 862) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 862 :=
  ⟨3, 859, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_863 (he : Even 863) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 863 :=
  absurd he (by decide)
private theorem exists_864 (he : Even 864) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 864 :=
  ⟨5, 859, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_865 (he : Even 865) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 865 :=
  absurd he (by decide)
private theorem exists_866 (he : Even 866) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 866 :=
  ⟨3, 863, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_867 (he : Even 867) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 867 :=
  absurd he (by decide)
private theorem exists_868 (he : Even 868) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 868 :=
  ⟨5, 863, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_869 (he : Even 869) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 869 :=
  absurd he (by decide)
private theorem exists_870 (he : Even 870) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 870 :=
  ⟨7, 863, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_871 (he : Even 871) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 871 :=
  absurd he (by decide)
private theorem exists_872 (he : Even 872) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 872 :=
  ⟨13, 859, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_873 (he : Even 873) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 873 :=
  absurd he (by decide)
private theorem exists_874 (he : Even 874) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 874 :=
  ⟨11, 863, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_875 (he : Even 875) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 875 :=
  absurd he (by decide)
private theorem exists_876 (he : Even 876) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 876 :=
  ⟨13, 863, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_877 (he : Even 877) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 877 :=
  absurd he (by decide)
private theorem exists_878 (he : Even 878) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 878 :=
  ⟨19, 859, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_879 (he : Even 879) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 879 :=
  absurd he (by decide)
private theorem exists_880 (he : Even 880) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 880 :=
  ⟨3, 877, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_881 (he : Even 881) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 881 :=
  absurd he (by decide)
private theorem exists_882 (he : Even 882) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 882 :=
  ⟨5, 877, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_883 (he : Even 883) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 883 :=
  absurd he (by decide)
private theorem exists_884 (he : Even 884) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 884 :=
  ⟨3, 881, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_885 (he : Even 885) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 885 :=
  absurd he (by decide)
private theorem exists_886 (he : Even 886) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 886 :=
  ⟨3, 883, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_887 (he : Even 887) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 887 :=
  absurd he (by decide)
private theorem exists_888 (he : Even 888) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 888 :=
  ⟨5, 883, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_889 (he : Even 889) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 889 :=
  absurd he (by decide)
private theorem exists_890 (he : Even 890) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 890 :=
  ⟨3, 887, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_891 (he : Even 891) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 891 :=
  absurd he (by decide)
private theorem exists_892 (he : Even 892) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 892 :=
  ⟨5, 887, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_893 (he : Even 893) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 893 :=
  absurd he (by decide)
private theorem exists_894 (he : Even 894) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 894 :=
  ⟨7, 887, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_895 (he : Even 895) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 895 :=
  absurd he (by decide)
private theorem exists_896 (he : Even 896) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 896 :=
  ⟨13, 883, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_897 (he : Even 897) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 897 :=
  absurd he (by decide)
private theorem exists_898 (he : Even 898) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 898 :=
  ⟨11, 887, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_899 (he : Even 899) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 899 :=
  absurd he (by decide)
private theorem exists_900 (he : Even 900) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 900 :=
  ⟨13, 887, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_901 (he : Even 901) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 901 :=
  absurd he (by decide)
private theorem exists_902 (he : Even 902) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 902 :=
  ⟨19, 883, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_903 (he : Even 903) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 903 :=
  absurd he (by decide)
private theorem exists_904 (he : Even 904) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 904 :=
  ⟨17, 887, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_905 (he : Even 905) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 905 :=
  absurd he (by decide)
private theorem exists_906 (he : Even 906) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 906 :=
  ⟨19, 887, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_907 (he : Even 907) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 907 :=
  absurd he (by decide)
private theorem exists_908 (he : Even 908) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 908 :=
  ⟨31, 877, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_909 (he : Even 909) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 909 :=
  absurd he (by decide)
private theorem exists_910 (he : Even 910) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 910 :=
  ⟨3, 907, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_911 (he : Even 911) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 911 :=
  absurd he (by decide)
private theorem exists_912 (he : Even 912) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 912 :=
  ⟨5, 907, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_913 (he : Even 913) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 913 :=
  absurd he (by decide)
private theorem exists_914 (he : Even 914) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 914 :=
  ⟨3, 911, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_915 (he : Even 915) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 915 :=
  absurd he (by decide)
private theorem exists_916 (he : Even 916) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 916 :=
  ⟨5, 911, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_917 (he : Even 917) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 917 :=
  absurd he (by decide)

private theorem block_768_792 (n : ℕ) (hlo : 768 ≤ n) (hhi : n ≤ 792) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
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
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
private theorem block_793_817 (n : ℕ) (hlo : 793 ≤ n) (hhi : n ≤ 817) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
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
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
private theorem block_818_842 (n : ℕ) (hlo : 818 ≤ n) (hhi : n ≤ 842) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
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
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
private theorem block_843_867 (n : ℕ) (hlo : 843 ≤ n) (hhi : n ≤ 867) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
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
  · exact exists_859 h0
  · exact exists_860 h0
  · exact exists_861 h0
  · exact exists_862 h0
  · exact exists_863 h0
  · exact exists_864 h0
  · exact exists_865 h0
  · exact exists_866 h0
  · exact exists_867 h0
private theorem block_868_892 (n : ℕ) (hlo : 868 ≤ n) (hhi : n ≤ 892) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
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
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
private theorem block_893_917 (n : ℕ) (hlo : 893 ≤ n) (hhi : n ≤ 917) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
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
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0

private theorem of_range (n : ℕ) (hlo : 768 ≤ n) (hN : n ≤ 917) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  rcases Nat.lt_or_ge n 793 with h793 | h793
  · exact block_768_792 n hlo (Nat.lt_succ_iff.mp h793) h0
  rcases Nat.lt_or_ge n 818 with h818 | h818
  · exact block_793_817 n h793 (Nat.lt_succ_iff.mp h818) h0
  rcases Nat.lt_or_ge n 843 with h843 | h843
  · exact block_818_842 n h818 (Nat.lt_succ_iff.mp h843) h0
  rcases Nat.lt_or_ge n 868 with h868 | h868
  · exact block_843_867 n h843 (Nat.lt_succ_iff.mp h868) h0
  rcases Nat.lt_or_ge n 893 with h893 | h893
  · exact block_868_892 n h868 (Nat.lt_succ_iff.mp h893) h0
  exact block_893_917 n h893 hN h0

def H1 : Prop := ∀ n : ℕ, 767 < n → n ≤ 917 → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n

def H2 : Prop := ∀ n : ℕ, 917 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 768 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 917
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
