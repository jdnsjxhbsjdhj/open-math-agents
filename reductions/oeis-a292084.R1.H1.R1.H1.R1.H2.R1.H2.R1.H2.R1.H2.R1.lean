import OMAReductions.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a292084.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_751 (hm : 751 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 751 - 1) * q :=
  by omega
private theorem exists_752 (hm : 752 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 752 - 1) * q :=
  ⟨9769, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 (hm : 753 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 753 - 1) * q :=
  by omega
private theorem exists_754 (hm : 754 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 754 - 1) * q :=
  ⟨3767, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (hm : 755 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 755 - 1) * q :=
  by omega
private theorem exists_756 (hm : 756 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 756 - 1) * q :=
  ⟨27953, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (hm : 757 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 757 - 1) * q :=
  by omega
private theorem exists_758 (hm : 758 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 758 - 1) * q :=
  ⟨28027, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (hm : 759 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 759 - 1) * q :=
  by omega
private theorem exists_760 (hm : 760 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 760 - 1) * q :=
  ⟨3797, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (hm : 761 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 761 - 1) * q :=
  by omega
private theorem exists_762 (hm : 762 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 762 - 1) * q :=
  ⟨46451, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (hm : 763 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 763 - 1) * q :=
  by omega
private theorem exists_764 (hm : 764 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 764 - 1) * q :=
  ⟨12979, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (hm : 765 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 765 - 1) * q :=
  by omega
private theorem exists_766 (hm : 766 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 766 - 1) * q :=
  ⟨86501, 113, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (hm : 767 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 767 - 1) * q :=
  by omega
private theorem exists_768 (hm : 768 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 768 - 1) * q :=
  ⟨46817, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (hm : 769 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 769 - 1) * q :=
  by omega
private theorem exists_770 (hm : 770 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 770 - 1) * q :=
  ⟨3847, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (hm : 771 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 771 - 1) * q :=
  by omega
private theorem exists_772 (hm : 772 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 772 - 1) * q :=
  ⟨87179, 113, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (hm : 773 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 773 - 1) * q :=
  by omega
private theorem exists_774 (hm : 774 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 774 - 1) * q :=
  ⟨28619, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (hm : 775 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 775 - 1) * q :=
  by omega
private theorem exists_776 (hm : 776 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 776 - 1) * q :=
  ⟨3877, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (hm : 777 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 777 - 1) * q :=
  by omega
private theorem exists_778 (hm : 778 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 778 - 1) * q :=
  ⟨13217, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (hm : 779 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 779 - 1) * q :=
  by omega
private theorem exists_780 (hm : 780 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 780 - 1) * q :=
  ⟨10133, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (hm : 781 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 781 - 1) * q :=
  by omega
private theorem exists_782 (hm : 782 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 782 - 1) * q :=
  ⟨3907, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (hm : 783 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 783 - 1) * q :=
  by omega
private theorem exists_784 (hm : 784 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 784 - 1) * q :=
  ⟨3917, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 (hm : 785 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 785 - 1) * q :=
  by omega
private theorem exists_786 (hm : 786 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 786 - 1) * q :=
  ⟨10211, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (hm : 787 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 787 - 1) * q :=
  by omega
private theorem exists_788 (hm : 788 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 788 - 1) * q :=
  ⟨29137, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (hm : 789 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 789 - 1) * q :=
  by omega
private theorem exists_790 (hm : 790 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 790 - 1) * q :=
  ⟨3947, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (hm : 791 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 791 - 1) * q :=
  by omega
private theorem exists_792 (hm : 792 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 792 - 1) * q :=
  ⟨10289, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 (hm : 793 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 793 - 1) * q :=
  by omega
private theorem exists_794 (hm : 794 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 794 - 1) * q :=
  ⟨3967, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (hm : 795 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 795 - 1) * q :=
  by omega
private theorem exists_796 (hm : 796 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 796 - 1) * q :=
  ⟨13523, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (hm : 797 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 797 - 1) * q :=
  by omega
private theorem exists_798 (hm : 798 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 798 - 1) * q :=
  ⟨48647, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (hm : 799 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 799 - 1) * q :=
  by omega
private theorem exists_800 (hm : 800 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 800 - 1) * q :=
  ⟨13591, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_801 (hm : 801 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 801 - 1) * q :=
  by omega
private theorem exists_802 (hm : 802 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 802 - 1) * q :=
  ⟨4007, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (hm : 803 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 803 - 1) * q :=
  by omega
private theorem exists_804 (hm : 804 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 804 - 1) * q :=
  ⟨145433, 181, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (hm : 805 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 805 - 1) * q :=
  by omega
private theorem exists_806 (hm : 806 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 806 - 1) * q :=
  ⟨4027, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (hm : 807 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 807 - 1) * q :=
  by omega
private theorem exists_808 (hm : 808 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 808 - 1) * q :=
  ⟨23417, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (hm : 809 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 809 - 1) * q :=
  by omega
private theorem exists_810 (hm : 810 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 810 - 1) * q :=
  ⟨59093, 73, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (hm : 811 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 811 - 1) * q :=
  by omega
private theorem exists_812 (hm : 812 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 812 - 1) * q :=
  ⟨4057, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (hm : 813 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 813 - 1) * q :=
  by omega
private theorem exists_814 (hm : 814 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 814 - 1) * q :=
  ⟨13829, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (hm : 815 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 815 - 1) * q :=
  by omega
private theorem exists_816 (hm : 816 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 816 - 1) * q :=
  ⟨10601, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (hm : 817 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 817 - 1) * q :=
  by omega
private theorem exists_818 (hm : 818 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 818 - 1) * q :=
  ⟨10627, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (hm : 819 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 819 - 1) * q :=
  by omega
private theorem exists_820 (hm : 820 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 820 - 1) * q :=
  ⟨13931, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (hm : 821 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 821 - 1) * q :=
  by omega
private theorem exists_822 (hm : 822 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 822 - 1) * q :=
  ⟨50111, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (hm : 823 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 823 - 1) * q :=
  by omega
private theorem exists_824 (hm : 824 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 824 - 1) * q :=
  ⟨13999, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (hm : 825 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 825 - 1) * q :=
  by omega
private theorem exists_826 (hm : 826 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 826 - 1) * q :=
  ⟨4127, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (hm : 827 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 827 - 1) * q :=
  by omega
private theorem exists_828 (hm : 828 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 828 - 1) * q :=
  ⟨90197, 109, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (hm : 829 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 829 - 1) * q :=
  by omega
private theorem exists_830 (hm : 830 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 830 - 1) * q :=
  ⟨43963, 53, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (hm : 831 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 831 - 1) * q :=
  by omega
private theorem exists_832 (hm : 832 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 832 - 1) * q :=
  ⟨4157, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 (hm : 833 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 833 - 1) * q :=
  by omega
private theorem exists_834 (hm : 834 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 834 - 1) * q :=
  ⟨30839, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 (hm : 835 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 835 - 1) * q :=
  by omega
private theorem exists_836 (hm : 836 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 836 - 1) * q :=
  ⟨4177, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (hm : 837 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 837 - 1) * q :=
  by omega
private theorem exists_838 (hm : 838 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 838 - 1) * q :=
  ⟨34337, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (hm : 839 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 839 - 1) * q :=
  by omega
private theorem exists_840 (hm : 840 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 840 - 1) * q :=
  ⟨61283, 73, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (hm : 841 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 841 - 1) * q :=
  by omega
private theorem exists_842 (hm : 842 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 842 - 1) * q :=
  ⟨10939, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (hm : 843 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 843 - 1) * q :=
  by omega
private theorem exists_844 (hm : 844 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 844 - 1) * q :=
  ⟨4217, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (hm : 845 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 845 - 1) * q :=
  by omega
private theorem exists_846 (hm : 846 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 846 - 1) * q :=
  ⟨82013, 97, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (hm : 847 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 847 - 1) * q :=
  by omega
private theorem exists_848 (hm : 848 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 848 - 1) * q :=
  ⟨14407, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (hm : 849 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 849 - 1) * q :=
  by omega
private theorem exists_850 (hm : 850 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 850 - 1) * q :=
  ⟨116381, 137, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (hm : 851 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 851 - 1) * q :=
  by omega
private theorem exists_852 (hm : 852 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 852 - 1) * q :=
  ⟨11069, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (hm : 853 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 853 - 1) * q :=
  by omega
private theorem exists_854 (hm : 854 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 854 - 1) * q :=
  ⟨116929, 137, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (hm : 855 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 855 - 1) * q :=
  by omega
private theorem exists_856 (hm : 856 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 856 - 1) * q :=
  ⟨14543, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (hm : 857 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 857 - 1) * q :=
  by omega
private theorem exists_858 (hm : 858 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 858 - 1) * q :=
  ⟨31727, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (hm : 859 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 859 - 1) * q :=
  by omega
private theorem exists_860 (hm : 860 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 860 - 1) * q :=
  ⟨4297, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (hm : 861 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 861 - 1) * q :=
  by omega
private theorem exists_862 (hm : 862 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 862 - 1) * q :=
  ⟨45659, 53, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (hm : 863 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 863 - 1) * q :=
  by omega
private theorem exists_864 (hm : 864 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 864 - 1) * q :=
  ⟨52673, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (hm : 865 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 865 - 1) * q :=
  by omega
private theorem exists_866 (hm : 866 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 866 - 1) * q :=
  ⟨4327, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (hm : 867 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 867 - 1) * q :=
  by omega
private theorem exists_868 (hm : 868 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 868 - 1) * q :=
  ⟨4337, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (hm : 869 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 869 - 1) * q :=
  by omega
private theorem exists_870 (hm : 870 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 870 - 1) * q :=
  ⟨63473, 73, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (hm : 871 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 871 - 1) * q :=
  by omega
private theorem exists_872 (hm : 872 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 872 - 1) * q :=
  ⟨4357, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (hm : 873 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 873 - 1) * q :=
  by omega
private theorem exists_874 (hm : 874 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 874 - 1) * q :=
  ⟨88223, 101, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (hm : 875 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 875 - 1) * q :=
  by omega
private theorem exists_876 (hm : 876 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 876 - 1) * q :=
  ⟨95429, 109, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (hm : 877 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 877 - 1) * q :=
  by omega
private theorem exists_878 (hm : 878 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 878 - 1) * q :=
  ⟨25447, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (hm : 879 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 879 - 1) * q :=
  by omega
private theorem exists_880 (hm : 880 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 880 - 1) * q :=
  ⟨4397, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 (hm : 881 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 881 - 1) * q :=
  by omega
private theorem exists_882 (hm : 882 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 882 - 1) * q :=
  ⟨476891, 541, (lucas_prime 476891 2 [2, 5, 103, 463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (hm : 883 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 883 - 1) * q :=
  by omega
private theorem exists_884 (hm : 884 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 884 - 1) * q :=
  ⟨25621, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (hm : 885 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 885 - 1) * q :=
  by omega
private theorem exists_886 (hm : 886 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 886 - 1) * q :=
  ⟨15053, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (hm : 887 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 887 - 1) * q :=
  by omega
private theorem exists_888 (hm : 888 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 888 - 1) * q :=
  ⟨96737, 109, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (hm : 889 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 889 - 1) * q :=
  by omega
private theorem exists_890 (hm : 890 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 890 - 1) * q :=
  ⟨4447, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (hm : 891 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 891 - 1) * q :=
  by omega
private theorem exists_892 (hm : 892 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 892 - 1) * q :=
  ⟨4457, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (hm : 893 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 893 - 1) * q :=
  by omega
private theorem exists_894 (hm : 894 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 894 - 1) * q :=
  ⟨54503, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (hm : 895 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 895 - 1) * q :=
  by omega
private theorem exists_896 (hm : 896 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 896 - 1) * q :=
  ⟨25969, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (hm : 897 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 897 - 1) * q :=
  by omega
private theorem exists_898 (hm : 898 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 898 - 1) * q :=
  ⟨90647, 101, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (hm : 899 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 899 - 1) * q :=
  by omega
private theorem exists_900 (hm : 900 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 900 - 1) * q :=
  ⟨54869, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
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
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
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
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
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

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  exact block_876_900 n h876 hN h0

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

def H2 : Prop := ∀ n : ℕ, 900 < n → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
