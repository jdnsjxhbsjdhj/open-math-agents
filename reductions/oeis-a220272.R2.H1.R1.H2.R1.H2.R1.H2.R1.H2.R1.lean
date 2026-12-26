import OMAReductions.R_oeis_a220272_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a220272.R2.H1.R1.H2.R1.H2.R1.H2.R1 at n = 903 (cases in [754, 903]). -/

namespace OMA.R_oeis_a220272_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_754 (hm : 754 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 754 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_755 (hm : 755 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 755 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_756 (hm : 756 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 756 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 747, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_757 (hm : 757 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 757 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_758 (hm : 758 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 758 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_759 (hm : 759 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 759 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 755, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_760 (hm : 760 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 760 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_761 (hm : 761 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 761 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_762 (hm : 762 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 762 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 753, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_763 (hm : 763 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 763 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_764 (hm : 764 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 764 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_765 (hm : 765 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 765 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 729, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_766 (hm : 766 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 766 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_767 (hm : 767 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 767 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_768 (hm : 768 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 768 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 732, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_769 (hm : 769 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 769 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_770 (hm : 770 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 770 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_771 (hm : 771 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 771 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 767, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_772 (hm : 772 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 772 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_773 (hm : 773 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 773 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_774 (hm : 774 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 774 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 770, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_775 (hm : 775 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 775 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_776 (hm : 776 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 776 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_777 (hm : 777 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 777 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 696, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_778 (hm : 778 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 778 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_779 (hm : 779 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 779 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_780 (hm : 780 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 780 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 755, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_781 (hm : 781 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 781 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_782 (hm : 782 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 782 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_783 (hm : 783 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 783 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 774, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_784 (hm : 784 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 784 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_785 (hm : 785 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 785 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_786 (hm : 786 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 786 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 750, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_787 (hm : 787 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 787 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_788 (hm : 788 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 788 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_789 (hm : 789 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 789 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 780, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_790 (hm : 790 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 790 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_791 (hm : 791 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 791 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_792 (hm : 792 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 792 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 767, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_793 (hm : 793 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 793 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_794 (hm : 794 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 794 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_795 (hm : 795 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 795 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 791, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_796 (hm : 796 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 796 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_797 (hm : 797 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 797 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_798 (hm : 798 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 798 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 789, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_799 (hm : 799 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 799 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_800 (hm : 800 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 800 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_801 (hm : 801 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 801 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 797, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_802 (hm : 802 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 802 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_803 (hm : 803 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 803 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_804 (hm : 804 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 804 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 779, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_805 (hm : 805 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 805 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_806 (hm : 806 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 806 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_807 (hm : 807 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 807 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 798, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_808 (hm : 808 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 808 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_809 (hm : 809 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 809 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_810 (hm : 810 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 810 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 729, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_811 (hm : 811 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 811 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_812 (hm : 812 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 812 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_813 (hm : 813 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 813 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 788, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_814 (hm : 814 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 814 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_815 (hm : 815 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 815 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_816 (hm : 816 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 816 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 735, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_817 (hm : 817 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 817 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_818 (hm : 818 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 818 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_819 (hm : 819 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 819 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 815, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_820 (hm : 820 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 820 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_821 (hm : 821 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 821 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_822 (hm : 822 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 822 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 818, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_823 (hm : 823 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 823 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_824 (hm : 824 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 824 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_825 (hm : 825 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 825 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 789, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_826 (hm : 826 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 826 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_827 (hm : 827 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 827 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_828 (hm : 828 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 828 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨15, 603, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_829 (hm : 829 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 829 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_830 (hm : 830 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 830 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_831 (hm : 831 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 831 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 827, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_832 (hm : 832 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 832 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_833 (hm : 833 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 833 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_834 (hm : 834 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 834 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 830, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_835 (hm : 835 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 835 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_836 (hm : 836 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 836 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_837 (hm : 837 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 837 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 833, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_838 (hm : 838 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 838 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_839 (hm : 839 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 839 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_840 (hm : 840 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 840 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 836, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_841 (hm : 841 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 841 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_842 (hm : 842 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 842 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_843 (hm : 843 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 843 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 834, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_844 (hm : 844 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 844 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_845 (hm : 845 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 845 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_846 (hm : 846 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 846 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 837, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_847 (hm : 847 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 847 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_848 (hm : 848 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 848 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_849 (hm : 849 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 849 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 840, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_850 (hm : 850 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 850 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_851 (hm : 851 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 851 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_852 (hm : 852 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 852 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 848, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_853 (hm : 853 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 853 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_854 (hm : 854 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 854 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_855 (hm : 855 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 855 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 774, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_856 (hm : 856 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 856 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_857 (hm : 857 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 857 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_858 (hm : 858 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 858 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 833, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_859 (hm : 859 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 859 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_860 (hm : 860 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 860 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_861 (hm : 861 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 861 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨12, 717, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_862 (hm : 862 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 862 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_863 (hm : 863 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 863 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_864 (hm : 864 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 864 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 839, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_865 (hm : 865 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 865 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_866 (hm : 866 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 866 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_867 (hm : 867 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 867 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 858, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_868 (hm : 868 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 868 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_869 (hm : 869 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 869 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_870 (hm : 870 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 870 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 866, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_871 (hm : 871 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 871 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_872 (hm : 872 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 872 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_873 (hm : 873 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 873 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨18, 549, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_874 (hm : 874 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 874 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_875 (hm : 875 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 875 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_876 (hm : 876 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 876 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 840, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_877 (hm : 877 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 877 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_878 (hm : 878 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 878 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_879 (hm : 879 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 879 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 875, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_880 (hm : 880 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 880 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_881 (hm : 881 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 881 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_882 (hm : 882 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 882 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 878, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_883 (hm : 883 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 883 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_884 (hm : 884 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 884 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_885 (hm : 885 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 885 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 860, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_886 (hm : 886 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 886 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_887 (hm : 887 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 887 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_888 (hm : 888 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 888 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 879, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_889 (hm : 889 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 889 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_890 (hm : 890 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 890 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_891 (hm : 891 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 891 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 887, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_892 (hm : 892 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 892 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_893 (hm : 893 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 893 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_894 (hm : 894 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 894 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 890, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_895 (hm : 895 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 895 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_896 (hm : 896 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 896 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_897 (hm : 897 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 897 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 893, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_898 (hm : 898 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 898 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_899 (hm : 899 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 899 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_900 (hm : 900 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 900 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 896, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_901 (hm : 901 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 901 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_902 (hm : 902 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 902 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_903 (hm : 903 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 903 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 878, by norm_num, by norm_num, by norm_num, (by norm_num)⟩

private theorem block_754_778 (n : ℕ) (hlo : 754 ≤ n) (hhi : n ≤ 778) (h0 : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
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
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
private theorem block_779_803 (n : ℕ) (hlo : 779 ≤ n) (hhi : n ≤ 803) (h0 : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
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
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
private theorem block_804_828 (n : ℕ) (hlo : 804 ≤ n) (hhi : n ≤ 828) (h0 : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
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
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
private theorem block_829_853 (n : ℕ) (hlo : 829 ≤ n) (hhi : n ≤ 853) (h0 : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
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
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
private theorem block_854_878 (n : ℕ) (hlo : 854 ≤ n) (hhi : n ≤ 878) (h0 : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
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
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
private theorem block_879_903 (n : ℕ) (hlo : 879 ≤ n) (hhi : n ≤ 903) (h0 : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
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
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0

private theorem of_range (n : ℕ) (hlo : 754 ≤ n) (hN : n ≤ 903) (h0 : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  rcases Nat.lt_or_ge n 779 with h779 | h779
  · exact block_754_778 n hlo (Nat.lt_succ_iff.mp h779) h0
  rcases Nat.lt_or_ge n 804 with h804 | h804
  · exact block_779_803 n h779 (Nat.lt_succ_iff.mp h804) h0
  rcases Nat.lt_or_ge n 829 with h829 | h829
  · exact block_804_828 n h804 (Nat.lt_succ_iff.mp h829) h0
  rcases Nat.lt_or_ge n 854 with h854 | h854
  · exact block_829_853 n h829 (Nat.lt_succ_iff.mp h854) h0
  rcases Nat.lt_or_ge n 879 with h879 | h879
  · exact block_854_878 n h854 (Nat.lt_succ_iff.mp h879) h0
  exact block_879_903 n h879 hN h0

def H1 : Prop := ∀ n : ℕ, 753 < n → n ≤ 903 → n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

def H2 : Prop := ∀ n : ℕ, 903 < n → n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 754 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a220272_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 903
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a220272_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
