import OMAReductions.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a035095.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at q = 904 (cases in [755, 904]). -/

namespace OMA.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_755 (hp : Nat.Prime 755) (hm : 755 % 3 = 2) (hx : ¬ (2*755+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 755 ∧ (k*755+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_756 (hp : Nat.Prime 756) (hm : 756 % 3 = 2) (hx : ¬ (2*756+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 756 ∧ (k*756+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_757 (hp : Nat.Prime 757) (hm : 757 % 3 = 2) (hx : ¬ (2*757+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 757 ∧ (k*757+1).Prime :=
  absurd hm (by decide)
private theorem exists_758 (hp : Nat.Prime 758) (hm : 758 % 3 = 2) (hx : ¬ (2*758+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 758 ∧ (k*758+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_759 (hp : Nat.Prime 759) (hm : 759 % 3 = 2) (hx : ¬ (2*759+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 759 ∧ (k*759+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_760 (hp : Nat.Prime 760) (hm : 760 % 3 = 2) (hx : ¬ (2*760+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 760 ∧ (k*760+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_761 (hp : Nat.Prime 761) (hm : 761 % 3 = 2) (hx : ¬ (2*761+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 761 ∧ (k*761+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_762 (hp : Nat.Prime 762) (hm : 762 % 3 = 2) (hx : ¬ (2*762+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 762 ∧ (k*762+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_763 (hp : Nat.Prime 763) (hm : 763 % 3 = 2) (hx : ¬ (2*763+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 763 ∧ (k*763+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_764 (hp : Nat.Prime 764) (hm : 764 % 3 = 2) (hx : ¬ (2*764+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 764 ∧ (k*764+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_765 (hp : Nat.Prime 765) (hm : 765 % 3 = 2) (hx : ¬ (2*765+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 765 ∧ (k*765+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_766 (hp : Nat.Prime 766) (hm : 766 % 3 = 2) (hx : ¬ (2*766+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 766 ∧ (k*766+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_767 (hp : Nat.Prime 767) (hm : 767 % 3 = 2) (hx : ¬ (2*767+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 767 ∧ (k*767+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_768 (hp : Nat.Prime 768) (hm : 768 % 3 = 2) (hx : ¬ (2*768+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 768 ∧ (k*768+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_769 (hp : Nat.Prime 769) (hm : 769 % 3 = 2) (hx : ¬ (2*769+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 769 ∧ (k*769+1).Prime :=
  absurd hm (by decide)
private theorem exists_770 (hp : Nat.Prime 770) (hm : 770 % 3 = 2) (hx : ¬ (2*770+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 770 ∧ (k*770+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_771 (hp : Nat.Prime 771) (hm : 771 % 3 = 2) (hx : ¬ (2*771+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 771 ∧ (k*771+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_772 (hp : Nat.Prime 772) (hm : 772 % 3 = 2) (hx : ¬ (2*772+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 772 ∧ (k*772+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_773 (hp : Nat.Prime 773) (hm : 773 % 3 = 2) (hx : ¬ (2*773+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 773 ∧ (k*773+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_774 (hp : Nat.Prime 774) (hm : 774 % 3 = 2) (hx : ¬ (2*774+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 774 ∧ (k*774+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_775 (hp : Nat.Prime 775) (hm : 775 % 3 = 2) (hx : ¬ (2*775+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 775 ∧ (k*775+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_776 (hp : Nat.Prime 776) (hm : 776 % 3 = 2) (hx : ¬ (2*776+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 776 ∧ (k*776+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_777 (hp : Nat.Prime 777) (hm : 777 % 3 = 2) (hx : ¬ (2*777+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 777 ∧ (k*777+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_778 (hp : Nat.Prime 778) (hm : 778 % 3 = 2) (hx : ¬ (2*778+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 778 ∧ (k*778+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_779 (hp : Nat.Prime 779) (hm : 779 % 3 = 2) (hx : ¬ (2*779+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 779 ∧ (k*779+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_780 (hp : Nat.Prime 780) (hm : 780 % 3 = 2) (hx : ¬ (2*780+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 780 ∧ (k*780+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_781 (hp : Nat.Prime 781) (hm : 781 % 3 = 2) (hx : ¬ (2*781+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 781 ∧ (k*781+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_782 (hp : Nat.Prime 782) (hm : 782 % 3 = 2) (hx : ¬ (2*782+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 782 ∧ (k*782+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_783 (hp : Nat.Prime 783) (hm : 783 % 3 = 2) (hx : ¬ (2*783+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 783 ∧ (k*783+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_784 (hp : Nat.Prime 784) (hm : 784 % 3 = 2) (hx : ¬ (2*784+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 784 ∧ (k*784+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_785 (hp : Nat.Prime 785) (hm : 785 % 3 = 2) (hx : ¬ (2*785+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 785 ∧ (k*785+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_786 (hp : Nat.Prime 786) (hm : 786 % 3 = 2) (hx : ¬ (2*786+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 786 ∧ (k*786+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_787 (hp : Nat.Prime 787) (hm : 787 % 3 = 2) (hx : ¬ (2*787+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 787 ∧ (k*787+1).Prime :=
  absurd hm (by decide)
private theorem exists_788 (hp : Nat.Prime 788) (hm : 788 % 3 = 2) (hx : ¬ (2*788+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 788 ∧ (k*788+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_789 (hp : Nat.Prime 789) (hm : 789 % 3 = 2) (hx : ¬ (2*789+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 789 ∧ (k*789+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_790 (hp : Nat.Prime 790) (hm : 790 % 3 = 2) (hx : ¬ (2*790+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 790 ∧ (k*790+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_791 (hp : Nat.Prime 791) (hm : 791 % 3 = 2) (hx : ¬ (2*791+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 791 ∧ (k*791+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_792 (hp : Nat.Prime 792) (hm : 792 % 3 = 2) (hx : ¬ (2*792+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 792 ∧ (k*792+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_793 (hp : Nat.Prime 793) (hm : 793 % 3 = 2) (hx : ¬ (2*793+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 793 ∧ (k*793+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_794 (hp : Nat.Prime 794) (hm : 794 % 3 = 2) (hx : ¬ (2*794+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 794 ∧ (k*794+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_795 (hp : Nat.Prime 795) (hm : 795 % 3 = 2) (hx : ¬ (2*795+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 795 ∧ (k*795+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_796 (hp : Nat.Prime 796) (hm : 796 % 3 = 2) (hx : ¬ (2*796+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 796 ∧ (k*796+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_797 (hp : Nat.Prime 797) (hm : 797 % 3 = 2) (hx : ¬ (2*797+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 797 ∧ (k*797+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_798 (hp : Nat.Prime 798) (hm : 798 % 3 = 2) (hx : ¬ (2*798+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 798 ∧ (k*798+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_799 (hp : Nat.Prime 799) (hm : 799 % 3 = 2) (hx : ¬ (2*799+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 799 ∧ (k*799+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_800 (hp : Nat.Prime 800) (hm : 800 % 3 = 2) (hx : ¬ (2*800+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 800 ∧ (k*800+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_801 (hp : Nat.Prime 801) (hm : 801 % 3 = 2) (hx : ¬ (2*801+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 801 ∧ (k*801+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_802 (hp : Nat.Prime 802) (hm : 802 % 3 = 2) (hx : ¬ (2*802+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 802 ∧ (k*802+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_803 (hp : Nat.Prime 803) (hm : 803 % 3 = 2) (hx : ¬ (2*803+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 803 ∧ (k*803+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_804 (hp : Nat.Prime 804) (hm : 804 % 3 = 2) (hx : ¬ (2*804+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 804 ∧ (k*804+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_805 (hp : Nat.Prime 805) (hm : 805 % 3 = 2) (hx : ¬ (2*805+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 805 ∧ (k*805+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_806 (hp : Nat.Prime 806) (hm : 806 % 3 = 2) (hx : ¬ (2*806+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 806 ∧ (k*806+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_807 (hp : Nat.Prime 807) (hm : 807 % 3 = 2) (hx : ¬ (2*807+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 807 ∧ (k*807+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_808 (hp : Nat.Prime 808) (hm : 808 % 3 = 2) (hx : ¬ (2*808+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 808 ∧ (k*808+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_809 (hp : Nat.Prime 809) (hm : 809 % 3 = 2) (hx : ¬ (2*809+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 809 ∧ (k*809+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_810 (hp : Nat.Prime 810) (hm : 810 % 3 = 2) (hx : ¬ (2*810+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 810 ∧ (k*810+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_811 (hp : Nat.Prime 811) (hm : 811 % 3 = 2) (hx : ¬ (2*811+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 811 ∧ (k*811+1).Prime :=
  absurd hm (by decide)
private theorem exists_812 (hp : Nat.Prime 812) (hm : 812 % 3 = 2) (hx : ¬ (2*812+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 812 ∧ (k*812+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_813 (hp : Nat.Prime 813) (hm : 813 % 3 = 2) (hx : ¬ (2*813+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 813 ∧ (k*813+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_814 (hp : Nat.Prime 814) (hm : 814 % 3 = 2) (hx : ¬ (2*814+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 814 ∧ (k*814+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_815 (hp : Nat.Prime 815) (hm : 815 % 3 = 2) (hx : ¬ (2*815+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 815 ∧ (k*815+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_816 (hp : Nat.Prime 816) (hm : 816 % 3 = 2) (hx : ¬ (2*816+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 816 ∧ (k*816+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_817 (hp : Nat.Prime 817) (hm : 817 % 3 = 2) (hx : ¬ (2*817+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 817 ∧ (k*817+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_818 (hp : Nat.Prime 818) (hm : 818 % 3 = 2) (hx : ¬ (2*818+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 818 ∧ (k*818+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_819 (hp : Nat.Prime 819) (hm : 819 % 3 = 2) (hx : ¬ (2*819+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 819 ∧ (k*819+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_820 (hp : Nat.Prime 820) (hm : 820 % 3 = 2) (hx : ¬ (2*820+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 820 ∧ (k*820+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_821 (hp : Nat.Prime 821) (hm : 821 % 3 = 2) (hx : ¬ (2*821+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 821 ∧ (k*821+1).Prime :=
  ⟨8, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_822 (hp : Nat.Prime 822) (hm : 822 % 3 = 2) (hx : ¬ (2*822+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 822 ∧ (k*822+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_823 (hp : Nat.Prime 823) (hm : 823 % 3 = 2) (hx : ¬ (2*823+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 823 ∧ (k*823+1).Prime :=
  absurd hm (by decide)
private theorem exists_824 (hp : Nat.Prime 824) (hm : 824 % 3 = 2) (hx : ¬ (2*824+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 824 ∧ (k*824+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_825 (hp : Nat.Prime 825) (hm : 825 % 3 = 2) (hx : ¬ (2*825+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 825 ∧ (k*825+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_826 (hp : Nat.Prime 826) (hm : 826 % 3 = 2) (hx : ¬ (2*826+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 826 ∧ (k*826+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_827 (hp : Nat.Prime 827) (hm : 827 % 3 = 2) (hx : ¬ (2*827+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 827 ∧ (k*827+1).Prime :=
  ⟨14, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_828 (hp : Nat.Prime 828) (hm : 828 % 3 = 2) (hx : ¬ (2*828+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 828 ∧ (k*828+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_829 (hp : Nat.Prime 829) (hm : 829 % 3 = 2) (hx : ¬ (2*829+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 829 ∧ (k*829+1).Prime :=
  absurd hm (by decide)
private theorem exists_830 (hp : Nat.Prime 830) (hm : 830 % 3 = 2) (hx : ¬ (2*830+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 830 ∧ (k*830+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_831 (hp : Nat.Prime 831) (hm : 831 % 3 = 2) (hx : ¬ (2*831+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 831 ∧ (k*831+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_832 (hp : Nat.Prime 832) (hm : 832 % 3 = 2) (hx : ¬ (2*832+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 832 ∧ (k*832+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_833 (hp : Nat.Prime 833) (hm : 833 % 3 = 2) (hx : ¬ (2*833+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 833 ∧ (k*833+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_834 (hp : Nat.Prime 834) (hm : 834 % 3 = 2) (hx : ¬ (2*834+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 834 ∧ (k*834+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_835 (hp : Nat.Prime 835) (hm : 835 % 3 = 2) (hx : ¬ (2*835+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 835 ∧ (k*835+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_836 (hp : Nat.Prime 836) (hm : 836 % 3 = 2) (hx : ¬ (2*836+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 836 ∧ (k*836+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_837 (hp : Nat.Prime 837) (hm : 837 % 3 = 2) (hx : ¬ (2*837+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 837 ∧ (k*837+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_838 (hp : Nat.Prime 838) (hm : 838 % 3 = 2) (hx : ¬ (2*838+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 838 ∧ (k*838+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_839 (hp : Nat.Prime 839) (hm : 839 % 3 = 2) (hx : ¬ (2*839+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 839 ∧ (k*839+1).Prime :=
  ⟨12, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_840 (hp : Nat.Prime 840) (hm : 840 % 3 = 2) (hx : ¬ (2*840+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 840 ∧ (k*840+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_841 (hp : Nat.Prime 841) (hm : 841 % 3 = 2) (hx : ¬ (2*841+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 841 ∧ (k*841+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_842 (hp : Nat.Prime 842) (hm : 842 % 3 = 2) (hx : ¬ (2*842+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 842 ∧ (k*842+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_843 (hp : Nat.Prime 843) (hm : 843 % 3 = 2) (hx : ¬ (2*843+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 843 ∧ (k*843+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_844 (hp : Nat.Prime 844) (hm : 844 % 3 = 2) (hx : ¬ (2*844+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 844 ∧ (k*844+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_845 (hp : Nat.Prime 845) (hm : 845 % 3 = 2) (hx : ¬ (2*845+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 845 ∧ (k*845+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_846 (hp : Nat.Prime 846) (hm : 846 % 3 = 2) (hx : ¬ (2*846+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 846 ∧ (k*846+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_847 (hp : Nat.Prime 847) (hm : 847 % 3 = 2) (hx : ¬ (2*847+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 847 ∧ (k*847+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_848 (hp : Nat.Prime 848) (hm : 848 % 3 = 2) (hx : ¬ (2*848+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 848 ∧ (k*848+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_849 (hp : Nat.Prime 849) (hm : 849 % 3 = 2) (hx : ¬ (2*849+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 849 ∧ (k*849+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_850 (hp : Nat.Prime 850) (hm : 850 % 3 = 2) (hx : ¬ (2*850+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 850 ∧ (k*850+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_851 (hp : Nat.Prime 851) (hm : 851 % 3 = 2) (hx : ¬ (2*851+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 851 ∧ (k*851+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_852 (hp : Nat.Prime 852) (hm : 852 % 3 = 2) (hx : ¬ (2*852+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 852 ∧ (k*852+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_853 (hp : Nat.Prime 853) (hm : 853 % 3 = 2) (hx : ¬ (2*853+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 853 ∧ (k*853+1).Prime :=
  absurd hm (by decide)
private theorem exists_854 (hp : Nat.Prime 854) (hm : 854 % 3 = 2) (hx : ¬ (2*854+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 854 ∧ (k*854+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_855 (hp : Nat.Prime 855) (hm : 855 % 3 = 2) (hx : ¬ (2*855+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 855 ∧ (k*855+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_856 (hp : Nat.Prime 856) (hm : 856 % 3 = 2) (hx : ¬ (2*856+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 856 ∧ (k*856+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_857 (hp : Nat.Prime 857) (hm : 857 % 3 = 2) (hx : ¬ (2*857+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 857 ∧ (k*857+1).Prime :=
  ⟨8, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_858 (hp : Nat.Prime 858) (hm : 858 % 3 = 2) (hx : ¬ (2*858+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 858 ∧ (k*858+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_859 (hp : Nat.Prime 859) (hm : 859 % 3 = 2) (hx : ¬ (2*859+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 859 ∧ (k*859+1).Prime :=
  absurd hm (by decide)
private theorem exists_860 (hp : Nat.Prime 860) (hm : 860 % 3 = 2) (hx : ¬ (2*860+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 860 ∧ (k*860+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_861 (hp : Nat.Prime 861) (hm : 861 % 3 = 2) (hx : ¬ (2*861+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 861 ∧ (k*861+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_862 (hp : Nat.Prime 862) (hm : 862 % 3 = 2) (hx : ¬ (2*862+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 862 ∧ (k*862+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_863 (hp : Nat.Prime 863) (hm : 863 % 3 = 2) (hx : ¬ (2*863+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 863 ∧ (k*863+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_864 (hp : Nat.Prime 864) (hm : 864 % 3 = 2) (hx : ¬ (2*864+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 864 ∧ (k*864+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_865 (hp : Nat.Prime 865) (hm : 865 % 3 = 2) (hx : ¬ (2*865+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 865 ∧ (k*865+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_866 (hp : Nat.Prime 866) (hm : 866 % 3 = 2) (hx : ¬ (2*866+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 866 ∧ (k*866+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_867 (hp : Nat.Prime 867) (hm : 867 % 3 = 2) (hx : ¬ (2*867+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 867 ∧ (k*867+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_868 (hp : Nat.Prime 868) (hm : 868 % 3 = 2) (hx : ¬ (2*868+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 868 ∧ (k*868+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_869 (hp : Nat.Prime 869) (hm : 869 % 3 = 2) (hx : ¬ (2*869+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 869 ∧ (k*869+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_870 (hp : Nat.Prime 870) (hm : 870 % 3 = 2) (hx : ¬ (2*870+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 870 ∧ (k*870+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_871 (hp : Nat.Prime 871) (hm : 871 % 3 = 2) (hx : ¬ (2*871+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 871 ∧ (k*871+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_872 (hp : Nat.Prime 872) (hm : 872 % 3 = 2) (hx : ¬ (2*872+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 872 ∧ (k*872+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_873 (hp : Nat.Prime 873) (hm : 873 % 3 = 2) (hx : ¬ (2*873+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 873 ∧ (k*873+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_874 (hp : Nat.Prime 874) (hm : 874 % 3 = 2) (hx : ¬ (2*874+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 874 ∧ (k*874+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_875 (hp : Nat.Prime 875) (hm : 875 % 3 = 2) (hx : ¬ (2*875+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 875 ∧ (k*875+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_876 (hp : Nat.Prime 876) (hm : 876 % 3 = 2) (hx : ¬ (2*876+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 876 ∧ (k*876+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_877 (hp : Nat.Prime 877) (hm : 877 % 3 = 2) (hx : ¬ (2*877+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 877 ∧ (k*877+1).Prime :=
  absurd hm (by decide)
private theorem exists_878 (hp : Nat.Prime 878) (hm : 878 % 3 = 2) (hx : ¬ (2*878+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 878 ∧ (k*878+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_879 (hp : Nat.Prime 879) (hm : 879 % 3 = 2) (hx : ¬ (2*879+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 879 ∧ (k*879+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_880 (hp : Nat.Prime 880) (hm : 880 % 3 = 2) (hx : ¬ (2*880+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 880 ∧ (k*880+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_881 (hp : Nat.Prime 881) (hm : 881 % 3 = 2) (hx : ¬ (2*881+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 881 ∧ (k*881+1).Prime :=
  ⟨18, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_882 (hp : Nat.Prime 882) (hm : 882 % 3 = 2) (hx : ¬ (2*882+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 882 ∧ (k*882+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_883 (hp : Nat.Prime 883) (hm : 883 % 3 = 2) (hx : ¬ (2*883+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 883 ∧ (k*883+1).Prime :=
  absurd hm (by decide)
private theorem exists_884 (hp : Nat.Prime 884) (hm : 884 % 3 = 2) (hx : ¬ (2*884+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 884 ∧ (k*884+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_885 (hp : Nat.Prime 885) (hm : 885 % 3 = 2) (hx : ¬ (2*885+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 885 ∧ (k*885+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_886 (hp : Nat.Prime 886) (hm : 886 % 3 = 2) (hx : ¬ (2*886+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 886 ∧ (k*886+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_887 (hp : Nat.Prime 887) (hm : 887 % 3 = 2) (hx : ¬ (2*887+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 887 ∧ (k*887+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_888 (hp : Nat.Prime 888) (hm : 888 % 3 = 2) (hx : ¬ (2*888+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 888 ∧ (k*888+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_889 (hp : Nat.Prime 889) (hm : 889 % 3 = 2) (hx : ¬ (2*889+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 889 ∧ (k*889+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_890 (hp : Nat.Prime 890) (hm : 890 % 3 = 2) (hx : ¬ (2*890+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 890 ∧ (k*890+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_891 (hp : Nat.Prime 891) (hm : 891 % 3 = 2) (hx : ¬ (2*891+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 891 ∧ (k*891+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_892 (hp : Nat.Prime 892) (hm : 892 % 3 = 2) (hx : ¬ (2*892+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 892 ∧ (k*892+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_893 (hp : Nat.Prime 893) (hm : 893 % 3 = 2) (hx : ¬ (2*893+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 893 ∧ (k*893+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_894 (hp : Nat.Prime 894) (hm : 894 % 3 = 2) (hx : ¬ (2*894+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 894 ∧ (k*894+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_895 (hp : Nat.Prime 895) (hm : 895 % 3 = 2) (hx : ¬ (2*895+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 895 ∧ (k*895+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_896 (hp : Nat.Prime 896) (hm : 896 % 3 = 2) (hx : ¬ (2*896+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 896 ∧ (k*896+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_897 (hp : Nat.Prime 897) (hm : 897 % 3 = 2) (hx : ¬ (2*897+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 897 ∧ (k*897+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_898 (hp : Nat.Prime 898) (hm : 898 % 3 = 2) (hx : ¬ (2*898+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 898 ∧ (k*898+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_899 (hp : Nat.Prime 899) (hm : 899 % 3 = 2) (hx : ¬ (2*899+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 899 ∧ (k*899+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_900 (hp : Nat.Prime 900) (hm : 900 % 3 = 2) (hx : ¬ (2*900+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 900 ∧ (k*900+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_901 (hp : Nat.Prime 901) (hm : 901 % 3 = 2) (hx : ¬ (2*901+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 901 ∧ (k*901+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_902 (hp : Nat.Prime 902) (hm : 902 % 3 = 2) (hx : ¬ (2*902+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 902 ∧ (k*902+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_903 (hp : Nat.Prime 903) (hm : 903 % 3 = 2) (hx : ¬ (2*903+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 903 ∧ (k*903+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_904 (hp : Nat.Prime 904) (hm : 904 % 3 = 2) (hx : ¬ (2*904+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 904 ∧ (k*904+1).Prime :=
  absurd hp (by norm_num)

private theorem block_755_779 (q : ℕ) (hlo : 755 ≤ q) (hhi : q ≤ 779) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_755 h0 h1 h2
  · exact exists_756 h0 h1 h2
  · exact exists_757 h0 h1 h2
  · exact exists_758 h0 h1 h2
  · exact exists_759 h0 h1 h2
  · exact exists_760 h0 h1 h2
  · exact exists_761 h0 h1 h2
  · exact exists_762 h0 h1 h2
  · exact exists_763 h0 h1 h2
  · exact exists_764 h0 h1 h2
  · exact exists_765 h0 h1 h2
  · exact exists_766 h0 h1 h2
  · exact exists_767 h0 h1 h2
  · exact exists_768 h0 h1 h2
  · exact exists_769 h0 h1 h2
  · exact exists_770 h0 h1 h2
  · exact exists_771 h0 h1 h2
  · exact exists_772 h0 h1 h2
  · exact exists_773 h0 h1 h2
  · exact exists_774 h0 h1 h2
  · exact exists_775 h0 h1 h2
  · exact exists_776 h0 h1 h2
  · exact exists_777 h0 h1 h2
  · exact exists_778 h0 h1 h2
  · exact exists_779 h0 h1 h2
private theorem block_780_804 (q : ℕ) (hlo : 780 ≤ q) (hhi : q ≤ 804) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_780 h0 h1 h2
  · exact exists_781 h0 h1 h2
  · exact exists_782 h0 h1 h2
  · exact exists_783 h0 h1 h2
  · exact exists_784 h0 h1 h2
  · exact exists_785 h0 h1 h2
  · exact exists_786 h0 h1 h2
  · exact exists_787 h0 h1 h2
  · exact exists_788 h0 h1 h2
  · exact exists_789 h0 h1 h2
  · exact exists_790 h0 h1 h2
  · exact exists_791 h0 h1 h2
  · exact exists_792 h0 h1 h2
  · exact exists_793 h0 h1 h2
  · exact exists_794 h0 h1 h2
  · exact exists_795 h0 h1 h2
  · exact exists_796 h0 h1 h2
  · exact exists_797 h0 h1 h2
  · exact exists_798 h0 h1 h2
  · exact exists_799 h0 h1 h2
  · exact exists_800 h0 h1 h2
  · exact exists_801 h0 h1 h2
  · exact exists_802 h0 h1 h2
  · exact exists_803 h0 h1 h2
  · exact exists_804 h0 h1 h2
private theorem block_805_829 (q : ℕ) (hlo : 805 ≤ q) (hhi : q ≤ 829) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_805 h0 h1 h2
  · exact exists_806 h0 h1 h2
  · exact exists_807 h0 h1 h2
  · exact exists_808 h0 h1 h2
  · exact exists_809 h0 h1 h2
  · exact exists_810 h0 h1 h2
  · exact exists_811 h0 h1 h2
  · exact exists_812 h0 h1 h2
  · exact exists_813 h0 h1 h2
  · exact exists_814 h0 h1 h2
  · exact exists_815 h0 h1 h2
  · exact exists_816 h0 h1 h2
  · exact exists_817 h0 h1 h2
  · exact exists_818 h0 h1 h2
  · exact exists_819 h0 h1 h2
  · exact exists_820 h0 h1 h2
  · exact exists_821 h0 h1 h2
  · exact exists_822 h0 h1 h2
  · exact exists_823 h0 h1 h2
  · exact exists_824 h0 h1 h2
  · exact exists_825 h0 h1 h2
  · exact exists_826 h0 h1 h2
  · exact exists_827 h0 h1 h2
  · exact exists_828 h0 h1 h2
  · exact exists_829 h0 h1 h2
private theorem block_830_854 (q : ℕ) (hlo : 830 ≤ q) (hhi : q ≤ 854) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_830 h0 h1 h2
  · exact exists_831 h0 h1 h2
  · exact exists_832 h0 h1 h2
  · exact exists_833 h0 h1 h2
  · exact exists_834 h0 h1 h2
  · exact exists_835 h0 h1 h2
  · exact exists_836 h0 h1 h2
  · exact exists_837 h0 h1 h2
  · exact exists_838 h0 h1 h2
  · exact exists_839 h0 h1 h2
  · exact exists_840 h0 h1 h2
  · exact exists_841 h0 h1 h2
  · exact exists_842 h0 h1 h2
  · exact exists_843 h0 h1 h2
  · exact exists_844 h0 h1 h2
  · exact exists_845 h0 h1 h2
  · exact exists_846 h0 h1 h2
  · exact exists_847 h0 h1 h2
  · exact exists_848 h0 h1 h2
  · exact exists_849 h0 h1 h2
  · exact exists_850 h0 h1 h2
  · exact exists_851 h0 h1 h2
  · exact exists_852 h0 h1 h2
  · exact exists_853 h0 h1 h2
  · exact exists_854 h0 h1 h2
private theorem block_855_879 (q : ℕ) (hlo : 855 ≤ q) (hhi : q ≤ 879) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_855 h0 h1 h2
  · exact exists_856 h0 h1 h2
  · exact exists_857 h0 h1 h2
  · exact exists_858 h0 h1 h2
  · exact exists_859 h0 h1 h2
  · exact exists_860 h0 h1 h2
  · exact exists_861 h0 h1 h2
  · exact exists_862 h0 h1 h2
  · exact exists_863 h0 h1 h2
  · exact exists_864 h0 h1 h2
  · exact exists_865 h0 h1 h2
  · exact exists_866 h0 h1 h2
  · exact exists_867 h0 h1 h2
  · exact exists_868 h0 h1 h2
  · exact exists_869 h0 h1 h2
  · exact exists_870 h0 h1 h2
  · exact exists_871 h0 h1 h2
  · exact exists_872 h0 h1 h2
  · exact exists_873 h0 h1 h2
  · exact exists_874 h0 h1 h2
  · exact exists_875 h0 h1 h2
  · exact exists_876 h0 h1 h2
  · exact exists_877 h0 h1 h2
  · exact exists_878 h0 h1 h2
  · exact exists_879 h0 h1 h2
private theorem block_880_904 (q : ℕ) (hlo : 880 ≤ q) (hhi : q ≤ 904) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_880 h0 h1 h2
  · exact exists_881 h0 h1 h2
  · exact exists_882 h0 h1 h2
  · exact exists_883 h0 h1 h2
  · exact exists_884 h0 h1 h2
  · exact exists_885 h0 h1 h2
  · exact exists_886 h0 h1 h2
  · exact exists_887 h0 h1 h2
  · exact exists_888 h0 h1 h2
  · exact exists_889 h0 h1 h2
  · exact exists_890 h0 h1 h2
  · exact exists_891 h0 h1 h2
  · exact exists_892 h0 h1 h2
  · exact exists_893 h0 h1 h2
  · exact exists_894 h0 h1 h2
  · exact exists_895 h0 h1 h2
  · exact exists_896 h0 h1 h2
  · exact exists_897 h0 h1 h2
  · exact exists_898 h0 h1 h2
  · exact exists_899 h0 h1 h2
  · exact exists_900 h0 h1 h2
  · exact exists_901 h0 h1 h2
  · exact exists_902 h0 h1 h2
  · exact exists_903 h0 h1 h2
  · exact exists_904 h0 h1 h2

private theorem of_range (q : ℕ) (hlo : 755 ≤ q) (hN : q ≤ 904) (h0 : q.Prime) (h1 : q % 3 = 2) (h2 : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  rcases Nat.lt_or_ge q 780 with h780 | h780
  · exact block_755_779 q hlo (Nat.lt_succ_iff.mp h780) h0 h1 h2
  rcases Nat.lt_or_ge q 805 with h805 | h805
  · exact block_780_804 q h780 (Nat.lt_succ_iff.mp h805) h0 h1 h2
  rcases Nat.lt_or_ge q 830 with h830 | h830
  · exact block_805_829 q h805 (Nat.lt_succ_iff.mp h830) h0 h1 h2
  rcases Nat.lt_or_ge q 855 with h855 | h855
  · exact block_830_854 q h830 (Nat.lt_succ_iff.mp h855) h0 h1 h2
  rcases Nat.lt_or_ge q 880 with h880 | h880
  · exact block_855_879 q h855 (Nat.lt_succ_iff.mp h880) h0 h1 h2
  exact block_880_904 q h880 hN h0 h1 h2

def H1 : Prop := ∀ q : ℕ, 754 < q → q ≤ 904 → q.Prime → q % 3 = 2 → ¬ (2*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

def H2 : Prop := ∀ q : ℕ, 904 < q → q.Prime → q % 3 = 2 → ¬ (2*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

theorem H1_holds : H1 := by
  intro q hlo hhi h0 h1 h2
  have hl : 755 ≤ q := by omega
  exact of_range q hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q hlo a0 a1 a2
  by_cases hle : q ≤ 904
  · exact h1 q hlo hle a0 a1 a2
  · exact h2 q (by omega) a0 a1 a2

end OMA.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
