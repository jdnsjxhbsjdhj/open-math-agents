import OMAReductions.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083339.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1 at k = 902 (cases in [753, 902]). -/

namespace OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_753 (hm : 753 % 6 = 5) (hk : ¬ Nat.Prime 753) (hk2 : ¬ (2 * 753 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 753 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_754 (hm : 754 % 6 = 5) (hk : ¬ Nat.Prime 754) (hk2 : ¬ (2 * 754 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 754 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_755 (hm : 755 % 6 = 5) (hk : ¬ Nat.Prime 755) (hk2 : ¬ (2 * 755 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 755 :=
  ⟨11, 1499, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (hm : 756 % 6 = 5) (hk : ¬ Nat.Prime 756) (hk2 : ¬ (2 * 756 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 756 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_757 (hm : 757 % 6 = 5) (hk : ¬ Nat.Prime 757) (hk2 : ¬ (2 * 757 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 757 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_758 (hm : 758 % 6 = 5) (hk : ¬ Nat.Prime 758) (hk2 : ¬ (2 * 758 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 758 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_759 (hm : 759 % 6 = 5) (hk : ¬ Nat.Prime 759) (hk2 : ¬ (2 * 759 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 759 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_760 (hm : 760 % 6 = 5) (hk : ¬ Nat.Prime 760) (hk2 : ¬ (2 * 760 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 760 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_761 (hm : 761 % 6 = 5) (hk : ¬ Nat.Prime 761) (hk2 : ¬ (2 * 761 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 761 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_762 (hm : 762 % 6 = 5) (hk : ¬ Nat.Prime 762) (hk2 : ¬ (2 * 762 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 762 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_763 (hm : 763 % 6 = 5) (hk : ¬ Nat.Prime 763) (hk2 : ¬ (2 * 763 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 763 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_764 (hm : 764 % 6 = 5) (hk : ¬ Nat.Prime 764) (hk2 : ¬ (2 * 764 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 764 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_765 (hm : 765 % 6 = 5) (hk : ¬ Nat.Prime 765) (hk2 : ¬ (2 * 765 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 765 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_766 (hm : 766 % 6 = 5) (hk : ¬ Nat.Prime 766) (hk2 : ¬ (2 * 766 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 766 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_767 (hm : 767 % 6 = 5) (hk : ¬ Nat.Prime 767) (hk2 : ¬ (2 * 767 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 767 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_768 (hm : 768 % 6 = 5) (hk : ¬ Nat.Prime 768) (hk2 : ¬ (2 * 768 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 768 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_769 (hm : 769 % 6 = 5) (hk : ¬ Nat.Prime 769) (hk2 : ¬ (2 * 769 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 769 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_770 (hm : 770 % 6 = 5) (hk : ¬ Nat.Prime 770) (hk2 : ¬ (2 * 770 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 770 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_771 (hm : 771 % 6 = 5) (hk : ¬ Nat.Prime 771) (hk2 : ¬ (2 * 771 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 771 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_772 (hm : 772 % 6 = 5) (hk : ¬ Nat.Prime 772) (hk2 : ¬ (2 * 772 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 772 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_773 (hm : 773 % 6 = 5) (hk : ¬ Nat.Prime 773) (hk2 : ¬ (2 * 773 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 773 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_774 (hm : 774 % 6 = 5) (hk : ¬ Nat.Prime 774) (hk2 : ¬ (2 * 774 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 774 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_775 (hm : 775 % 6 = 5) (hk : ¬ Nat.Prime 775) (hk2 : ¬ (2 * 775 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 775 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_776 (hm : 776 % 6 = 5) (hk : ¬ Nat.Prime 776) (hk2 : ¬ (2 * 776 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 776 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_777 (hm : 777 % 6 = 5) (hk : ¬ Nat.Prime 777) (hk2 : ¬ (2 * 777 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 777 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_778 (hm : 778 % 6 = 5) (hk : ¬ Nat.Prime 778) (hk2 : ¬ (2 * 778 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 778 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_779 (hm : 779 % 6 = 5) (hk : ¬ Nat.Prime 779) (hk2 : ¬ (2 * 779 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 779 :=
  ⟨5, 1553, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (hm : 780 % 6 = 5) (hk : ¬ Nat.Prime 780) (hk2 : ¬ (2 * 780 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 780 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_781 (hm : 781 % 6 = 5) (hk : ¬ Nat.Prime 781) (hk2 : ¬ (2 * 781 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 781 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_782 (hm : 782 % 6 = 5) (hk : ¬ Nat.Prime 782) (hk2 : ¬ (2 * 782 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 782 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_783 (hm : 783 % 6 = 5) (hk : ¬ Nat.Prime 783) (hk2 : ¬ (2 * 783 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 783 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_784 (hm : 784 % 6 = 5) (hk : ¬ Nat.Prime 784) (hk2 : ¬ (2 * 784 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 784 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_785 (hm : 785 % 6 = 5) (hk : ¬ Nat.Prime 785) (hk2 : ¬ (2 * 785 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 785 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_786 (hm : 786 % 6 = 5) (hk : ¬ Nat.Prime 786) (hk2 : ¬ (2 * 786 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 786 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_787 (hm : 787 % 6 = 5) (hk : ¬ Nat.Prime 787) (hk2 : ¬ (2 * 787 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 787 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_788 (hm : 788 % 6 = 5) (hk : ¬ Nat.Prime 788) (hk2 : ¬ (2 * 788 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 788 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_789 (hm : 789 % 6 = 5) (hk : ¬ Nat.Prime 789) (hk2 : ¬ (2 * 789 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 789 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_790 (hm : 790 % 6 = 5) (hk : ¬ Nat.Prime 790) (hk2 : ¬ (2 * 790 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 790 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_791 (hm : 791 % 6 = 5) (hk : ¬ Nat.Prime 791) (hk2 : ¬ (2 * 791 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 791 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_792 (hm : 792 % 6 = 5) (hk : ¬ Nat.Prime 792) (hk2 : ¬ (2 * 792 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 792 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_793 (hm : 793 % 6 = 5) (hk : ¬ Nat.Prime 793) (hk2 : ¬ (2 * 793 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 793 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_794 (hm : 794 % 6 = 5) (hk : ¬ Nat.Prime 794) (hk2 : ¬ (2 * 794 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 794 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_795 (hm : 795 % 6 = 5) (hk : ¬ Nat.Prime 795) (hk2 : ¬ (2 * 795 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 795 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_796 (hm : 796 % 6 = 5) (hk : ¬ Nat.Prime 796) (hk2 : ¬ (2 * 796 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 796 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_797 (hm : 797 % 6 = 5) (hk : ¬ Nat.Prime 797) (hk2 : ¬ (2 * 797 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 797 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_798 (hm : 798 % 6 = 5) (hk : ¬ Nat.Prime 798) (hk2 : ¬ (2 * 798 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 798 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_799 (hm : 799 % 6 = 5) (hk : ¬ Nat.Prime 799) (hk2 : ¬ (2 * 799 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 799 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_800 (hm : 800 % 6 = 5) (hk : ¬ Nat.Prime 800) (hk2 : ¬ (2 * 800 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 800 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_801 (hm : 801 % 6 = 5) (hk : ¬ Nat.Prime 801) (hk2 : ¬ (2 * 801 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 801 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_802 (hm : 802 % 6 = 5) (hk : ¬ Nat.Prime 802) (hk2 : ¬ (2 * 802 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 802 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_803 (hm : 803 % 6 = 5) (hk : ¬ Nat.Prime 803) (hk2 : ¬ (2 * 803 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 803 :=
  ⟨5, 1601, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 (hm : 804 % 6 = 5) (hk : ¬ Nat.Prime 804) (hk2 : ¬ (2 * 804 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 804 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_805 (hm : 805 % 6 = 5) (hk : ¬ Nat.Prime 805) (hk2 : ¬ (2 * 805 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 805 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_806 (hm : 806 % 6 = 5) (hk : ¬ Nat.Prime 806) (hk2 : ¬ (2 * 806 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 806 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_807 (hm : 807 % 6 = 5) (hk : ¬ Nat.Prime 807) (hk2 : ¬ (2 * 807 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 807 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_808 (hm : 808 % 6 = 5) (hk : ¬ Nat.Prime 808) (hk2 : ¬ (2 * 808 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 808 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_809 (hm : 809 % 6 = 5) (hk : ¬ Nat.Prime 809) (hk2 : ¬ (2 * 809 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 809 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_810 (hm : 810 % 6 = 5) (hk : ¬ Nat.Prime 810) (hk2 : ¬ (2 * 810 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 810 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_811 (hm : 811 % 6 = 5) (hk : ¬ Nat.Prime 811) (hk2 : ¬ (2 * 811 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 811 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_812 (hm : 812 % 6 = 5) (hk : ¬ Nat.Prime 812) (hk2 : ¬ (2 * 812 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 812 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_813 (hm : 813 % 6 = 5) (hk : ¬ Nat.Prime 813) (hk2 : ¬ (2 * 813 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 813 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_814 (hm : 814 % 6 = 5) (hk : ¬ Nat.Prime 814) (hk2 : ¬ (2 * 814 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 814 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_815 (hm : 815 % 6 = 5) (hk : ¬ Nat.Prime 815) (hk2 : ¬ (2 * 815 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 815 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_816 (hm : 816 % 6 = 5) (hk : ¬ Nat.Prime 816) (hk2 : ¬ (2 * 816 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 816 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_817 (hm : 817 % 6 = 5) (hk : ¬ Nat.Prime 817) (hk2 : ¬ (2 * 817 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 817 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_818 (hm : 818 % 6 = 5) (hk : ¬ Nat.Prime 818) (hk2 : ¬ (2 * 818 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 818 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_819 (hm : 819 % 6 = 5) (hk : ¬ Nat.Prime 819) (hk2 : ¬ (2 * 819 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 819 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_820 (hm : 820 % 6 = 5) (hk : ¬ Nat.Prime 820) (hk2 : ¬ (2 * 820 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 820 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_821 (hm : 821 % 6 = 5) (hk : ¬ Nat.Prime 821) (hk2 : ¬ (2 * 821 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 821 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_822 (hm : 822 % 6 = 5) (hk : ¬ Nat.Prime 822) (hk2 : ¬ (2 * 822 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 822 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_823 (hm : 823 % 6 = 5) (hk : ¬ Nat.Prime 823) (hk2 : ¬ (2 * 823 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 823 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_824 (hm : 824 % 6 = 5) (hk : ¬ Nat.Prime 824) (hk2 : ¬ (2 * 824 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 824 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_825 (hm : 825 % 6 = 5) (hk : ¬ Nat.Prime 825) (hk2 : ¬ (2 * 825 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 825 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_826 (hm : 826 % 6 = 5) (hk : ¬ Nat.Prime 826) (hk2 : ¬ (2 * 826 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 826 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_827 (hm : 827 % 6 = 5) (hk : ¬ Nat.Prime 827) (hk2 : ¬ (2 * 827 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 827 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_828 (hm : 828 % 6 = 5) (hk : ¬ Nat.Prime 828) (hk2 : ¬ (2 * 828 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 828 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_829 (hm : 829 % 6 = 5) (hk : ¬ Nat.Prime 829) (hk2 : ¬ (2 * 829 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 829 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_830 (hm : 830 % 6 = 5) (hk : ¬ Nat.Prime 830) (hk2 : ¬ (2 * 830 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 830 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_831 (hm : 831 % 6 = 5) (hk : ¬ Nat.Prime 831) (hk2 : ¬ (2 * 831 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 831 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_832 (hm : 832 % 6 = 5) (hk : ¬ Nat.Prime 832) (hk2 : ¬ (2 * 832 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 832 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_833 (hm : 833 % 6 = 5) (hk : ¬ Nat.Prime 833) (hk2 : ¬ (2 * 833 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 833 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_834 (hm : 834 % 6 = 5) (hk : ¬ Nat.Prime 834) (hk2 : ¬ (2 * 834 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 834 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_835 (hm : 835 % 6 = 5) (hk : ¬ Nat.Prime 835) (hk2 : ¬ (2 * 835 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 835 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_836 (hm : 836 % 6 = 5) (hk : ¬ Nat.Prime 836) (hk2 : ¬ (2 * 836 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 836 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_837 (hm : 837 % 6 = 5) (hk : ¬ Nat.Prime 837) (hk2 : ¬ (2 * 837 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 837 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_838 (hm : 838 % 6 = 5) (hk : ¬ Nat.Prime 838) (hk2 : ¬ (2 * 838 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 838 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_839 (hm : 839 % 6 = 5) (hk : ¬ Nat.Prime 839) (hk2 : ¬ (2 * 839 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 839 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_840 (hm : 840 % 6 = 5) (hk : ¬ Nat.Prime 840) (hk2 : ¬ (2 * 840 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 840 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_841 (hm : 841 % 6 = 5) (hk : ¬ Nat.Prime 841) (hk2 : ¬ (2 * 841 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 841 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_842 (hm : 842 % 6 = 5) (hk : ¬ Nat.Prime 842) (hk2 : ¬ (2 * 842 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 842 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_843 (hm : 843 % 6 = 5) (hk : ¬ Nat.Prime 843) (hk2 : ¬ (2 * 843 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 843 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_844 (hm : 844 % 6 = 5) (hk : ¬ Nat.Prime 844) (hk2 : ¬ (2 * 844 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 844 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_845 (hm : 845 % 6 = 5) (hk : ¬ Nat.Prime 845) (hk2 : ¬ (2 * 845 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 845 :=
  ⟨23, 1667, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (hm : 846 % 6 = 5) (hk : ¬ Nat.Prime 846) (hk2 : ¬ (2 * 846 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 846 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_847 (hm : 847 % 6 = 5) (hk : ¬ Nat.Prime 847) (hk2 : ¬ (2 * 847 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 847 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_848 (hm : 848 % 6 = 5) (hk : ¬ Nat.Prime 848) (hk2 : ¬ (2 * 848 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 848 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_849 (hm : 849 % 6 = 5) (hk : ¬ Nat.Prime 849) (hk2 : ¬ (2 * 849 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 849 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_850 (hm : 850 % 6 = 5) (hk : ¬ Nat.Prime 850) (hk2 : ¬ (2 * 850 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 850 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_851 (hm : 851 % 6 = 5) (hk : ¬ Nat.Prime 851) (hk2 : ¬ (2 * 851 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 851 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_852 (hm : 852 % 6 = 5) (hk : ¬ Nat.Prime 852) (hk2 : ¬ (2 * 852 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 852 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_853 (hm : 853 % 6 = 5) (hk : ¬ Nat.Prime 853) (hk2 : ¬ (2 * 853 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 853 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_854 (hm : 854 % 6 = 5) (hk : ¬ Nat.Prime 854) (hk2 : ¬ (2 * 854 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 854 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_855 (hm : 855 % 6 = 5) (hk : ¬ Nat.Prime 855) (hk2 : ¬ (2 * 855 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 855 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_856 (hm : 856 % 6 = 5) (hk : ¬ Nat.Prime 856) (hk2 : ¬ (2 * 856 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 856 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_857 (hm : 857 % 6 = 5) (hk : ¬ Nat.Prime 857) (hk2 : ¬ (2 * 857 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 857 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_858 (hm : 858 % 6 = 5) (hk : ¬ Nat.Prime 858) (hk2 : ¬ (2 * 858 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 858 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_859 (hm : 859 % 6 = 5) (hk : ¬ Nat.Prime 859) (hk2 : ¬ (2 * 859 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 859 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_860 (hm : 860 % 6 = 5) (hk : ¬ Nat.Prime 860) (hk2 : ¬ (2 * 860 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 860 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_861 (hm : 861 % 6 = 5) (hk : ¬ Nat.Prime 861) (hk2 : ¬ (2 * 861 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 861 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_862 (hm : 862 % 6 = 5) (hk : ¬ Nat.Prime 862) (hk2 : ¬ (2 * 862 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 862 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_863 (hm : 863 % 6 = 5) (hk : ¬ Nat.Prime 863) (hk2 : ¬ (2 * 863 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 863 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_864 (hm : 864 % 6 = 5) (hk : ¬ Nat.Prime 864) (hk2 : ¬ (2 * 864 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 864 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_865 (hm : 865 % 6 = 5) (hk : ¬ Nat.Prime 865) (hk2 : ¬ (2 * 865 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 865 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_866 (hm : 866 % 6 = 5) (hk : ¬ Nat.Prime 866) (hk2 : ¬ (2 * 866 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 866 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_867 (hm : 867 % 6 = 5) (hk : ¬ Nat.Prime 867) (hk2 : ¬ (2 * 867 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 867 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_868 (hm : 868 % 6 = 5) (hk : ¬ Nat.Prime 868) (hk2 : ¬ (2 * 868 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 868 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_869 (hm : 869 % 6 = 5) (hk : ¬ Nat.Prime 869) (hk2 : ¬ (2 * 869 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 869 :=
  ⟨5, 1733, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (hm : 870 % 6 = 5) (hk : ¬ Nat.Prime 870) (hk2 : ¬ (2 * 870 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 870 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_871 (hm : 871 % 6 = 5) (hk : ¬ Nat.Prime 871) (hk2 : ¬ (2 * 871 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 871 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_872 (hm : 872 % 6 = 5) (hk : ¬ Nat.Prime 872) (hk2 : ¬ (2 * 872 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 872 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_873 (hm : 873 % 6 = 5) (hk : ¬ Nat.Prime 873) (hk2 : ¬ (2 * 873 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 873 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_874 (hm : 874 % 6 = 5) (hk : ¬ Nat.Prime 874) (hk2 : ¬ (2 * 874 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 874 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_875 (hm : 875 % 6 = 5) (hk : ¬ Nat.Prime 875) (hk2 : ¬ (2 * 875 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 875 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_876 (hm : 876 % 6 = 5) (hk : ¬ Nat.Prime 876) (hk2 : ¬ (2 * 876 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 876 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_877 (hm : 877 % 6 = 5) (hk : ¬ Nat.Prime 877) (hk2 : ¬ (2 * 877 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 877 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_878 (hm : 878 % 6 = 5) (hk : ¬ Nat.Prime 878) (hk2 : ¬ (2 * 878 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 878 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_879 (hm : 879 % 6 = 5) (hk : ¬ Nat.Prime 879) (hk2 : ¬ (2 * 879 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 879 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_880 (hm : 880 % 6 = 5) (hk : ¬ Nat.Prime 880) (hk2 : ¬ (2 * 880 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 880 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_881 (hm : 881 % 6 = 5) (hk : ¬ Nat.Prime 881) (hk2 : ¬ (2 * 881 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 881 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_882 (hm : 882 % 6 = 5) (hk : ¬ Nat.Prime 882) (hk2 : ¬ (2 * 882 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 882 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_883 (hm : 883 % 6 = 5) (hk : ¬ Nat.Prime 883) (hk2 : ¬ (2 * 883 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 883 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_884 (hm : 884 % 6 = 5) (hk : ¬ Nat.Prime 884) (hk2 : ¬ (2 * 884 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 884 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_885 (hm : 885 % 6 = 5) (hk : ¬ Nat.Prime 885) (hk2 : ¬ (2 * 885 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 885 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_886 (hm : 886 % 6 = 5) (hk : ¬ Nat.Prime 886) (hk2 : ¬ (2 * 886 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 886 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_887 (hm : 887 % 6 = 5) (hk : ¬ Nat.Prime 887) (hk2 : ¬ (2 * 887 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 887 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_888 (hm : 888 % 6 = 5) (hk : ¬ Nat.Prime 888) (hk2 : ¬ (2 * 888 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 888 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_889 (hm : 889 % 6 = 5) (hk : ¬ Nat.Prime 889) (hk2 : ¬ (2 * 889 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 889 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_890 (hm : 890 % 6 = 5) (hk : ¬ Nat.Prime 890) (hk2 : ¬ (2 * 890 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 890 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_891 (hm : 891 % 6 = 5) (hk : ¬ Nat.Prime 891) (hk2 : ¬ (2 * 891 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 891 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_892 (hm : 892 % 6 = 5) (hk : ¬ Nat.Prime 892) (hk2 : ¬ (2 * 892 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 892 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_893 (hm : 893 % 6 = 5) (hk : ¬ Nat.Prime 893) (hk2 : ¬ (2 * 893 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 893 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_894 (hm : 894 % 6 = 5) (hk : ¬ Nat.Prime 894) (hk2 : ¬ (2 * 894 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 894 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_895 (hm : 895 % 6 = 5) (hk : ¬ Nat.Prime 895) (hk2 : ¬ (2 * 895 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 895 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_896 (hm : 896 % 6 = 5) (hk : ¬ Nat.Prime 896) (hk2 : ¬ (2 * 896 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 896 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_897 (hm : 897 % 6 = 5) (hk : ¬ Nat.Prime 897) (hk2 : ¬ (2 * 897 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 897 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_898 (hm : 898 % 6 = 5) (hk : ¬ Nat.Prime 898) (hk2 : ¬ (2 * 898 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 898 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_899 (hm : 899 % 6 = 5) (hk : ¬ Nat.Prime 899) (hk2 : ¬ (2 * 899 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 899 :=
  ⟨11, 1787, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 (hm : 900 % 6 = 5) (hk : ¬ Nat.Prime 900) (hk2 : ¬ (2 * 900 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 900 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_901 (hm : 901 % 6 = 5) (hk : ¬ Nat.Prime 901) (hk2 : ¬ (2 * 901 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 901 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_902 (hm : 902 % 6 = 5) (hk : ¬ Nat.Prime 902) (hk2 : ¬ (2 * 902 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 902 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)

private theorem block_753_777 (k : ℕ) (hlo : 753 ≤ k) (hhi : k ≤ 777) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_753 h0 h1 h2
  · exact exists_754 h0 h1 h2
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
private theorem block_778_802 (k : ℕ) (hlo : 778 ≤ k) (hhi : k ≤ 802) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_778 h0 h1 h2
  · exact exists_779 h0 h1 h2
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
private theorem block_803_827 (k : ℕ) (hlo : 803 ≤ k) (hhi : k ≤ 827) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_803 h0 h1 h2
  · exact exists_804 h0 h1 h2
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
private theorem block_828_852 (k : ℕ) (hlo : 828 ≤ k) (hhi : k ≤ 852) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_828 h0 h1 h2
  · exact exists_829 h0 h1 h2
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
private theorem block_853_877 (k : ℕ) (hlo : 853 ≤ k) (hhi : k ≤ 877) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_853 h0 h1 h2
  · exact exists_854 h0 h1 h2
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
private theorem block_878_902 (k : ℕ) (hlo : 878 ≤ k) (hhi : k ≤ 902) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_878 h0 h1 h2
  · exact exists_879 h0 h1 h2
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

private theorem of_range (k : ℕ) (hlo : 753 ≤ k) (hN : k ≤ 902) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  rcases Nat.lt_or_ge k 778 with h778 | h778
  · exact block_753_777 k hlo (Nat.lt_succ_iff.mp h778) h0 h1 h2
  rcases Nat.lt_or_ge k 803 with h803 | h803
  · exact block_778_802 k h778 (Nat.lt_succ_iff.mp h803) h0 h1 h2
  rcases Nat.lt_or_ge k 828 with h828 | h828
  · exact block_803_827 k h803 (Nat.lt_succ_iff.mp h828) h0 h1 h2
  rcases Nat.lt_or_ge k 853 with h853 | h853
  · exact block_828_852 k h828 (Nat.lt_succ_iff.mp h853) h0 h1 h2
  rcases Nat.lt_or_ge k 878 with h878 | h878
  · exact block_853_877 k h853 (Nat.lt_succ_iff.mp h878) h0 h1 h2
  exact block_878_902 k h878 hN h0 h1 h2

def H1 : Prop := ∀ k : ℕ, 752 < k → k ≤ 902 → k % 6 = 5 → ¬ Nat.Prime k → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k

def H2 : Prop := ∀ k : ℕ, 902 < k → k % 6 = 5 → ¬ Nat.Prime k → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1 h2
  have hl : 753 ≤ k := by omega
  exact of_range k hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1 a2
  by_cases hle : k ≤ 902
  · exact h1 k hlo hle a0 a1 a2
  · exact h2 k (by omega) a0 a1 a2

end OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
