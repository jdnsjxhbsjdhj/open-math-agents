import OMAReductions.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a330775.R2.H2.R1.H2.R1.H2.R1.H2.R1 at p = 5900 (cases in [5751, 5900]). -/

namespace OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_5751 (hp : Nat.Prime 5751) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5751 ∧ Nat.Prime (m * 5751 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5752 (hp : Nat.Prime 5752) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5752 ∧ Nat.Prime (m * 5752 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5753 (hp : Nat.Prime 5753) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5753 ∧ Nat.Prime (m * 5753 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5754 (hp : Nat.Prime 5754) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5754 ∧ Nat.Prime (m * 5754 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5755 (hp : Nat.Prime 5755) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5755 ∧ Nat.Prime (m * 5755 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5756 (hp : Nat.Prime 5756) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5756 ∧ Nat.Prime (m * 5756 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5757 (hp : Nat.Prime 5757) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5757 ∧ Nat.Prime (m * 5757 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5758 (hp : Nat.Prime 5758) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5758 ∧ Nat.Prime (m * 5758 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5759 (hp : Nat.Prime 5759) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5759 ∧ Nat.Prime (m * 5759 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5760 (hp : Nat.Prime 5760) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5760 ∧ Nat.Prime (m * 5760 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5761 (hp : Nat.Prime 5761) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5761 ∧ Nat.Prime (m * 5761 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5762 (hp : Nat.Prime 5762) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5762 ∧ Nat.Prime (m * 5762 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5763 (hp : Nat.Prime 5763) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5763 ∧ Nat.Prime (m * 5763 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5764 (hp : Nat.Prime 5764) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5764 ∧ Nat.Prime (m * 5764 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5765 (hp : Nat.Prime 5765) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5765 ∧ Nat.Prime (m * 5765 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5766 (hp : Nat.Prime 5766) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5766 ∧ Nat.Prime (m * 5766 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5767 (hp : Nat.Prime 5767) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5767 ∧ Nat.Prime (m * 5767 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5768 (hp : Nat.Prime 5768) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5768 ∧ Nat.Prime (m * 5768 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5769 (hp : Nat.Prime 5769) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5769 ∧ Nat.Prime (m * 5769 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5770 (hp : Nat.Prime 5770) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5770 ∧ Nat.Prime (m * 5770 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5771 (hp : Nat.Prime 5771) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5771 ∧ Nat.Prime (m * 5771 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5772 (hp : Nat.Prime 5772) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5772 ∧ Nat.Prime (m * 5772 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5773 (hp : Nat.Prime 5773) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5773 ∧ Nat.Prime (m * 5773 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5774 (hp : Nat.Prime 5774) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5774 ∧ Nat.Prime (m * 5774 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5775 (hp : Nat.Prime 5775) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5775 ∧ Nat.Prime (m * 5775 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5776 (hp : Nat.Prime 5776) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5776 ∧ Nat.Prime (m * 5776 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5777 (hp : Nat.Prime 5777) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5777 ∧ Nat.Prime (m * 5777 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5778 (hp : Nat.Prime 5778) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5778 ∧ Nat.Prime (m * 5778 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5779 (hp : Nat.Prime 5779) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5779 ∧ Nat.Prime (m * 5779 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5780 (hp : Nat.Prime 5780) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5780 ∧ Nat.Prime (m * 5780 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5781 (hp : Nat.Prime 5781) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5781 ∧ Nat.Prime (m * 5781 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5782 (hp : Nat.Prime 5782) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5782 ∧ Nat.Prime (m * 5782 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5783 (hp : Nat.Prime 5783) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5783 ∧ Nat.Prime (m * 5783 + 1) :=
  ⟨14, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5784 (hp : Nat.Prime 5784) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5784 ∧ Nat.Prime (m * 5784 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5785 (hp : Nat.Prime 5785) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5785 ∧ Nat.Prime (m * 5785 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5786 (hp : Nat.Prime 5786) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5786 ∧ Nat.Prime (m * 5786 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5787 (hp : Nat.Prime 5787) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5787 ∧ Nat.Prime (m * 5787 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5788 (hp : Nat.Prime 5788) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5788 ∧ Nat.Prime (m * 5788 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5789 (hp : Nat.Prime 5789) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5789 ∧ Nat.Prime (m * 5789 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5790 (hp : Nat.Prime 5790) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5790 ∧ Nat.Prime (m * 5790 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5791 (hp : Nat.Prime 5791) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5791 ∧ Nat.Prime (m * 5791 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5792 (hp : Nat.Prime 5792) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5792 ∧ Nat.Prime (m * 5792 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5793 (hp : Nat.Prime 5793) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5793 ∧ Nat.Prime (m * 5793 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5794 (hp : Nat.Prime 5794) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5794 ∧ Nat.Prime (m * 5794 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5795 (hp : Nat.Prime 5795) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5795 ∧ Nat.Prime (m * 5795 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5796 (hp : Nat.Prime 5796) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5796 ∧ Nat.Prime (m * 5796 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5797 (hp : Nat.Prime 5797) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5797 ∧ Nat.Prime (m * 5797 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5798 (hp : Nat.Prime 5798) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5798 ∧ Nat.Prime (m * 5798 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5799 (hp : Nat.Prime 5799) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5799 ∧ Nat.Prime (m * 5799 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5800 (hp : Nat.Prime 5800) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5800 ∧ Nat.Prime (m * 5800 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5801 (hp : Nat.Prime 5801) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5801 ∧ Nat.Prime (m * 5801 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5802 (hp : Nat.Prime 5802) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5802 ∧ Nat.Prime (m * 5802 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5803 (hp : Nat.Prime 5803) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5803 ∧ Nat.Prime (m * 5803 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5804 (hp : Nat.Prime 5804) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5804 ∧ Nat.Prime (m * 5804 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5805 (hp : Nat.Prime 5805) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5805 ∧ Nat.Prime (m * 5805 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5806 (hp : Nat.Prime 5806) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5806 ∧ Nat.Prime (m * 5806 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5807 (hp : Nat.Prime 5807) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5807 ∧ Nat.Prime (m * 5807 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5808 (hp : Nat.Prime 5808) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5808 ∧ Nat.Prime (m * 5808 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5809 (hp : Nat.Prime 5809) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5809 ∧ Nat.Prime (m * 5809 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5810 (hp : Nat.Prime 5810) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5810 ∧ Nat.Prime (m * 5810 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5811 (hp : Nat.Prime 5811) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5811 ∧ Nat.Prime (m * 5811 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5812 (hp : Nat.Prime 5812) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5812 ∧ Nat.Prime (m * 5812 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5813 (hp : Nat.Prime 5813) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5813 ∧ Nat.Prime (m * 5813 + 1) :=
  ⟨36, by decide, by norm_num, by norm_num, (lucas_prime 209269 2 [2, 2, 3, 3, 5813] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_5814 (hp : Nat.Prime 5814) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5814 ∧ Nat.Prime (m * 5814 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5815 (hp : Nat.Prime 5815) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5815 ∧ Nat.Prime (m * 5815 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5816 (hp : Nat.Prime 5816) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5816 ∧ Nat.Prime (m * 5816 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5817 (hp : Nat.Prime 5817) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5817 ∧ Nat.Prime (m * 5817 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5818 (hp : Nat.Prime 5818) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5818 ∧ Nat.Prime (m * 5818 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5819 (hp : Nat.Prime 5819) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5819 ∧ Nat.Prime (m * 5819 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5820 (hp : Nat.Prime 5820) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5820 ∧ Nat.Prime (m * 5820 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5821 (hp : Nat.Prime 5821) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5821 ∧ Nat.Prime (m * 5821 + 1) :=
  ⟨10, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5822 (hp : Nat.Prime 5822) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5822 ∧ Nat.Prime (m * 5822 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5823 (hp : Nat.Prime 5823) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5823 ∧ Nat.Prime (m * 5823 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5824 (hp : Nat.Prime 5824) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5824 ∧ Nat.Prime (m * 5824 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5825 (hp : Nat.Prime 5825) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5825 ∧ Nat.Prime (m * 5825 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5826 (hp : Nat.Prime 5826) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5826 ∧ Nat.Prime (m * 5826 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5827 (hp : Nat.Prime 5827) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5827 ∧ Nat.Prime (m * 5827 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5828 (hp : Nat.Prime 5828) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5828 ∧ Nat.Prime (m * 5828 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5829 (hp : Nat.Prime 5829) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5829 ∧ Nat.Prime (m * 5829 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5830 (hp : Nat.Prime 5830) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5830 ∧ Nat.Prime (m * 5830 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5831 (hp : Nat.Prime 5831) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5831 ∧ Nat.Prime (m * 5831 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5832 (hp : Nat.Prime 5832) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5832 ∧ Nat.Prime (m * 5832 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5833 (hp : Nat.Prime 5833) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5833 ∧ Nat.Prime (m * 5833 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5834 (hp : Nat.Prime 5834) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5834 ∧ Nat.Prime (m * 5834 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5835 (hp : Nat.Prime 5835) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5835 ∧ Nat.Prime (m * 5835 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5836 (hp : Nat.Prime 5836) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5836 ∧ Nat.Prime (m * 5836 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5837 (hp : Nat.Prime 5837) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5837 ∧ Nat.Prime (m * 5837 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5838 (hp : Nat.Prime 5838) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5838 ∧ Nat.Prime (m * 5838 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5839 (hp : Nat.Prime 5839) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5839 ∧ Nat.Prime (m * 5839 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5840 (hp : Nat.Prime 5840) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5840 ∧ Nat.Prime (m * 5840 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5841 (hp : Nat.Prime 5841) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5841 ∧ Nat.Prime (m * 5841 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5842 (hp : Nat.Prime 5842) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5842 ∧ Nat.Prime (m * 5842 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5843 (hp : Nat.Prime 5843) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5843 ∧ Nat.Prime (m * 5843 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5844 (hp : Nat.Prime 5844) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5844 ∧ Nat.Prime (m * 5844 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5845 (hp : Nat.Prime 5845) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5845 ∧ Nat.Prime (m * 5845 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5846 (hp : Nat.Prime 5846) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5846 ∧ Nat.Prime (m * 5846 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5847 (hp : Nat.Prime 5847) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5847 ∧ Nat.Prime (m * 5847 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5848 (hp : Nat.Prime 5848) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5848 ∧ Nat.Prime (m * 5848 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5849 (hp : Nat.Prime 5849) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5849 ∧ Nat.Prime (m * 5849 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5850 (hp : Nat.Prime 5850) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5850 ∧ Nat.Prime (m * 5850 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5851 (hp : Nat.Prime 5851) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5851 ∧ Nat.Prime (m * 5851 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5852 (hp : Nat.Prime 5852) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5852 ∧ Nat.Prime (m * 5852 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5853 (hp : Nat.Prime 5853) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5853 ∧ Nat.Prime (m * 5853 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5854 (hp : Nat.Prime 5854) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5854 ∧ Nat.Prime (m * 5854 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5855 (hp : Nat.Prime 5855) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5855 ∧ Nat.Prime (m * 5855 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5856 (hp : Nat.Prime 5856) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5856 ∧ Nat.Prime (m * 5856 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5857 (hp : Nat.Prime 5857) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5857 ∧ Nat.Prime (m * 5857 + 1) :=
  ⟨28, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5858 (hp : Nat.Prime 5858) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5858 ∧ Nat.Prime (m * 5858 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5859 (hp : Nat.Prime 5859) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5859 ∧ Nat.Prime (m * 5859 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5860 (hp : Nat.Prime 5860) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5860 ∧ Nat.Prime (m * 5860 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5861 (hp : Nat.Prime 5861) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5861 ∧ Nat.Prime (m * 5861 + 1) :=
  ⟨8, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5862 (hp : Nat.Prime 5862) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5862 ∧ Nat.Prime (m * 5862 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5863 (hp : Nat.Prime 5863) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5863 ∧ Nat.Prime (m * 5863 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5864 (hp : Nat.Prime 5864) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5864 ∧ Nat.Prime (m * 5864 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5865 (hp : Nat.Prime 5865) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5865 ∧ Nat.Prime (m * 5865 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5866 (hp : Nat.Prime 5866) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5866 ∧ Nat.Prime (m * 5866 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5867 (hp : Nat.Prime 5867) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5867 ∧ Nat.Prime (m * 5867 + 1) :=
  ⟨14, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5868 (hp : Nat.Prime 5868) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5868 ∧ Nat.Prime (m * 5868 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5869 (hp : Nat.Prime 5869) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5869 ∧ Nat.Prime (m * 5869 + 1) :=
  ⟨12, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5870 (hp : Nat.Prime 5870) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5870 ∧ Nat.Prime (m * 5870 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5871 (hp : Nat.Prime 5871) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5871 ∧ Nat.Prime (m * 5871 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5872 (hp : Nat.Prime 5872) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5872 ∧ Nat.Prime (m * 5872 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5873 (hp : Nat.Prime 5873) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5873 ∧ Nat.Prime (m * 5873 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5874 (hp : Nat.Prime 5874) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5874 ∧ Nat.Prime (m * 5874 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5875 (hp : Nat.Prime 5875) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5875 ∧ Nat.Prime (m * 5875 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5876 (hp : Nat.Prime 5876) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5876 ∧ Nat.Prime (m * 5876 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5877 (hp : Nat.Prime 5877) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5877 ∧ Nat.Prime (m * 5877 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5878 (hp : Nat.Prime 5878) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5878 ∧ Nat.Prime (m * 5878 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5879 (hp : Nat.Prime 5879) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5879 ∧ Nat.Prime (m * 5879 + 1) :=
  ⟨12, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5880 (hp : Nat.Prime 5880) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5880 ∧ Nat.Prime (m * 5880 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5881 (hp : Nat.Prime 5881) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5881 ∧ Nat.Prime (m * 5881 + 1) :=
  ⟨12, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5882 (hp : Nat.Prime 5882) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5882 ∧ Nat.Prime (m * 5882 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5883 (hp : Nat.Prime 5883) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5883 ∧ Nat.Prime (m * 5883 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5884 (hp : Nat.Prime 5884) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5884 ∧ Nat.Prime (m * 5884 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5885 (hp : Nat.Prime 5885) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5885 ∧ Nat.Prime (m * 5885 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5886 (hp : Nat.Prime 5886) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5886 ∧ Nat.Prime (m * 5886 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5887 (hp : Nat.Prime 5887) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5887 ∧ Nat.Prime (m * 5887 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5888 (hp : Nat.Prime 5888) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5888 ∧ Nat.Prime (m * 5888 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5889 (hp : Nat.Prime 5889) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5889 ∧ Nat.Prime (m * 5889 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5890 (hp : Nat.Prime 5890) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5890 ∧ Nat.Prime (m * 5890 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5891 (hp : Nat.Prime 5891) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5891 ∧ Nat.Prime (m * 5891 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5892 (hp : Nat.Prime 5892) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5892 ∧ Nat.Prime (m * 5892 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5893 (hp : Nat.Prime 5893) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5893 ∧ Nat.Prime (m * 5893 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5894 (hp : Nat.Prime 5894) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5894 ∧ Nat.Prime (m * 5894 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5895 (hp : Nat.Prime 5895) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5895 ∧ Nat.Prime (m * 5895 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5896 (hp : Nat.Prime 5896) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5896 ∧ Nat.Prime (m * 5896 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5897 (hp : Nat.Prime 5897) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5897 ∧ Nat.Prime (m * 5897 + 1) :=
  ⟨14, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5898 (hp : Nat.Prime 5898) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5898 ∧ Nat.Prime (m * 5898 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5899 (hp : Nat.Prime 5899) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5899 ∧ Nat.Prime (m * 5899 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5900 (hp : Nat.Prime 5900) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5900 ∧ Nat.Prime (m * 5900 + 1) :=
  by exact absurd hp (by norm_num)

private theorem block_5751_5775 (p : ℕ) (hlo : 5751 ≤ p) (hhi : p ≤ 5775) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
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
private theorem block_5776_5800 (p : ℕ) (hlo : 5776 ≤ p) (hhi : p ≤ 5800) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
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
private theorem block_5801_5825 (p : ℕ) (hlo : 5801 ≤ p) (hhi : p ≤ 5825) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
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
private theorem block_5826_5850 (p : ℕ) (hlo : 5826 ≤ p) (hhi : p ≤ 5850) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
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
private theorem block_5851_5875 (p : ℕ) (hlo : 5851 ≤ p) (hhi : p ≤ 5875) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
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
private theorem block_5876_5900 (p : ℕ) (hlo : 5876 ≤ p) (hhi : p ≤ 5900) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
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

private theorem of_range (p : ℕ) (hlo : 5751 ≤ p) (hN : p ≤ 5900) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  rcases Nat.lt_or_ge p 5776 with h5776 | h5776
  · exact block_5751_5775 p hlo (Nat.lt_succ_iff.mp h5776) h0
  rcases Nat.lt_or_ge p 5801 with h5801 | h5801
  · exact block_5776_5800 p h5776 (Nat.lt_succ_iff.mp h5801) h0
  rcases Nat.lt_or_ge p 5826 with h5826 | h5826
  · exact block_5801_5825 p h5801 (Nat.lt_succ_iff.mp h5826) h0
  rcases Nat.lt_or_ge p 5851 with h5851 | h5851
  · exact block_5826_5850 p h5826 (Nat.lt_succ_iff.mp h5851) h0
  rcases Nat.lt_or_ge p 5876 with h5876 | h5876
  · exact block_5851_5875 p h5851 (Nat.lt_succ_iff.mp h5876) h0
  exact block_5876_5900 p h5876 hN h0

def H1 : Prop := ∀ p : ℕ, 5750 < p → p ≤ 5900 → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

def H2 : Prop := ∀ p : ℕ, 5900 < p → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

theorem H1_holds : H1 := by
  intro p hlo hhi h0
  have hl : 5751 ≤ p := by omega
  exact of_range p hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0
  by_cases hle : p ≤ 5900
  · exact h1 p hlo hle a0
  · exact h2 p (by omega) a0

end OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
