import OMAReductions.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a330775.R2.H2.R1.H2.R1.H2.R1 at p = 5750 (cases in [5601, 5750]). -/

namespace OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_5601 (hp : Nat.Prime 5601) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5601 ∧ Nat.Prime (m * 5601 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5602 (hp : Nat.Prime 5602) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5602 ∧ Nat.Prime (m * 5602 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5603 (hp : Nat.Prime 5603) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5603 ∧ Nat.Prime (m * 5603 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5604 (hp : Nat.Prime 5604) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5604 ∧ Nat.Prime (m * 5604 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5605 (hp : Nat.Prime 5605) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5605 ∧ Nat.Prime (m * 5605 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5606 (hp : Nat.Prime 5606) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5606 ∧ Nat.Prime (m * 5606 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5607 (hp : Nat.Prime 5607) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5607 ∧ Nat.Prime (m * 5607 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5608 (hp : Nat.Prime 5608) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5608 ∧ Nat.Prime (m * 5608 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5609 (hp : Nat.Prime 5609) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5609 ∧ Nat.Prime (m * 5609 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5610 (hp : Nat.Prime 5610) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5610 ∧ Nat.Prime (m * 5610 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5611 (hp : Nat.Prime 5611) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5611 ∧ Nat.Prime (m * 5611 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5612 (hp : Nat.Prime 5612) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5612 ∧ Nat.Prime (m * 5612 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5613 (hp : Nat.Prime 5613) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5613 ∧ Nat.Prime (m * 5613 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5614 (hp : Nat.Prime 5614) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5614 ∧ Nat.Prime (m * 5614 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5615 (hp : Nat.Prime 5615) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5615 ∧ Nat.Prime (m * 5615 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5616 (hp : Nat.Prime 5616) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5616 ∧ Nat.Prime (m * 5616 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5617 (hp : Nat.Prime 5617) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5617 ∧ Nat.Prime (m * 5617 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5618 (hp : Nat.Prime 5618) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5618 ∧ Nat.Prime (m * 5618 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5619 (hp : Nat.Prime 5619) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5619 ∧ Nat.Prime (m * 5619 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5620 (hp : Nat.Prime 5620) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5620 ∧ Nat.Prime (m * 5620 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5621 (hp : Nat.Prime 5621) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5621 ∧ Nat.Prime (m * 5621 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5622 (hp : Nat.Prime 5622) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5622 ∧ Nat.Prime (m * 5622 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5623 (hp : Nat.Prime 5623) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5623 ∧ Nat.Prime (m * 5623 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5624 (hp : Nat.Prime 5624) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5624 ∧ Nat.Prime (m * 5624 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5625 (hp : Nat.Prime 5625) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5625 ∧ Nat.Prime (m * 5625 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5626 (hp : Nat.Prime 5626) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5626 ∧ Nat.Prime (m * 5626 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5627 (hp : Nat.Prime 5627) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5627 ∧ Nat.Prime (m * 5627 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5628 (hp : Nat.Prime 5628) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5628 ∧ Nat.Prime (m * 5628 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5629 (hp : Nat.Prime 5629) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5629 ∧ Nat.Prime (m * 5629 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5630 (hp : Nat.Prime 5630) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5630 ∧ Nat.Prime (m * 5630 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5631 (hp : Nat.Prime 5631) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5631 ∧ Nat.Prime (m * 5631 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5632 (hp : Nat.Prime 5632) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5632 ∧ Nat.Prime (m * 5632 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5633 (hp : Nat.Prime 5633) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5633 ∧ Nat.Prime (m * 5633 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5634 (hp : Nat.Prime 5634) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5634 ∧ Nat.Prime (m * 5634 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5635 (hp : Nat.Prime 5635) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5635 ∧ Nat.Prime (m * 5635 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5636 (hp : Nat.Prime 5636) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5636 ∧ Nat.Prime (m * 5636 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5637 (hp : Nat.Prime 5637) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5637 ∧ Nat.Prime (m * 5637 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5638 (hp : Nat.Prime 5638) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5638 ∧ Nat.Prime (m * 5638 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5639 (hp : Nat.Prime 5639) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5639 ∧ Nat.Prime (m * 5639 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5640 (hp : Nat.Prime 5640) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5640 ∧ Nat.Prime (m * 5640 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5641 (hp : Nat.Prime 5641) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5641 ∧ Nat.Prime (m * 5641 + 1) :=
  ⟨58, by decide, by norm_num, by norm_num, (lucas_prime 327179 2 [2, 29, 5641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_5642 (hp : Nat.Prime 5642) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5642 ∧ Nat.Prime (m * 5642 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5643 (hp : Nat.Prime 5643) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5643 ∧ Nat.Prime (m * 5643 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5644 (hp : Nat.Prime 5644) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5644 ∧ Nat.Prime (m * 5644 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5645 (hp : Nat.Prime 5645) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5645 ∧ Nat.Prime (m * 5645 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5646 (hp : Nat.Prime 5646) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5646 ∧ Nat.Prime (m * 5646 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5647 (hp : Nat.Prime 5647) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5647 ∧ Nat.Prime (m * 5647 + 1) :=
  ⟨16, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5648 (hp : Nat.Prime 5648) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5648 ∧ Nat.Prime (m * 5648 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5649 (hp : Nat.Prime 5649) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5649 ∧ Nat.Prime (m * 5649 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5650 (hp : Nat.Prime 5650) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5650 ∧ Nat.Prime (m * 5650 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5651 (hp : Nat.Prime 5651) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5651 ∧ Nat.Prime (m * 5651 + 1) :=
  ⟨18, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5652 (hp : Nat.Prime 5652) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5652 ∧ Nat.Prime (m * 5652 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5653 (hp : Nat.Prime 5653) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5653 ∧ Nat.Prime (m * 5653 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5654 (hp : Nat.Prime 5654) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5654 ∧ Nat.Prime (m * 5654 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5655 (hp : Nat.Prime 5655) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5655 ∧ Nat.Prime (m * 5655 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5656 (hp : Nat.Prime 5656) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5656 ∧ Nat.Prime (m * 5656 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5657 (hp : Nat.Prime 5657) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5657 ∧ Nat.Prime (m * 5657 + 1) :=
  ⟨26, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5658 (hp : Nat.Prime 5658) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5658 ∧ Nat.Prime (m * 5658 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5659 (hp : Nat.Prime 5659) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5659 ∧ Nat.Prime (m * 5659 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5660 (hp : Nat.Prime 5660) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5660 ∧ Nat.Prime (m * 5660 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5661 (hp : Nat.Prime 5661) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5661 ∧ Nat.Prime (m * 5661 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5662 (hp : Nat.Prime 5662) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5662 ∧ Nat.Prime (m * 5662 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5663 (hp : Nat.Prime 5663) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5663 ∧ Nat.Prime (m * 5663 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5664 (hp : Nat.Prime 5664) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5664 ∧ Nat.Prime (m * 5664 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5665 (hp : Nat.Prime 5665) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5665 ∧ Nat.Prime (m * 5665 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5666 (hp : Nat.Prime 5666) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5666 ∧ Nat.Prime (m * 5666 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5667 (hp : Nat.Prime 5667) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5667 ∧ Nat.Prime (m * 5667 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5668 (hp : Nat.Prime 5668) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5668 ∧ Nat.Prime (m * 5668 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5669 (hp : Nat.Prime 5669) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5669 ∧ Nat.Prime (m * 5669 + 1) :=
  ⟨14, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5670 (hp : Nat.Prime 5670) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5670 ∧ Nat.Prime (m * 5670 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5671 (hp : Nat.Prime 5671) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5671 ∧ Nat.Prime (m * 5671 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5672 (hp : Nat.Prime 5672) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5672 ∧ Nat.Prime (m * 5672 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5673 (hp : Nat.Prime 5673) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5673 ∧ Nat.Prime (m * 5673 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5674 (hp : Nat.Prime 5674) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5674 ∧ Nat.Prime (m * 5674 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5675 (hp : Nat.Prime 5675) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5675 ∧ Nat.Prime (m * 5675 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5676 (hp : Nat.Prime 5676) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5676 ∧ Nat.Prime (m * 5676 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5677 (hp : Nat.Prime 5677) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5677 ∧ Nat.Prime (m * 5677 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5678 (hp : Nat.Prime 5678) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5678 ∧ Nat.Prime (m * 5678 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5679 (hp : Nat.Prime 5679) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5679 ∧ Nat.Prime (m * 5679 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5680 (hp : Nat.Prime 5680) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5680 ∧ Nat.Prime (m * 5680 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5681 (hp : Nat.Prime 5681) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5681 ∧ Nat.Prime (m * 5681 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5682 (hp : Nat.Prime 5682) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5682 ∧ Nat.Prime (m * 5682 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5683 (hp : Nat.Prime 5683) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5683 ∧ Nat.Prime (m * 5683 + 1) :=
  ⟨24, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5684 (hp : Nat.Prime 5684) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5684 ∧ Nat.Prime (m * 5684 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5685 (hp : Nat.Prime 5685) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5685 ∧ Nat.Prime (m * 5685 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5686 (hp : Nat.Prime 5686) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5686 ∧ Nat.Prime (m * 5686 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5687 (hp : Nat.Prime 5687) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5687 ∧ Nat.Prime (m * 5687 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5688 (hp : Nat.Prime 5688) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5688 ∧ Nat.Prime (m * 5688 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5689 (hp : Nat.Prime 5689) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5689 ∧ Nat.Prime (m * 5689 + 1) :=
  ⟨10, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5690 (hp : Nat.Prime 5690) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5690 ∧ Nat.Prime (m * 5690 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5691 (hp : Nat.Prime 5691) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5691 ∧ Nat.Prime (m * 5691 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5692 (hp : Nat.Prime 5692) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5692 ∧ Nat.Prime (m * 5692 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5693 (hp : Nat.Prime 5693) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5693 ∧ Nat.Prime (m * 5693 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5694 (hp : Nat.Prime 5694) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5694 ∧ Nat.Prime (m * 5694 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5695 (hp : Nat.Prime 5695) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5695 ∧ Nat.Prime (m * 5695 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5696 (hp : Nat.Prime 5696) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5696 ∧ Nat.Prime (m * 5696 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5697 (hp : Nat.Prime 5697) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5697 ∧ Nat.Prime (m * 5697 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5698 (hp : Nat.Prime 5698) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5698 ∧ Nat.Prime (m * 5698 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5699 (hp : Nat.Prime 5699) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5699 ∧ Nat.Prime (m * 5699 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5700 (hp : Nat.Prime 5700) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5700 ∧ Nat.Prime (m * 5700 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5701 (hp : Nat.Prime 5701) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5701 ∧ Nat.Prime (m * 5701 + 1) :=
  ⟨22, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5702 (hp : Nat.Prime 5702) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5702 ∧ Nat.Prime (m * 5702 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5703 (hp : Nat.Prime 5703) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5703 ∧ Nat.Prime (m * 5703 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5704 (hp : Nat.Prime 5704) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5704 ∧ Nat.Prime (m * 5704 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5705 (hp : Nat.Prime 5705) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5705 ∧ Nat.Prime (m * 5705 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5706 (hp : Nat.Prime 5706) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5706 ∧ Nat.Prime (m * 5706 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5707 (hp : Nat.Prime 5707) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5707 ∧ Nat.Prime (m * 5707 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5708 (hp : Nat.Prime 5708) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5708 ∧ Nat.Prime (m * 5708 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5709 (hp : Nat.Prime 5709) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5709 ∧ Nat.Prime (m * 5709 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5710 (hp : Nat.Prime 5710) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5710 ∧ Nat.Prime (m * 5710 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5711 (hp : Nat.Prime 5711) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5711 ∧ Nat.Prime (m * 5711 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5712 (hp : Nat.Prime 5712) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5712 ∧ Nat.Prime (m * 5712 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5713 (hp : Nat.Prime 5713) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5713 ∧ Nat.Prime (m * 5713 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5714 (hp : Nat.Prime 5714) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5714 ∧ Nat.Prime (m * 5714 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5715 (hp : Nat.Prime 5715) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5715 ∧ Nat.Prime (m * 5715 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5716 (hp : Nat.Prime 5716) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5716 ∧ Nat.Prime (m * 5716 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5717 (hp : Nat.Prime 5717) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5717 ∧ Nat.Prime (m * 5717 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5718 (hp : Nat.Prime 5718) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5718 ∧ Nat.Prime (m * 5718 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5719 (hp : Nat.Prime 5719) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5719 ∧ Nat.Prime (m * 5719 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5720 (hp : Nat.Prime 5720) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5720 ∧ Nat.Prime (m * 5720 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5721 (hp : Nat.Prime 5721) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5721 ∧ Nat.Prime (m * 5721 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5722 (hp : Nat.Prime 5722) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5722 ∧ Nat.Prime (m * 5722 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5723 (hp : Nat.Prime 5723) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5723 ∧ Nat.Prime (m * 5723 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5724 (hp : Nat.Prime 5724) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5724 ∧ Nat.Prime (m * 5724 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5725 (hp : Nat.Prime 5725) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5725 ∧ Nat.Prime (m * 5725 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5726 (hp : Nat.Prime 5726) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5726 ∧ Nat.Prime (m * 5726 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5727 (hp : Nat.Prime 5727) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5727 ∧ Nat.Prime (m * 5727 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5728 (hp : Nat.Prime 5728) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5728 ∧ Nat.Prime (m * 5728 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5729 (hp : Nat.Prime 5729) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5729 ∧ Nat.Prime (m * 5729 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5730 (hp : Nat.Prime 5730) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5730 ∧ Nat.Prime (m * 5730 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5731 (hp : Nat.Prime 5731) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5731 ∧ Nat.Prime (m * 5731 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5732 (hp : Nat.Prime 5732) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5732 ∧ Nat.Prime (m * 5732 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5733 (hp : Nat.Prime 5733) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5733 ∧ Nat.Prime (m * 5733 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5734 (hp : Nat.Prime 5734) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5734 ∧ Nat.Prime (m * 5734 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5735 (hp : Nat.Prime 5735) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5735 ∧ Nat.Prime (m * 5735 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5736 (hp : Nat.Prime 5736) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5736 ∧ Nat.Prime (m * 5736 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5737 (hp : Nat.Prime 5737) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5737 ∧ Nat.Prime (m * 5737 + 1) :=
  ⟨28, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5738 (hp : Nat.Prime 5738) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5738 ∧ Nat.Prime (m * 5738 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5739 (hp : Nat.Prime 5739) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5739 ∧ Nat.Prime (m * 5739 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5740 (hp : Nat.Prime 5740) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5740 ∧ Nat.Prime (m * 5740 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5741 (hp : Nat.Prime 5741) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5741 ∧ Nat.Prime (m * 5741 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5742 (hp : Nat.Prime 5742) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5742 ∧ Nat.Prime (m * 5742 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5743 (hp : Nat.Prime 5743) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5743 ∧ Nat.Prime (m * 5743 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5744 (hp : Nat.Prime 5744) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5744 ∧ Nat.Prime (m * 5744 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5745 (hp : Nat.Prime 5745) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5745 ∧ Nat.Prime (m * 5745 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5746 (hp : Nat.Prime 5746) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5746 ∧ Nat.Prime (m * 5746 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5747 (hp : Nat.Prime 5747) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5747 ∧ Nat.Prime (m * 5747 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5748 (hp : Nat.Prime 5748) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5748 ∧ Nat.Prime (m * 5748 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5749 (hp : Nat.Prime 5749) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5749 ∧ Nat.Prime (m * 5749 + 1) :=
  ⟨18, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5750 (hp : Nat.Prime 5750) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5750 ∧ Nat.Prime (m * 5750 + 1) :=
  by exact absurd hp (by norm_num)

private theorem block_5601_5625 (p : ℕ) (hlo : 5601 ≤ p) (hhi : p ≤ 5625) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5601 h0
  · exact exists_5602 h0
  · exact exists_5603 h0
  · exact exists_5604 h0
  · exact exists_5605 h0
  · exact exists_5606 h0
  · exact exists_5607 h0
  · exact exists_5608 h0
  · exact exists_5609 h0
  · exact exists_5610 h0
  · exact exists_5611 h0
  · exact exists_5612 h0
  · exact exists_5613 h0
  · exact exists_5614 h0
  · exact exists_5615 h0
  · exact exists_5616 h0
  · exact exists_5617 h0
  · exact exists_5618 h0
  · exact exists_5619 h0
  · exact exists_5620 h0
  · exact exists_5621 h0
  · exact exists_5622 h0
  · exact exists_5623 h0
  · exact exists_5624 h0
  · exact exists_5625 h0
private theorem block_5626_5650 (p : ℕ) (hlo : 5626 ≤ p) (hhi : p ≤ 5650) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5626 h0
  · exact exists_5627 h0
  · exact exists_5628 h0
  · exact exists_5629 h0
  · exact exists_5630 h0
  · exact exists_5631 h0
  · exact exists_5632 h0
  · exact exists_5633 h0
  · exact exists_5634 h0
  · exact exists_5635 h0
  · exact exists_5636 h0
  · exact exists_5637 h0
  · exact exists_5638 h0
  · exact exists_5639 h0
  · exact exists_5640 h0
  · exact exists_5641 h0
  · exact exists_5642 h0
  · exact exists_5643 h0
  · exact exists_5644 h0
  · exact exists_5645 h0
  · exact exists_5646 h0
  · exact exists_5647 h0
  · exact exists_5648 h0
  · exact exists_5649 h0
  · exact exists_5650 h0
private theorem block_5651_5675 (p : ℕ) (hlo : 5651 ≤ p) (hhi : p ≤ 5675) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5651 h0
  · exact exists_5652 h0
  · exact exists_5653 h0
  · exact exists_5654 h0
  · exact exists_5655 h0
  · exact exists_5656 h0
  · exact exists_5657 h0
  · exact exists_5658 h0
  · exact exists_5659 h0
  · exact exists_5660 h0
  · exact exists_5661 h0
  · exact exists_5662 h0
  · exact exists_5663 h0
  · exact exists_5664 h0
  · exact exists_5665 h0
  · exact exists_5666 h0
  · exact exists_5667 h0
  · exact exists_5668 h0
  · exact exists_5669 h0
  · exact exists_5670 h0
  · exact exists_5671 h0
  · exact exists_5672 h0
  · exact exists_5673 h0
  · exact exists_5674 h0
  · exact exists_5675 h0
private theorem block_5676_5700 (p : ℕ) (hlo : 5676 ≤ p) (hhi : p ≤ 5700) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5676 h0
  · exact exists_5677 h0
  · exact exists_5678 h0
  · exact exists_5679 h0
  · exact exists_5680 h0
  · exact exists_5681 h0
  · exact exists_5682 h0
  · exact exists_5683 h0
  · exact exists_5684 h0
  · exact exists_5685 h0
  · exact exists_5686 h0
  · exact exists_5687 h0
  · exact exists_5688 h0
  · exact exists_5689 h0
  · exact exists_5690 h0
  · exact exists_5691 h0
  · exact exists_5692 h0
  · exact exists_5693 h0
  · exact exists_5694 h0
  · exact exists_5695 h0
  · exact exists_5696 h0
  · exact exists_5697 h0
  · exact exists_5698 h0
  · exact exists_5699 h0
  · exact exists_5700 h0
private theorem block_5701_5725 (p : ℕ) (hlo : 5701 ≤ p) (hhi : p ≤ 5725) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5701 h0
  · exact exists_5702 h0
  · exact exists_5703 h0
  · exact exists_5704 h0
  · exact exists_5705 h0
  · exact exists_5706 h0
  · exact exists_5707 h0
  · exact exists_5708 h0
  · exact exists_5709 h0
  · exact exists_5710 h0
  · exact exists_5711 h0
  · exact exists_5712 h0
  · exact exists_5713 h0
  · exact exists_5714 h0
  · exact exists_5715 h0
  · exact exists_5716 h0
  · exact exists_5717 h0
  · exact exists_5718 h0
  · exact exists_5719 h0
  · exact exists_5720 h0
  · exact exists_5721 h0
  · exact exists_5722 h0
  · exact exists_5723 h0
  · exact exists_5724 h0
  · exact exists_5725 h0
private theorem block_5726_5750 (p : ℕ) (hlo : 5726 ≤ p) (hhi : p ≤ 5750) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5726 h0
  · exact exists_5727 h0
  · exact exists_5728 h0
  · exact exists_5729 h0
  · exact exists_5730 h0
  · exact exists_5731 h0
  · exact exists_5732 h0
  · exact exists_5733 h0
  · exact exists_5734 h0
  · exact exists_5735 h0
  · exact exists_5736 h0
  · exact exists_5737 h0
  · exact exists_5738 h0
  · exact exists_5739 h0
  · exact exists_5740 h0
  · exact exists_5741 h0
  · exact exists_5742 h0
  · exact exists_5743 h0
  · exact exists_5744 h0
  · exact exists_5745 h0
  · exact exists_5746 h0
  · exact exists_5747 h0
  · exact exists_5748 h0
  · exact exists_5749 h0
  · exact exists_5750 h0

private theorem of_range (p : ℕ) (hlo : 5601 ≤ p) (hN : p ≤ 5750) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  rcases Nat.lt_or_ge p 5626 with h5626 | h5626
  · exact block_5601_5625 p hlo (Nat.lt_succ_iff.mp h5626) h0
  rcases Nat.lt_or_ge p 5651 with h5651 | h5651
  · exact block_5626_5650 p h5626 (Nat.lt_succ_iff.mp h5651) h0
  rcases Nat.lt_or_ge p 5676 with h5676 | h5676
  · exact block_5651_5675 p h5651 (Nat.lt_succ_iff.mp h5676) h0
  rcases Nat.lt_or_ge p 5701 with h5701 | h5701
  · exact block_5676_5700 p h5676 (Nat.lt_succ_iff.mp h5701) h0
  rcases Nat.lt_or_ge p 5726 with h5726 | h5726
  · exact block_5701_5725 p h5701 (Nat.lt_succ_iff.mp h5726) h0
  exact block_5726_5750 p h5726 hN h0

def H1 : Prop := ∀ p : ℕ, 5600 < p → p ≤ 5750 → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

def H2 : Prop := ∀ p : ℕ, 5750 < p → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

theorem H1_holds : H1 := by
  intro p hlo hhi h0
  have hl : 5601 ≤ p := by omega
  exact of_range p hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0
  by_cases hle : p ≤ 5750
  · exact h1 p hlo hle a0
  · exact h2 p (by omega) a0

end OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1
