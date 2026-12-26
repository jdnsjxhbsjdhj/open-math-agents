import OMAReductions.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155860.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_651 : ∃ a b : ℕ, (6 * 651 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 651 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_652 : ∃ a b : ℕ, (6 * 652 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 652 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_653 : ∃ a b : ℕ, (6 * 653 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 653 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_654 : ∃ a b : ℕ, (6 * 654 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 654 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_655 : ∃ a b : ℕ, (6 * 655 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 655 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_656 : ∃ a b : ℕ, (6 * 656 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 656 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_657 : ∃ a b : ℕ, (6 * 657 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 657 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_658 : ∃ a b : ℕ, (6 * 658 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 658 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_659 : ∃ a b : ℕ, (6 * 659 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 659 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_660 : ∃ a b : ℕ, (6 * 660 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 660 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_661 : ∃ a b : ℕ, (6 * 661 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 661 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_662 : ∃ a b : ℕ, (6 * 662 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 662 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_663 : ∃ a b : ℕ, (6 * 663 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 663 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_664 : ∃ a b : ℕ, (6 * 664 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 664 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, Or.inl (by norm_num)⟩
private theorem exists_665 : ∃ a b : ℕ, (6 * 665 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 665 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_666 : ∃ a b : ℕ, (6 * 666 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 666 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_667 : ∃ a b : ℕ, (6 * 667 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 667 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_668 : ∃ a b : ℕ, (6 * 668 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 668 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_669 : ∃ a b : ℕ, (6 * 669 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 669 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_670 : ∃ a b : ℕ, (6 * 670 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 670 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_671 : ∃ a b : ℕ, (6 * 671 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 671 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_672 : ∃ a b : ℕ, (6 * 672 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 672 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_673 : ∃ a b : ℕ, (6 * 673 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 673 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_674 : ∃ a b : ℕ, (6 * 674 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 674 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_675 : ∃ a b : ℕ, (6 * 675 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 675 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_676 : ∃ a b : ℕ, (6 * 676 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 676 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_677 : ∃ a b : ℕ, (6 * 677 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 677 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_678 : ∃ a b : ℕ, (6 * 678 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 678 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_679 : ∃ a b : ℕ, (6 * 679 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 679 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_680 : ∃ a b : ℕ, (6 * 680 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 680 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_681 : ∃ a b : ℕ, (6 * 681 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 681 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_682 : ∃ a b : ℕ, (6 * 682 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 682 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_683 : ∃ a b : ℕ, (6 * 683 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 683 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_684 : ∃ a b : ℕ, (6 * 684 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 684 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_685 : ∃ a b : ℕ, (6 * 685 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 685 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_686 : ∃ a b : ℕ, (6 * 686 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 686 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_687 : ∃ a b : ℕ, (6 * 687 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 687 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_688 : ∃ a b : ℕ, (6 * 688 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 688 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_689 : ∃ a b : ℕ, (6 * 689 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 689 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_690 : ∃ a b : ℕ, (6 * 690 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 690 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_691 : ∃ a b : ℕ, (6 * 691 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 691 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_692 : ∃ a b : ℕ, (6 * 692 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 692 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_693 : ∃ a b : ℕ, (6 * 693 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 693 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_694 : ∃ a b : ℕ, (6 * 694 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 694 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_695 : ∃ a b : ℕ, (6 * 695 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 695 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_696 : ∃ a b : ℕ, (6 * 696 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 696 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_697 : ∃ a b : ℕ, (6 * 697 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 697 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_698 : ∃ a b : ℕ, (6 * 698 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 698 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_699 : ∃ a b : ℕ, (6 * 699 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 699 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, Or.inl (by norm_num)⟩
private theorem exists_700 : ∃ a b : ℕ, (6 * 700 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 700 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_701 : ∃ a b : ℕ, (6 * 701 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 701 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_702 : ∃ a b : ℕ, (6 * 702 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 702 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_703 : ∃ a b : ℕ, (6 * 703 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 703 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_704 : ∃ a b : ℕ, (6 * 704 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 704 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_705 : ∃ a b : ℕ, (6 * 705 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 705 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_706 : ∃ a b : ℕ, (6 * 706 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 706 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_707 : ∃ a b : ℕ, (6 * 707 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 707 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_708 : ∃ a b : ℕ, (6 * 708 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 708 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_709 : ∃ a b : ℕ, (6 * 709 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 709 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_710 : ∃ a b : ℕ, (6 * 710 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 710 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_711 : ∃ a b : ℕ, (6 * 711 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 711 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_712 : ∃ a b : ℕ, (6 * 712 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 712 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_713 : ∃ a b : ℕ, (6 * 713 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 713 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_714 : ∃ a b : ℕ, (6 * 714 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 714 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_715 : ∃ a b : ℕ, (6 * 715 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 715 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_716 : ∃ a b : ℕ, (6 * 716 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 716 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_717 : ∃ a b : ℕ, (6 * 717 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 717 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_718 : ∃ a b : ℕ, (6 * 718 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 718 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_719 : ∃ a b : ℕ, (6 * 719 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 719 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_720 : ∃ a b : ℕ, (6 * 720 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 720 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_721 : ∃ a b : ℕ, (6 * 721 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 721 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, Or.inl (by norm_num)⟩
private theorem exists_722 : ∃ a b : ℕ, (6 * 722 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 722 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_723 : ∃ a b : ℕ, (6 * 723 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 723 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_724 : ∃ a b : ℕ, (6 * 724 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 724 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_725 : ∃ a b : ℕ, (6 * 725 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 725 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_726 : ∃ a b : ℕ, (6 * 726 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 726 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_727 : ∃ a b : ℕ, (6 * 727 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 727 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_728 : ∃ a b : ℕ, (6 * 728 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 728 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_729 : ∃ a b : ℕ, (6 * 729 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 729 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_730 : ∃ a b : ℕ, (6 * 730 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 730 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_731 : ∃ a b : ℕ, (6 * 731 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 731 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_732 : ∃ a b : ℕ, (6 * 732 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 732 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, Or.inl (by norm_num)⟩
private theorem exists_733 : ∃ a b : ℕ, (6 * 733 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 733 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_734 : ∃ a b : ℕ, (6 * 734 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 734 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_735 : ∃ a b : ℕ, (6 * 735 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 735 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_736 : ∃ a b : ℕ, (6 * 736 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 736 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_737 : ∃ a b : ℕ, (6 * 737 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 737 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_738 : ∃ a b : ℕ, (6 * 738 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 738 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_739 : ∃ a b : ℕ, (6 * 739 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 739 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_740 : ∃ a b : ℕ, (6 * 740 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 740 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_741 : ∃ a b : ℕ, (6 * 741 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 741 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_742 : ∃ a b : ℕ, (6 * 742 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 742 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_743 : ∃ a b : ℕ, (6 * 743 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 743 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_744 : ∃ a b : ℕ, (6 * 744 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 744 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_745 : ∃ a b : ℕ, (6 * 745 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 745 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_746 : ∃ a b : ℕ, (6 * 746 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 746 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_747 : ∃ a b : ℕ, (6 * 747 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 747 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_748 : ∃ a b : ℕ, (6 * 748 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 748 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_749 : ∃ a b : ℕ, (6 * 749 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 749 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_750 : ∃ a b : ℕ, (6 * 750 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 750 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_751 : ∃ a b : ℕ, (6 * 751 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 751 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_752 : ∃ a b : ℕ, (6 * 752 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 752 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_753 : ∃ a b : ℕ, (6 * 753 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 753 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_754 : ∃ a b : ℕ, (6 * 754 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 754 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_755 : ∃ a b : ℕ, (6 * 755 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 755 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_756 : ∃ a b : ℕ, (6 * 756 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 756 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_757 : ∃ a b : ℕ, (6 * 757 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 757 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_758 : ∃ a b : ℕ, (6 * 758 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 758 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_759 : ∃ a b : ℕ, (6 * 759 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 759 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_760 : ∃ a b : ℕ, (6 * 760 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 760 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_761 : ∃ a b : ℕ, (6 * 761 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 761 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_762 : ∃ a b : ℕ, (6 * 762 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 762 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_763 : ∃ a b : ℕ, (6 * 763 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 763 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_764 : ∃ a b : ℕ, (6 * 764 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 764 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_765 : ∃ a b : ℕ, (6 * 765 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 765 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_766 : ∃ a b : ℕ, (6 * 766 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 766 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_767 : ∃ a b : ℕ, (6 * 767 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 767 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_768 : ∃ a b : ℕ, (6 * 768 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 768 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_769 : ∃ a b : ℕ, (6 * 769 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 769 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_770 : ∃ a b : ℕ, (6 * 770 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 770 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_771 : ∃ a b : ℕ, (6 * 771 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 771 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_772 : ∃ a b : ℕ, (6 * 772 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 772 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_773 : ∃ a b : ℕ, (6 * 773 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 773 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_774 : ∃ a b : ℕ, (6 * 774 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 774 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_775 : ∃ a b : ℕ, (6 * 775 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 775 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_776 : ∃ a b : ℕ, (6 * 776 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 776 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_777 : ∃ a b : ℕ, (6 * 777 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 777 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_778 : ∃ a b : ℕ, (6 * 778 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 778 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_779 : ∃ a b : ℕ, (6 * 779 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 779 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_780 : ∃ a b : ℕ, (6 * 780 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 780 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_781 : ∃ a b : ℕ, (6 * 781 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 781 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_782 : ∃ a b : ℕ, (6 * 782 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 782 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_783 : ∃ a b : ℕ, (6 * 783 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 783 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_784 : ∃ a b : ℕ, (6 * 784 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 784 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_785 : ∃ a b : ℕ, (6 * 785 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 785 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_786 : ∃ a b : ℕ, (6 * 786 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 786 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_787 : ∃ a b : ℕ, (6 * 787 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 787 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_788 : ∃ a b : ℕ, (6 * 788 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 788 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_789 : ∃ a b : ℕ, (6 * 789 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 789 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_790 : ∃ a b : ℕ, (6 * 790 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 790 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_791 : ∃ a b : ℕ, (6 * 791 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 791 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_792 : ∃ a b : ℕ, (6 * 792 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 792 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_793 : ∃ a b : ℕ, (6 * 793 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 793 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_794 : ∃ a b : ℕ, (6 * 794 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 794 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_795 : ∃ a b : ℕ, (6 * 795 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 795 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_796 : ∃ a b : ℕ, (6 * 796 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 796 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_797 : ∃ a b : ℕ, (6 * 797 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 797 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_798 : ∃ a b : ℕ, (6 * 798 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 798 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_799 : ∃ a b : ℕ, (6 * 799 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 799 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_800 : ∃ a b : ℕ, (6 * 800 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 800 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩

private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800

private theorem of_range (n : ℕ) (hlo : 651 ≤ n) (hN : n ≤ 800) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n hlo (Nat.lt_succ_iff.mp h676)
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701)
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726)
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact block_726_750 n h726 (Nat.lt_succ_iff.mp h751)
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n h751 (Nat.lt_succ_iff.mp h776)
  exact block_776_800 n h776 hN

def H1 : Prop := ∀ n : ℕ, 650 < n → n ≤ 800 → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 800 < n → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 651 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 800
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
