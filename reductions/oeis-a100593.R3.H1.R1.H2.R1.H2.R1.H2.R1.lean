import OMAReductions.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a100593.R3.H1.R1.H2.R1.H2.R1 at n = 767 (cases in [618, 767]). -/

namespace OMA.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_618 (he : Even 618) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 618 :=
  ⟨5, 613, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_619 (he : Even 619) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 619 :=
  absurd he (by decide)
private theorem exists_620 (he : Even 620) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 620 :=
  ⟨3, 617, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_621 (he : Even 621) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 621 :=
  absurd he (by decide)
private theorem exists_622 (he : Even 622) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 622 :=
  ⟨3, 619, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_623 (he : Even 623) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 623 :=
  absurd he (by decide)
private theorem exists_624 (he : Even 624) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 624 :=
  ⟨5, 619, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_625 (he : Even 625) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 625 :=
  absurd he (by decide)
private theorem exists_626 (he : Even 626) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 626 :=
  ⟨7, 619, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_627 (he : Even 627) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 627 :=
  absurd he (by decide)
private theorem exists_628 (he : Even 628) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 628 :=
  ⟨11, 617, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_629 (he : Even 629) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 629 :=
  absurd he (by decide)
private theorem exists_630 (he : Even 630) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 630 :=
  ⟨11, 619, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_631 (he : Even 631) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 631 :=
  absurd he (by decide)
private theorem exists_632 (he : Even 632) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 632 :=
  ⟨13, 619, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_633 (he : Even 633) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 633 :=
  absurd he (by decide)
private theorem exists_634 (he : Even 634) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 634 :=
  ⟨3, 631, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_635 (he : Even 635) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 635 :=
  absurd he (by decide)
private theorem exists_636 (he : Even 636) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 636 :=
  ⟨5, 631, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_637 (he : Even 637) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 637 :=
  absurd he (by decide)
private theorem exists_638 (he : Even 638) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 638 :=
  ⟨7, 631, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_639 (he : Even 639) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 639 :=
  absurd he (by decide)
private theorem exists_640 (he : Even 640) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 640 :=
  ⟨23, 617, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_641 (he : Even 641) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 641 :=
  absurd he (by decide)
private theorem exists_642 (he : Even 642) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 642 :=
  ⟨11, 631, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_643 (he : Even 643) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 643 :=
  absurd he (by decide)
private theorem exists_644 (he : Even 644) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 644 :=
  ⟨3, 641, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_645 (he : Even 645) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 645 :=
  absurd he (by decide)
private theorem exists_646 (he : Even 646) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 646 :=
  ⟨3, 643, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_647 (he : Even 647) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 647 :=
  absurd he (by decide)
private theorem exists_648 (he : Even 648) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 648 :=
  ⟨5, 643, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_649 (he : Even 649) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 649 :=
  absurd he (by decide)
private theorem exists_650 (he : Even 650) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 650 :=
  ⟨3, 647, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_651 (he : Even 651) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 651 :=
  absurd he (by decide)
private theorem exists_652 (he : Even 652) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 652 :=
  ⟨5, 647, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_653 (he : Even 653) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 653 :=
  absurd he (by decide)
private theorem exists_654 (he : Even 654) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 654 :=
  ⟨7, 647, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_655 (he : Even 655) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 655 :=
  absurd he (by decide)
private theorem exists_656 (he : Even 656) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 656 :=
  ⟨3, 653, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_657 (he : Even 657) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 657 :=
  absurd he (by decide)
private theorem exists_658 (he : Even 658) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 658 :=
  ⟨5, 653, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_659 (he : Even 659) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 659 :=
  absurd he (by decide)
private theorem exists_660 (he : Even 660) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 660 :=
  ⟨7, 653, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_661 (he : Even 661) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 661 :=
  absurd he (by decide)
private theorem exists_662 (he : Even 662) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 662 :=
  ⟨3, 659, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_663 (he : Even 663) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 663 :=
  absurd he (by decide)
private theorem exists_664 (he : Even 664) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 664 :=
  ⟨3, 661, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_665 (he : Even 665) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 665 :=
  absurd he (by decide)
private theorem exists_666 (he : Even 666) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 666 :=
  ⟨5, 661, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_667 (he : Even 667) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 667 :=
  absurd he (by decide)
private theorem exists_668 (he : Even 668) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 668 :=
  ⟨7, 661, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_669 (he : Even 669) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 669 :=
  absurd he (by decide)
private theorem exists_670 (he : Even 670) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 670 :=
  ⟨11, 659, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_671 (he : Even 671) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 671 :=
  absurd he (by decide)
private theorem exists_672 (he : Even 672) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 672 :=
  ⟨11, 661, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_673 (he : Even 673) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 673 :=
  absurd he (by decide)
private theorem exists_674 (he : Even 674) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 674 :=
  ⟨13, 661, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_675 (he : Even 675) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 675 :=
  absurd he (by decide)
private theorem exists_676 (he : Even 676) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 676 :=
  ⟨3, 673, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_677 (he : Even 677) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 677 :=
  absurd he (by decide)
private theorem exists_678 (he : Even 678) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 678 :=
  ⟨5, 673, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_679 (he : Even 679) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 679 :=
  absurd he (by decide)
private theorem exists_680 (he : Even 680) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 680 :=
  ⟨3, 677, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_681 (he : Even 681) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 681 :=
  absurd he (by decide)
private theorem exists_682 (he : Even 682) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 682 :=
  ⟨5, 677, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_683 (he : Even 683) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 683 :=
  absurd he (by decide)
private theorem exists_684 (he : Even 684) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 684 :=
  ⟨7, 677, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_685 (he : Even 685) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 685 :=
  absurd he (by decide)
private theorem exists_686 (he : Even 686) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 686 :=
  ⟨3, 683, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_687 (he : Even 687) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 687 :=
  absurd he (by decide)
private theorem exists_688 (he : Even 688) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 688 :=
  ⟨5, 683, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_689 (he : Even 689) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 689 :=
  absurd he (by decide)
private theorem exists_690 (he : Even 690) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 690 :=
  ⟨7, 683, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_691 (he : Even 691) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 691 :=
  absurd he (by decide)
private theorem exists_692 (he : Even 692) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 692 :=
  ⟨19, 673, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_693 (he : Even 693) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 693 :=
  absurd he (by decide)
private theorem exists_694 (he : Even 694) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 694 :=
  ⟨3, 691, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_695 (he : Even 695) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 695 :=
  absurd he (by decide)
private theorem exists_696 (he : Even 696) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 696 :=
  ⟨5, 691, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_697 (he : Even 697) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 697 :=
  absurd he (by decide)
private theorem exists_698 (he : Even 698) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 698 :=
  ⟨7, 691, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_699 (he : Even 699) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 699 :=
  absurd he (by decide)
private theorem exists_700 (he : Even 700) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 700 :=
  ⟨17, 683, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_701 (he : Even 701) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 701 :=
  absurd he (by decide)
private theorem exists_702 (he : Even 702) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 702 :=
  ⟨11, 691, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_703 (he : Even 703) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 703 :=
  absurd he (by decide)
private theorem exists_704 (he : Even 704) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 704 :=
  ⟨3, 701, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_705 (he : Even 705) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 705 :=
  absurd he (by decide)
private theorem exists_706 (he : Even 706) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 706 :=
  ⟨5, 701, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_707 (he : Even 707) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 707 :=
  absurd he (by decide)
private theorem exists_708 (he : Even 708) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 708 :=
  ⟨7, 701, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_709 (he : Even 709) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 709 :=
  absurd he (by decide)
private theorem exists_710 (he : Even 710) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 710 :=
  ⟨19, 691, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_711 (he : Even 711) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 711 :=
  absurd he (by decide)
private theorem exists_712 (he : Even 712) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 712 :=
  ⟨3, 709, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_713 (he : Even 713) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 713 :=
  absurd he (by decide)
private theorem exists_714 (he : Even 714) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 714 :=
  ⟨5, 709, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_715 (he : Even 715) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 715 :=
  absurd he (by decide)
private theorem exists_716 (he : Even 716) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 716 :=
  ⟨7, 709, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_717 (he : Even 717) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 717 :=
  absurd he (by decide)
private theorem exists_718 (he : Even 718) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 718 :=
  ⟨17, 701, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_719 (he : Even 719) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 719 :=
  absurd he (by decide)
private theorem exists_720 (he : Even 720) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 720 :=
  ⟨11, 709, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_721 (he : Even 721) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 721 :=
  absurd he (by decide)
private theorem exists_722 (he : Even 722) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 722 :=
  ⟨3, 719, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_723 (he : Even 723) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 723 :=
  absurd he (by decide)
private theorem exists_724 (he : Even 724) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 724 :=
  ⟨5, 719, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_725 (he : Even 725) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 725 :=
  absurd he (by decide)
private theorem exists_726 (he : Even 726) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 726 :=
  ⟨7, 719, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_727 (he : Even 727) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 727 :=
  absurd he (by decide)
private theorem exists_728 (he : Even 728) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 728 :=
  ⟨19, 709, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_729 (he : Even 729) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 729 :=
  absurd he (by decide)
private theorem exists_730 (he : Even 730) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 730 :=
  ⟨3, 727, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_731 (he : Even 731) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 731 :=
  absurd he (by decide)
private theorem exists_732 (he : Even 732) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 732 :=
  ⟨5, 727, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_733 (he : Even 733) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 733 :=
  absurd he (by decide)
private theorem exists_734 (he : Even 734) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 734 :=
  ⟨7, 727, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_735 (he : Even 735) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 735 :=
  absurd he (by decide)
private theorem exists_736 (he : Even 736) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 736 :=
  ⟨3, 733, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_737 (he : Even 737) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 737 :=
  absurd he (by decide)
private theorem exists_738 (he : Even 738) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 738 :=
  ⟨5, 733, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_739 (he : Even 739) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 739 :=
  absurd he (by decide)
private theorem exists_740 (he : Even 740) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 740 :=
  ⟨7, 733, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_741 (he : Even 741) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 741 :=
  absurd he (by decide)
private theorem exists_742 (he : Even 742) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 742 :=
  ⟨3, 739, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_743 (he : Even 743) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 743 :=
  absurd he (by decide)
private theorem exists_744 (he : Even 744) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 744 :=
  ⟨5, 739, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_745 (he : Even 745) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 745 :=
  absurd he (by decide)
private theorem exists_746 (he : Even 746) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 746 :=
  ⟨3, 743, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_747 (he : Even 747) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 747 :=
  absurd he (by decide)
private theorem exists_748 (he : Even 748) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 748 :=
  ⟨5, 743, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_749 (he : Even 749) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 749 :=
  absurd he (by decide)
private theorem exists_750 (he : Even 750) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 750 :=
  ⟨7, 743, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_751 (he : Even 751) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 751 :=
  absurd he (by decide)
private theorem exists_752 (he : Even 752) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 752 :=
  ⟨13, 739, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_753 (he : Even 753) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 753 :=
  absurd he (by decide)
private theorem exists_754 (he : Even 754) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 754 :=
  ⟨3, 751, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_755 (he : Even 755) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 755 :=
  absurd he (by decide)
private theorem exists_756 (he : Even 756) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 756 :=
  ⟨5, 751, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_757 (he : Even 757) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 757 :=
  absurd he (by decide)
private theorem exists_758 (he : Even 758) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 758 :=
  ⟨7, 751, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_759 (he : Even 759) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 759 :=
  absurd he (by decide)
private theorem exists_760 (he : Even 760) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 760 :=
  ⟨3, 757, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_761 (he : Even 761) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 761 :=
  absurd he (by decide)
private theorem exists_762 (he : Even 762) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 762 :=
  ⟨5, 757, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_763 (he : Even 763) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 763 :=
  absurd he (by decide)
private theorem exists_764 (he : Even 764) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 764 :=
  ⟨3, 761, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_765 (he : Even 765) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 765 :=
  absurd he (by decide)
private theorem exists_766 (he : Even 766) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 766 :=
  ⟨5, 761, (by norm_num), (by norm_num), by norm_num, by norm_num⟩
private theorem exists_767 (he : Even 767) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 767 :=
  absurd he (by decide)

private theorem block_618_642 (n : ℕ) (hlo : 618 ≤ n) (hhi : n ≤ 642) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
private theorem block_643_667 (n : ℕ) (hlo : 643 ≤ n) (hhi : n ≤ 667) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
private theorem block_668_692 (n : ℕ) (hlo : 668 ≤ n) (hhi : n ≤ 692) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
private theorem block_693_717 (n : ℕ) (hlo : 693 ≤ n) (hhi : n ≤ 717) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
private theorem block_718_742 (n : ℕ) (hlo : 718 ≤ n) (hhi : n ≤ 742) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
private theorem block_743_767 (n : ℕ) (hlo : 743 ≤ n) (hhi : n ≤ 767) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  interval_cases n
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0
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

private theorem of_range (n : ℕ) (hlo : 618 ≤ n) (hN : n ≤ 767) (h0 : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  rcases Nat.lt_or_ge n 643 with h643 | h643
  · exact block_618_642 n hlo (Nat.lt_succ_iff.mp h643) h0
  rcases Nat.lt_or_ge n 668 with h668 | h668
  · exact block_643_667 n h643 (Nat.lt_succ_iff.mp h668) h0
  rcases Nat.lt_or_ge n 693 with h693 | h693
  · exact block_668_692 n h668 (Nat.lt_succ_iff.mp h693) h0
  rcases Nat.lt_or_ge n 718 with h718 | h718
  · exact block_693_717 n h693 (Nat.lt_succ_iff.mp h718) h0
  rcases Nat.lt_or_ge n 743 with h743 | h743
  · exact block_718_742 n h718 (Nat.lt_succ_iff.mp h743) h0
  exact block_743_767 n h743 hN h0

def H1 : Prop := ∀ n : ℕ, 617 < n → n ≤ 767 → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n

def H2 : Prop := ∀ n : ℕ, 767 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 618 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 767
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1_H2_R1
