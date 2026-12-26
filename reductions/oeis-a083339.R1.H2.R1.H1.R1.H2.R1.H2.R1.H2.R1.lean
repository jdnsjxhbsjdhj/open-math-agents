import OMAReductions.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083339.R1.H2.R1.H1.R1.H2.R1.H2.R1 at k = 758 (cases in [609, 758]). -/

namespace OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_609 (hm : 609 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 609 :=
  ⟨31, 1187, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (hm : 610 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 610 :=
  absurd hm (by decide)
private theorem exists_611 (hm : 611 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 611 :=
  absurd hm (by decide)
private theorem exists_612 (hm : 612 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 612 :=
  absurd hm (by decide)
private theorem exists_613 (hm : 613 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 613 :=
  absurd hm (by decide)
private theorem exists_614 (hm : 614 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 614 :=
  absurd hm (by decide)
private theorem exists_615 (hm : 615 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 615 :=
  ⟨7, 1223, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (hm : 616 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 616 :=
  absurd hm (by decide)
private theorem exists_617 (hm : 617 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 617 :=
  absurd hm (by decide)
private theorem exists_618 (hm : 618 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 618 :=
  absurd hm (by decide)
private theorem exists_619 (hm : 619 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 619 :=
  absurd hm (by decide)
private theorem exists_620 (hm : 620 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 620 :=
  absurd hm (by decide)
private theorem exists_621 (hm : 621 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 621 :=
  ⟨13, 1229, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (hm : 622 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 622 :=
  absurd hm (by decide)
private theorem exists_623 (hm : 623 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 623 :=
  absurd hm (by decide)
private theorem exists_624 (hm : 624 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 624 :=
  absurd hm (by decide)
private theorem exists_625 (hm : 625 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 625 :=
  absurd hm (by decide)
private theorem exists_626 (hm : 626 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 626 :=
  absurd hm (by decide)
private theorem exists_627 (hm : 627 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 627 :=
  ⟨31, 1223, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (hm : 628 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 628 :=
  absurd hm (by decide)
private theorem exists_629 (hm : 629 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 629 :=
  absurd hm (by decide)
private theorem exists_630 (hm : 630 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 630 :=
  absurd hm (by decide)
private theorem exists_631 (hm : 631 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 631 :=
  absurd hm (by decide)
private theorem exists_632 (hm : 632 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 632 :=
  absurd hm (by decide)
private theorem exists_633 (hm : 633 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 633 :=
  ⟨7, 1259, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (hm : 634 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 634 :=
  absurd hm (by decide)
private theorem exists_635 (hm : 635 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 635 :=
  absurd hm (by decide)
private theorem exists_636 (hm : 636 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 636 :=
  absurd hm (by decide)
private theorem exists_637 (hm : 637 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 637 :=
  absurd hm (by decide)
private theorem exists_638 (hm : 638 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 638 :=
  absurd hm (by decide)
private theorem exists_639 (hm : 639 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 639 :=
  ⟨19, 1259, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (hm : 640 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 640 :=
  absurd hm (by decide)
private theorem exists_641 (hm : 641 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 641 :=
  absurd hm (by decide)
private theorem exists_642 (hm : 642 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 642 :=
  absurd hm (by decide)
private theorem exists_643 (hm : 643 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 643 :=
  absurd hm (by decide)
private theorem exists_644 (hm : 644 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 644 :=
  absurd hm (by decide)
private theorem exists_645 (hm : 645 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 645 :=
  ⟨7, 1283, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (hm : 646 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 646 :=
  absurd hm (by decide)
private theorem exists_647 (hm : 647 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 647 :=
  absurd hm (by decide)
private theorem exists_648 (hm : 648 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 648 :=
  absurd hm (by decide)
private theorem exists_649 (hm : 649 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 649 :=
  absurd hm (by decide)
private theorem exists_650 (hm : 650 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 650 :=
  absurd hm (by decide)
private theorem exists_651 (hm : 651 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 651 :=
  ⟨13, 1289, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (hm : 652 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 652 :=
  absurd hm (by decide)
private theorem exists_653 (hm : 653 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 653 :=
  absurd hm (by decide)
private theorem exists_654 (hm : 654 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 654 :=
  absurd hm (by decide)
private theorem exists_655 (hm : 655 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 655 :=
  absurd hm (by decide)
private theorem exists_656 (hm : 656 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 656 :=
  absurd hm (by decide)
private theorem exists_657 (hm : 657 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 657 :=
  ⟨7, 1307, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (hm : 658 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 658 :=
  absurd hm (by decide)
private theorem exists_659 (hm : 659 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 659 :=
  absurd hm (by decide)
private theorem exists_660 (hm : 660 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 660 :=
  absurd hm (by decide)
private theorem exists_661 (hm : 661 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 661 :=
  absurd hm (by decide)
private theorem exists_662 (hm : 662 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 662 :=
  absurd hm (by decide)
private theorem exists_663 (hm : 663 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 663 :=
  ⟨7, 1319, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (hm : 664 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 664 :=
  absurd hm (by decide)
private theorem exists_665 (hm : 665 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 665 :=
  absurd hm (by decide)
private theorem exists_666 (hm : 666 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 666 :=
  absurd hm (by decide)
private theorem exists_667 (hm : 667 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 667 :=
  absurd hm (by decide)
private theorem exists_668 (hm : 668 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 668 :=
  absurd hm (by decide)
private theorem exists_669 (hm : 669 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 669 :=
  ⟨19, 1319, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (hm : 670 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 670 :=
  absurd hm (by decide)
private theorem exists_671 (hm : 671 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 671 :=
  absurd hm (by decide)
private theorem exists_672 (hm : 672 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 672 :=
  absurd hm (by decide)
private theorem exists_673 (hm : 673 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 673 :=
  absurd hm (by decide)
private theorem exists_674 (hm : 674 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 674 :=
  absurd hm (by decide)
private theorem exists_675 (hm : 675 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 675 :=
  ⟨31, 1319, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (hm : 676 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 676 :=
  absurd hm (by decide)
private theorem exists_677 (hm : 677 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 677 :=
  absurd hm (by decide)
private theorem exists_678 (hm : 678 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 678 :=
  absurd hm (by decide)
private theorem exists_679 (hm : 679 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 679 :=
  absurd hm (by decide)
private theorem exists_680 (hm : 680 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 680 :=
  absurd hm (by decide)
private theorem exists_681 (hm : 681 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 681 :=
  ⟨43, 1319, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (hm : 682 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 682 :=
  absurd hm (by decide)
private theorem exists_683 (hm : 683 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 683 :=
  absurd hm (by decide)
private theorem exists_684 (hm : 684 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 684 :=
  absurd hm (by decide)
private theorem exists_685 (hm : 685 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 685 :=
  absurd hm (by decide)
private theorem exists_686 (hm : 686 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 686 :=
  absurd hm (by decide)
private theorem exists_687 (hm : 687 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 687 :=
  ⟨7, 1367, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (hm : 688 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 688 :=
  absurd hm (by decide)
private theorem exists_689 (hm : 689 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 689 :=
  absurd hm (by decide)
private theorem exists_690 (hm : 690 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 690 :=
  absurd hm (by decide)
private theorem exists_691 (hm : 691 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 691 :=
  absurd hm (by decide)
private theorem exists_692 (hm : 692 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 692 :=
  absurd hm (by decide)
private theorem exists_693 (hm : 693 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 693 :=
  ⟨13, 1373, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (hm : 694 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 694 :=
  absurd hm (by decide)
private theorem exists_695 (hm : 695 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 695 :=
  absurd hm (by decide)
private theorem exists_696 (hm : 696 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 696 :=
  absurd hm (by decide)
private theorem exists_697 (hm : 697 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 697 :=
  absurd hm (by decide)
private theorem exists_698 (hm : 698 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 698 :=
  absurd hm (by decide)
private theorem exists_699 (hm : 699 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 699 :=
  ⟨31, 1367, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (hm : 700 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 700 :=
  absurd hm (by decide)
private theorem exists_701 (hm : 701 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 701 :=
  absurd hm (by decide)
private theorem exists_702 (hm : 702 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 702 :=
  absurd hm (by decide)
private theorem exists_703 (hm : 703 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 703 :=
  absurd hm (by decide)
private theorem exists_704 (hm : 704 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 704 :=
  absurd hm (by decide)
private theorem exists_705 (hm : 705 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 705 :=
  ⟨37, 1373, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (hm : 706 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 706 :=
  absurd hm (by decide)
private theorem exists_707 (hm : 707 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 707 :=
  absurd hm (by decide)
private theorem exists_708 (hm : 708 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 708 :=
  absurd hm (by decide)
private theorem exists_709 (hm : 709 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 709 :=
  absurd hm (by decide)
private theorem exists_710 (hm : 710 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 710 :=
  absurd hm (by decide)
private theorem exists_711 (hm : 711 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 711 :=
  ⟨13, 1409, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (hm : 712 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 712 :=
  absurd hm (by decide)
private theorem exists_713 (hm : 713 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 713 :=
  absurd hm (by decide)
private theorem exists_714 (hm : 714 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 714 :=
  absurd hm (by decide)
private theorem exists_715 (hm : 715 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 715 :=
  absurd hm (by decide)
private theorem exists_716 (hm : 716 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 716 :=
  absurd hm (by decide)
private theorem exists_717 (hm : 717 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 717 :=
  ⟨7, 1427, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (hm : 718 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 718 :=
  absurd hm (by decide)
private theorem exists_719 (hm : 719 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 719 :=
  absurd hm (by decide)
private theorem exists_720 (hm : 720 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 720 :=
  absurd hm (by decide)
private theorem exists_721 (hm : 721 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 721 :=
  absurd hm (by decide)
private theorem exists_722 (hm : 722 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 722 :=
  absurd hm (by decide)
private theorem exists_723 (hm : 723 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 723 :=
  ⟨7, 1439, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (hm : 724 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 724 :=
  absurd hm (by decide)
private theorem exists_725 (hm : 725 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 725 :=
  absurd hm (by decide)
private theorem exists_726 (hm : 726 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 726 :=
  absurd hm (by decide)
private theorem exists_727 (hm : 727 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 727 :=
  absurd hm (by decide)
private theorem exists_728 (hm : 728 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 728 :=
  absurd hm (by decide)
private theorem exists_729 (hm : 729 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 729 :=
  ⟨7, 1451, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (hm : 730 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 730 :=
  absurd hm (by decide)
private theorem exists_731 (hm : 731 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 731 :=
  absurd hm (by decide)
private theorem exists_732 (hm : 732 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 732 :=
  absurd hm (by decide)
private theorem exists_733 (hm : 733 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 733 :=
  absurd hm (by decide)
private theorem exists_734 (hm : 734 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 734 :=
  absurd hm (by decide)
private theorem exists_735 (hm : 735 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 735 :=
  ⟨19, 1451, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (hm : 736 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 736 :=
  absurd hm (by decide)
private theorem exists_737 (hm : 737 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 737 :=
  absurd hm (by decide)
private theorem exists_738 (hm : 738 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 738 :=
  absurd hm (by decide)
private theorem exists_739 (hm : 739 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 739 :=
  absurd hm (by decide)
private theorem exists_740 (hm : 740 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 740 :=
  absurd hm (by decide)
private theorem exists_741 (hm : 741 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 741 :=
  ⟨31, 1451, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (hm : 742 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 742 :=
  absurd hm (by decide)
private theorem exists_743 (hm : 743 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 743 :=
  absurd hm (by decide)
private theorem exists_744 (hm : 744 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 744 :=
  absurd hm (by decide)
private theorem exists_745 (hm : 745 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 745 :=
  absurd hm (by decide)
private theorem exists_746 (hm : 746 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 746 :=
  absurd hm (by decide)
private theorem exists_747 (hm : 747 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 747 :=
  ⟨7, 1487, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (hm : 748 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 748 :=
  absurd hm (by decide)
private theorem exists_749 (hm : 749 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 749 :=
  absurd hm (by decide)
private theorem exists_750 (hm : 750 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 750 :=
  absurd hm (by decide)
private theorem exists_751 (hm : 751 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 751 :=
  absurd hm (by decide)
private theorem exists_752 (hm : 752 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 752 :=
  absurd hm (by decide)
private theorem exists_753 (hm : 753 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 753 :=
  ⟨7, 1499, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (hm : 754 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 754 :=
  absurd hm (by decide)
private theorem exists_755 (hm : 755 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 755 :=
  absurd hm (by decide)
private theorem exists_756 (hm : 756 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 756 :=
  absurd hm (by decide)
private theorem exists_757 (hm : 757 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 757 :=
  absurd hm (by decide)
private theorem exists_758 (hm : 758 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 758 :=
  absurd hm (by decide)

private theorem block_609_633 (k : ℕ) (hlo : 609 ≤ k) (hhi : k ≤ 633) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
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
private theorem block_634_658 (k : ℕ) (hlo : 634 ≤ k) (hhi : k ≤ 658) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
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
private theorem block_659_683 (k : ℕ) (hlo : 659 ≤ k) (hhi : k ≤ 683) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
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
private theorem block_684_708 (k : ℕ) (hlo : 684 ≤ k) (hhi : k ≤ 708) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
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
private theorem block_709_733 (k : ℕ) (hlo : 709 ≤ k) (hhi : k ≤ 733) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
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
private theorem block_734_758 (k : ℕ) (hlo : 734 ≤ k) (hhi : k ≤ 758) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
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

private theorem of_range (k : ℕ) (hlo : 609 ≤ k) (hN : k ≤ 758) (h0 : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  rcases Nat.lt_or_ge k 634 with h634 | h634
  · exact block_609_633 k hlo (Nat.lt_succ_iff.mp h634) h0
  rcases Nat.lt_or_ge k 659 with h659 | h659
  · exact block_634_658 k h634 (Nat.lt_succ_iff.mp h659) h0
  rcases Nat.lt_or_ge k 684 with h684 | h684
  · exact block_659_683 k h659 (Nat.lt_succ_iff.mp h684) h0
  rcases Nat.lt_or_ge k 709 with h709 | h709
  · exact block_684_708 k h684 (Nat.lt_succ_iff.mp h709) h0
  rcases Nat.lt_or_ge k 734 with h734 | h734
  · exact block_709_733 k h709 (Nat.lt_succ_iff.mp h734) h0
  exact block_734_758 k h734 hN h0

def H1 : Prop := ∀ k : ℕ, 608 < k → k ≤ 758 → k % 6 = 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k

def H2 : Prop := ∀ k : ℕ, 758 < k → k % 6 = 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 609 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 758
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
