import OMAReductions.R_oeis_a220272_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a220272.R2.H2.R1.H2.R1.H2.R1 at n = 752 (cases in [603, 752]). -/

namespace OMA.R_oeis_a220272_R2_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_603 (hm : 603 % 3 ≠ 0) (hq : ¬ (2 * 603 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 603 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_604 (hm : 604 % 3 ≠ 0) (hq : ¬ (2 * 604 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 604 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 600, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_605 (hm : 605 % 3 ≠ 0) (hq : ¬ (2 * 605 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 605 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 569, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_606 (hm : 606 % 3 ≠ 0) (hq : ¬ (2 * 606 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 606 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_607 (hm : 607 % 3 ≠ 0) (hq : ¬ (2 * 607 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 607 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 603, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_608 (hm : 608 % 3 ≠ 0) (hq : ¬ (2 * 608 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 608 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_609 (hm : 609 % 3 ≠ 0) (hq : ¬ (2 * 609 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 609 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_610 (hm : 610 % 3 ≠ 0) (hq : ¬ (2 * 610 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 610 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_611 (hm : 611 % 3 ≠ 0) (hq : ¬ (2 * 611 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 611 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 595, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_612 (hm : 612 % 3 ≠ 0) (hq : ¬ (2 * 612 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 612 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_613 (hm : 613 % 3 ≠ 0) (hq : ¬ (2 * 613 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 613 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_614 (hm : 614 % 3 ≠ 0) (hq : ¬ (2 * 614 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 614 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 598, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_615 (hm : 615 % 3 ≠ 0) (hq : ¬ (2 * 615 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 615 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_616 (hm : 616 % 3 ≠ 0) (hq : ¬ (2 * 616 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 616 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_617 (hm : 617 % 3 ≠ 0) (hq : ¬ (2 * 617 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 617 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_618 (hm : 618 % 3 ≠ 0) (hq : ¬ (2 * 618 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 618 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_619 (hm : 619 % 3 ≠ 0) (hq : ¬ (2 * 619 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 619 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 615, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_620 (hm : 620 % 3 ≠ 0) (hq : ¬ (2 * 620 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 620 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_621 (hm : 621 % 3 ≠ 0) (hq : ¬ (2 * 621 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 621 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_622 (hm : 622 % 3 ≠ 0) (hq : ¬ (2 * 622 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 622 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 613, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_623 (hm : 623 % 3 ≠ 0) (hq : ¬ (2 * 623 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 623 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 587, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_624 (hm : 624 % 3 ≠ 0) (hq : ¬ (2 * 624 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 624 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_625 (hm : 625 % 3 ≠ 0) (hq : ¬ (2 * 625 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 625 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 609, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_626 (hm : 626 % 3 ≠ 0) (hq : ¬ (2 * 626 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 626 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_627 (hm : 627 % 3 ≠ 0) (hq : ¬ (2 * 627 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 627 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_628 (hm : 628 % 3 ≠ 0) (hq : ¬ (2 * 628 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 628 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 603, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_629 (hm : 629 % 3 ≠ 0) (hq : ¬ (2 * 629 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 629 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 620, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_630 (hm : 630 % 3 ≠ 0) (hq : ¬ (2 * 630 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 630 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_631 (hm : 631 % 3 ≠ 0) (hq : ¬ (2 * 631 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 631 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_632 (hm : 632 % 3 ≠ 0) (hq : ¬ (2 * 632 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 632 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 596, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_633 (hm : 633 % 3 ≠ 0) (hq : ¬ (2 * 633 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 633 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_634 (hm : 634 % 3 ≠ 0) (hq : ¬ (2 * 634 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 634 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 618, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_635 (hm : 635 % 3 ≠ 0) (hq : ¬ (2 * 635 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 635 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 619, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_636 (hm : 636 % 3 ≠ 0) (hq : ¬ (2 * 636 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 636 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_637 (hm : 637 % 3 ≠ 0) (hq : ¬ (2 * 637 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 637 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 633, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_638 (hm : 638 % 3 ≠ 0) (hq : ¬ (2 * 638 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 638 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨21, 197, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_639 (hm : 639 % 3 ≠ 0) (hq : ¬ (2 * 639 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 639 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_640 (hm : 640 % 3 ≠ 0) (hq : ¬ (2 * 640 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 640 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_641 (hm : 641 % 3 ≠ 0) (hq : ¬ (2 * 641 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 641 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_642 (hm : 642 % 3 ≠ 0) (hq : ¬ (2 * 642 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 642 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_643 (hm : 643 % 3 ≠ 0) (hq : ¬ (2 * 643 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 643 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_644 (hm : 644 % 3 ≠ 0) (hq : ¬ (2 * 644 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 644 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 628, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_645 (hm : 645 % 3 ≠ 0) (hq : ¬ (2 * 645 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 645 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_646 (hm : 646 % 3 ≠ 0) (hq : ¬ (2 * 646 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 646 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_647 (hm : 647 % 3 ≠ 0) (hq : ¬ (2 * 647 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 647 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_648 (hm : 648 % 3 ≠ 0) (hq : ¬ (2 * 648 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 648 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_649 (hm : 649 % 3 ≠ 0) (hq : ¬ (2 * 649 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 649 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 645, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_650 (hm : 650 % 3 ≠ 0) (hq : ¬ (2 * 650 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 650 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_651 (hm : 651 % 3 ≠ 0) (hq : ¬ (2 * 651 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 651 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_652 (hm : 652 % 3 ≠ 0) (hq : ¬ (2 * 652 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 652 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_653 (hm : 653 % 3 ≠ 0) (hq : ¬ (2 * 653 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 653 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_654 (hm : 654 % 3 ≠ 0) (hq : ¬ (2 * 654 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 654 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_655 (hm : 655 % 3 ≠ 0) (hq : ¬ (2 * 655 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 655 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_656 (hm : 656 % 3 ≠ 0) (hq : ¬ (2 * 656 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 656 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 647, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_657 (hm : 657 % 3 ≠ 0) (hq : ¬ (2 * 657 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 657 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_658 (hm : 658 % 3 ≠ 0) (hq : ¬ (2 * 658 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 658 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 633, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_659 (hm : 659 % 3 ≠ 0) (hq : ¬ (2 * 659 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 659 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 610, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_660 (hm : 660 % 3 ≠ 0) (hq : ¬ (2 * 660 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 660 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_661 (hm : 661 % 3 ≠ 0) (hq : ¬ (2 * 661 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 661 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_662 (hm : 662 % 3 ≠ 0) (hq : ¬ (2 * 662 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 662 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_663 (hm : 663 % 3 ≠ 0) (hq : ¬ (2 * 663 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 663 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_664 (hm : 664 % 3 ≠ 0) (hq : ¬ (2 * 664 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 664 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 655, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_665 (hm : 665 % 3 ≠ 0) (hq : ¬ (2 * 665 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 665 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_666 (hm : 666 % 3 ≠ 0) (hq : ¬ (2 * 666 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 666 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_667 (hm : 667 % 3 ≠ 0) (hq : ¬ (2 * 667 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 667 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 658, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_668 (hm : 668 % 3 ≠ 0) (hq : ¬ (2 * 668 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 668 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 632, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_669 (hm : 669 % 3 ≠ 0) (hq : ¬ (2 * 669 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 669 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_670 (hm : 670 % 3 ≠ 0) (hq : ¬ (2 * 670 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 670 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 666, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_671 (hm : 671 % 3 ≠ 0) (hq : ¬ (2 * 671 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 671 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 622, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_672 (hm : 672 % 3 ≠ 0) (hq : ¬ (2 * 672 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 672 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_673 (hm : 673 % 3 ≠ 0) (hq : ¬ (2 * 673 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 673 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 637, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_674 (hm : 674 % 3 ≠ 0) (hq : ¬ (2 * 674 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 674 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 665, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_675 (hm : 675 % 3 ≠ 0) (hq : ¬ (2 * 675 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 675 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_676 (hm : 676 % 3 ≠ 0) (hq : ¬ (2 * 676 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 676 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 672, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_677 (hm : 677 % 3 ≠ 0) (hq : ¬ (2 * 677 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 677 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 668, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_678 (hm : 678 % 3 ≠ 0) (hq : ¬ (2 * 678 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 678 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_679 (hm : 679 % 3 ≠ 0) (hq : ¬ (2 * 679 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 679 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 675, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_680 (hm : 680 % 3 ≠ 0) (hq : ¬ (2 * 680 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 680 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 644, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_681 (hm : 681 % 3 ≠ 0) (hq : ¬ (2 * 681 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 681 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_682 (hm : 682 % 3 ≠ 0) (hq : ¬ (2 * 682 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 682 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_683 (hm : 683 % 3 ≠ 0) (hq : ¬ (2 * 683 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 683 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨18, 359, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_684 (hm : 684 % 3 ≠ 0) (hq : ¬ (2 * 684 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 684 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_685 (hm : 685 % 3 ≠ 0) (hq : ¬ (2 * 685 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 685 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_686 (hm : 686 % 3 ≠ 0) (hq : ¬ (2 * 686 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 686 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 605, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_687 (hm : 687 % 3 ≠ 0) (hq : ¬ (2 * 687 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 687 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_688 (hm : 688 % 3 ≠ 0) (hq : ¬ (2 * 688 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 688 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_689 (hm : 689 % 3 ≠ 0) (hq : ¬ (2 * 689 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 689 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 680, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_690 (hm : 690 % 3 ≠ 0) (hq : ¬ (2 * 690 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 690 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_691 (hm : 691 % 3 ≠ 0) (hq : ¬ (2 * 691 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 691 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 682, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_692 (hm : 692 % 3 ≠ 0) (hq : ¬ (2 * 692 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 692 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_693 (hm : 693 % 3 ≠ 0) (hq : ¬ (2 * 693 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 693 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_694 (hm : 694 % 3 ≠ 0) (hq : ¬ (2 * 694 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 694 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 669, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_695 (hm : 695 % 3 ≠ 0) (hq : ¬ (2 * 695 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 695 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 679, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_696 (hm : 696 % 3 ≠ 0) (hq : ¬ (2 * 696 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 696 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_697 (hm : 697 % 3 ≠ 0) (hq : ¬ (2 * 697 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 697 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 688, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_698 (hm : 698 % 3 ≠ 0) (hq : ¬ (2 * 698 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 698 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 689, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_699 (hm : 699 % 3 ≠ 0) (hq : ¬ (2 * 699 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 699 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_700 (hm : 700 % 3 ≠ 0) (hq : ¬ (2 * 700 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 700 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 684, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_701 (hm : 701 % 3 ≠ 0) (hq : ¬ (2 * 701 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 701 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_702 (hm : 702 % 3 ≠ 0) (hq : ¬ (2 * 702 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 702 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_703 (hm : 703 % 3 ≠ 0) (hq : ¬ (2 * 703 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 703 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 678, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_704 (hm : 704 % 3 ≠ 0) (hq : ¬ (2 * 704 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 704 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 688, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_705 (hm : 705 % 3 ≠ 0) (hq : ¬ (2 * 705 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 705 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_706 (hm : 706 % 3 ≠ 0) (hq : ¬ (2 * 706 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 706 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_707 (hm : 707 % 3 ≠ 0) (hq : ¬ (2 * 707 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 707 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 691, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_708 (hm : 708 % 3 ≠ 0) (hq : ¬ (2 * 708 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 708 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_709 (hm : 709 % 3 ≠ 0) (hq : ¬ (2 * 709 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 709 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 705, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_710 (hm : 710 % 3 ≠ 0) (hq : ¬ (2 * 710 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 710 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 674, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_711 (hm : 711 % 3 ≠ 0) (hq : ¬ (2 * 711 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 711 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_712 (hm : 712 % 3 ≠ 0) (hq : ¬ (2 * 712 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 712 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 703, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_713 (hm : 713 % 3 ≠ 0) (hq : ¬ (2 * 713 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 713 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_714 (hm : 714 % 3 ≠ 0) (hq : ¬ (2 * 714 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 714 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_715 (hm : 715 % 3 ≠ 0) (hq : ¬ (2 * 715 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 715 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_716 (hm : 716 % 3 ≠ 0) (hq : ¬ (2 * 716 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 716 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_717 (hm : 717 % 3 ≠ 0) (hq : ¬ (2 * 717 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 717 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_718 (hm : 718 % 3 ≠ 0) (hq : ¬ (2 * 718 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 718 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_719 (hm : 719 % 3 ≠ 0) (hq : ¬ (2 * 719 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 719 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 710, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_720 (hm : 720 % 3 ≠ 0) (hq : ¬ (2 * 720 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 720 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_721 (hm : 721 % 3 ≠ 0) (hq : ¬ (2 * 721 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 721 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_722 (hm : 722 % 3 ≠ 0) (hq : ¬ (2 * 722 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 722 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 706, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_723 (hm : 723 % 3 ≠ 0) (hq : ¬ (2 * 723 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 723 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_724 (hm : 724 % 3 ≠ 0) (hq : ¬ (2 * 724 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 724 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 720, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_725 (hm : 725 % 3 ≠ 0) (hq : ¬ (2 * 725 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 725 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_726 (hm : 726 % 3 ≠ 0) (hq : ¬ (2 * 726 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 726 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_727 (hm : 727 % 3 ≠ 0) (hq : ¬ (2 * 727 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 727 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_728 (hm : 728 % 3 ≠ 0) (hq : ¬ (2 * 728 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 728 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_729 (hm : 729 % 3 ≠ 0) (hq : ¬ (2 * 729 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 729 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_730 (hm : 730 % 3 ≠ 0) (hq : ¬ (2 * 730 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 730 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 726, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_731 (hm : 731 % 3 ≠ 0) (hq : ¬ (2 * 731 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 731 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_732 (hm : 732 % 3 ≠ 0) (hq : ¬ (2 * 732 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 732 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_733 (hm : 733 % 3 ≠ 0) (hq : ¬ (2 * 733 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 733 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 708, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_734 (hm : 734 % 3 ≠ 0) (hq : ¬ (2 * 734 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 734 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 725, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_735 (hm : 735 % 3 ≠ 0) (hq : ¬ (2 * 735 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 735 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_736 (hm : 736 % 3 ≠ 0) (hq : ¬ (2 * 736 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 736 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 732, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_737 (hm : 737 % 3 ≠ 0) (hq : ¬ (2 * 737 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 737 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_738 (hm : 738 % 3 ≠ 0) (hq : ¬ (2 * 738 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 738 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_739 (hm : 739 % 3 ≠ 0) (hq : ¬ (2 * 739 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 739 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 735, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_740 (hm : 740 % 3 ≠ 0) (hq : ¬ (2 * 740 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 740 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 724, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_741 (hm : 741 % 3 ≠ 0) (hq : ¬ (2 * 741 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 741 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_742 (hm : 742 % 3 ≠ 0) (hq : ¬ (2 * 742 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 742 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_743 (hm : 743 % 3 ≠ 0) (hq : ¬ (2 * 743 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 743 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_744 (hm : 744 % 3 ≠ 0) (hq : ¬ (2 * 744 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 744 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_745 (hm : 745 % 3 ≠ 0) (hq : ¬ (2 * 745 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 745 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_746 (hm : 746 % 3 ≠ 0) (hq : ¬ (2 * 746 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 746 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_747 (hm : 747 % 3 ≠ 0) (hq : ¬ (2 * 747 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 747 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_748 (hm : 748 % 3 ≠ 0) (hq : ¬ (2 * 748 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 748 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_749 (hm : 749 % 3 ≠ 0) (hq : ¬ (2 * 749 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 749 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨10, 649, by norm_num, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_750 (hm : 750 % 3 ≠ 0) (hq : ¬ (2 * 750 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 750 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_751 (hm : 751 % 3 ≠ 0) (hq : ¬ (2 * 751 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 751 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by set_option maxRecDepth 100000 in decide)
private theorem exists_752 (hm : 752 % 3 ≠ 0) (hq : ¬ (2 * 752 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 752 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 743, by norm_num, by norm_num, by norm_num, (by norm_num)⟩

private theorem block_603_627 (n : ℕ) (hlo : 603 ≤ n) (hhi : n ≤ 627) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_603 h0 h1
  · exact exists_604 h0 h1
  · exact exists_605 h0 h1
  · exact exists_606 h0 h1
  · exact exists_607 h0 h1
  · exact exists_608 h0 h1
  · exact exists_609 h0 h1
  · exact exists_610 h0 h1
  · exact exists_611 h0 h1
  · exact exists_612 h0 h1
  · exact exists_613 h0 h1
  · exact exists_614 h0 h1
  · exact exists_615 h0 h1
  · exact exists_616 h0 h1
  · exact exists_617 h0 h1
  · exact exists_618 h0 h1
  · exact exists_619 h0 h1
  · exact exists_620 h0 h1
  · exact exists_621 h0 h1
  · exact exists_622 h0 h1
  · exact exists_623 h0 h1
  · exact exists_624 h0 h1
  · exact exists_625 h0 h1
  · exact exists_626 h0 h1
  · exact exists_627 h0 h1
private theorem block_628_652 (n : ℕ) (hlo : 628 ≤ n) (hhi : n ≤ 652) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_628 h0 h1
  · exact exists_629 h0 h1
  · exact exists_630 h0 h1
  · exact exists_631 h0 h1
  · exact exists_632 h0 h1
  · exact exists_633 h0 h1
  · exact exists_634 h0 h1
  · exact exists_635 h0 h1
  · exact exists_636 h0 h1
  · exact exists_637 h0 h1
  · exact exists_638 h0 h1
  · exact exists_639 h0 h1
  · exact exists_640 h0 h1
  · exact exists_641 h0 h1
  · exact exists_642 h0 h1
  · exact exists_643 h0 h1
  · exact exists_644 h0 h1
  · exact exists_645 h0 h1
  · exact exists_646 h0 h1
  · exact exists_647 h0 h1
  · exact exists_648 h0 h1
  · exact exists_649 h0 h1
  · exact exists_650 h0 h1
  · exact exists_651 h0 h1
  · exact exists_652 h0 h1
private theorem block_653_677 (n : ℕ) (hlo : 653 ≤ n) (hhi : n ≤ 677) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_653 h0 h1
  · exact exists_654 h0 h1
  · exact exists_655 h0 h1
  · exact exists_656 h0 h1
  · exact exists_657 h0 h1
  · exact exists_658 h0 h1
  · exact exists_659 h0 h1
  · exact exists_660 h0 h1
  · exact exists_661 h0 h1
  · exact exists_662 h0 h1
  · exact exists_663 h0 h1
  · exact exists_664 h0 h1
  · exact exists_665 h0 h1
  · exact exists_666 h0 h1
  · exact exists_667 h0 h1
  · exact exists_668 h0 h1
  · exact exists_669 h0 h1
  · exact exists_670 h0 h1
  · exact exists_671 h0 h1
  · exact exists_672 h0 h1
  · exact exists_673 h0 h1
  · exact exists_674 h0 h1
  · exact exists_675 h0 h1
  · exact exists_676 h0 h1
  · exact exists_677 h0 h1
private theorem block_678_702 (n : ℕ) (hlo : 678 ≤ n) (hhi : n ≤ 702) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_678 h0 h1
  · exact exists_679 h0 h1
  · exact exists_680 h0 h1
  · exact exists_681 h0 h1
  · exact exists_682 h0 h1
  · exact exists_683 h0 h1
  · exact exists_684 h0 h1
  · exact exists_685 h0 h1
  · exact exists_686 h0 h1
  · exact exists_687 h0 h1
  · exact exists_688 h0 h1
  · exact exists_689 h0 h1
  · exact exists_690 h0 h1
  · exact exists_691 h0 h1
  · exact exists_692 h0 h1
  · exact exists_693 h0 h1
  · exact exists_694 h0 h1
  · exact exists_695 h0 h1
  · exact exists_696 h0 h1
  · exact exists_697 h0 h1
  · exact exists_698 h0 h1
  · exact exists_699 h0 h1
  · exact exists_700 h0 h1
  · exact exists_701 h0 h1
  · exact exists_702 h0 h1
private theorem block_703_727 (n : ℕ) (hlo : 703 ≤ n) (hhi : n ≤ 727) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_703 h0 h1
  · exact exists_704 h0 h1
  · exact exists_705 h0 h1
  · exact exists_706 h0 h1
  · exact exists_707 h0 h1
  · exact exists_708 h0 h1
  · exact exists_709 h0 h1
  · exact exists_710 h0 h1
  · exact exists_711 h0 h1
  · exact exists_712 h0 h1
  · exact exists_713 h0 h1
  · exact exists_714 h0 h1
  · exact exists_715 h0 h1
  · exact exists_716 h0 h1
  · exact exists_717 h0 h1
  · exact exists_718 h0 h1
  · exact exists_719 h0 h1
  · exact exists_720 h0 h1
  · exact exists_721 h0 h1
  · exact exists_722 h0 h1
  · exact exists_723 h0 h1
  · exact exists_724 h0 h1
  · exact exists_725 h0 h1
  · exact exists_726 h0 h1
  · exact exists_727 h0 h1
private theorem block_728_752 (n : ℕ) (hlo : 728 ≤ n) (hhi : n ≤ 752) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_728 h0 h1
  · exact exists_729 h0 h1
  · exact exists_730 h0 h1
  · exact exists_731 h0 h1
  · exact exists_732 h0 h1
  · exact exists_733 h0 h1
  · exact exists_734 h0 h1
  · exact exists_735 h0 h1
  · exact exists_736 h0 h1
  · exact exists_737 h0 h1
  · exact exists_738 h0 h1
  · exact exists_739 h0 h1
  · exact exists_740 h0 h1
  · exact exists_741 h0 h1
  · exact exists_742 h0 h1
  · exact exists_743 h0 h1
  · exact exists_744 h0 h1
  · exact exists_745 h0 h1
  · exact exists_746 h0 h1
  · exact exists_747 h0 h1
  · exact exists_748 h0 h1
  · exact exists_749 h0 h1
  · exact exists_750 h0 h1
  · exact exists_751 h0 h1
  · exact exists_752 h0 h1

private theorem of_range (n : ℕ) (hlo : 603 ≤ n) (hN : n ≤ 752) (h0 : n % 3 ≠ 0) (h1 : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  rcases Nat.lt_or_ge n 628 with h628 | h628
  · exact block_603_627 n hlo (Nat.lt_succ_iff.mp h628) h0 h1
  rcases Nat.lt_or_ge n 653 with h653 | h653
  · exact block_628_652 n h628 (Nat.lt_succ_iff.mp h653) h0 h1
  rcases Nat.lt_or_ge n 678 with h678 | h678
  · exact block_653_677 n h653 (Nat.lt_succ_iff.mp h678) h0 h1
  rcases Nat.lt_or_ge n 703 with h703 | h703
  · exact block_678_702 n h678 (Nat.lt_succ_iff.mp h703) h0 h1
  rcases Nat.lt_or_ge n 728 with h728 | h728
  · exact block_703_727 n h703 (Nat.lt_succ_iff.mp h728) h0 h1
  exact block_728_752 n h728 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 602 < n → n ≤ 752 → n % 3 ≠ 0 → ¬ (2 * n - 3).Prime → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

def H2 : Prop := ∀ n : ℕ, 752 < n → n % 3 ≠ 0 → ¬ (2 * n - 3).Prime → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 603 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a220272_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 752
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a220272_R2_H2_R1_H2_R1_H2_R1_H2_R1
