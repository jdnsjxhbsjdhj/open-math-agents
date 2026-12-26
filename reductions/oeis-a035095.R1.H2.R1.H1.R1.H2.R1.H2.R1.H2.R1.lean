import OMAReductions.R_oeis_a035095_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a035095.R1.H2.R1.H1.R1.H2.R1.H2.R1 at q = 754 (cases in [605, 754]). -/

namespace OMA.R_oeis_a035095_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_605 (hp : Nat.Prime 605) (hm : 605 % 3 = 1) (hx : ¬ (4*605+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 605 ∧ (k*605+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_606 (hp : Nat.Prime 606) (hm : 606 % 3 = 1) (hx : ¬ (4*606+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 606 ∧ (k*606+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_607 (hp : Nat.Prime 607) (hm : 607 % 3 = 1) (hx : ¬ (4*607+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 607 ∧ (k*607+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_608 (hp : Nat.Prime 608) (hm : 608 % 3 = 1) (hx : ¬ (4*608+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 608 ∧ (k*608+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_609 (hp : Nat.Prime 609) (hm : 609 % 3 = 1) (hx : ¬ (4*609+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 609 ∧ (k*609+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_610 (hp : Nat.Prime 610) (hm : 610 % 3 = 1) (hx : ¬ (4*610+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 610 ∧ (k*610+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_611 (hp : Nat.Prime 611) (hm : 611 % 3 = 1) (hx : ¬ (4*611+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 611 ∧ (k*611+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_612 (hp : Nat.Prime 612) (hm : 612 % 3 = 1) (hx : ¬ (4*612+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 612 ∧ (k*612+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_613 (hp : Nat.Prime 613) (hm : 613 % 3 = 1) (hx : ¬ (4*613+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 613 ∧ (k*613+1).Prime :=
  ⟨10, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_614 (hp : Nat.Prime 614) (hm : 614 % 3 = 1) (hx : ¬ (4*614+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 614 ∧ (k*614+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_615 (hp : Nat.Prime 615) (hm : 615 % 3 = 1) (hx : ¬ (4*615+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 615 ∧ (k*615+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_616 (hp : Nat.Prime 616) (hm : 616 % 3 = 1) (hx : ¬ (4*616+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 616 ∧ (k*616+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_617 (hp : Nat.Prime 617) (hm : 617 % 3 = 1) (hx : ¬ (4*617+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 617 ∧ (k*617+1).Prime :=
  absurd hm (by decide)
private theorem exists_618 (hp : Nat.Prime 618) (hm : 618 % 3 = 1) (hx : ¬ (4*618+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 618 ∧ (k*618+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_619 (hp : Nat.Prime 619) (hm : 619 % 3 = 1) (hx : ¬ (4*619+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 619 ∧ (k*619+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_620 (hp : Nat.Prime 620) (hm : 620 % 3 = 1) (hx : ¬ (4*620+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 620 ∧ (k*620+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_621 (hp : Nat.Prime 621) (hm : 621 % 3 = 1) (hx : ¬ (4*621+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 621 ∧ (k*621+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_622 (hp : Nat.Prime 622) (hm : 622 % 3 = 1) (hx : ¬ (4*622+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 622 ∧ (k*622+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_623 (hp : Nat.Prime 623) (hm : 623 % 3 = 1) (hx : ¬ (4*623+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 623 ∧ (k*623+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_624 (hp : Nat.Prime 624) (hm : 624 % 3 = 1) (hx : ¬ (4*624+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 624 ∧ (k*624+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_625 (hp : Nat.Prime 625) (hm : 625 % 3 = 1) (hx : ¬ (4*625+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 625 ∧ (k*625+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_626 (hp : Nat.Prime 626) (hm : 626 % 3 = 1) (hx : ¬ (4*626+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 626 ∧ (k*626+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_627 (hp : Nat.Prime 627) (hm : 627 % 3 = 1) (hx : ¬ (4*627+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 627 ∧ (k*627+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_628 (hp : Nat.Prime 628) (hm : 628 % 3 = 1) (hx : ¬ (4*628+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 628 ∧ (k*628+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_629 (hp : Nat.Prime 629) (hm : 629 % 3 = 1) (hx : ¬ (4*629+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 629 ∧ (k*629+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_630 (hp : Nat.Prime 630) (hm : 630 % 3 = 1) (hx : ¬ (4*630+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 630 ∧ (k*630+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_631 (hp : Nat.Prime 631) (hm : 631 % 3 = 1) (hx : ¬ (4*631+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 631 ∧ (k*631+1).Prime :=
  ⟨10, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_632 (hp : Nat.Prime 632) (hm : 632 % 3 = 1) (hx : ¬ (4*632+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 632 ∧ (k*632+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_633 (hp : Nat.Prime 633) (hm : 633 % 3 = 1) (hx : ¬ (4*633+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 633 ∧ (k*633+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_634 (hp : Nat.Prime 634) (hm : 634 % 3 = 1) (hx : ¬ (4*634+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 634 ∧ (k*634+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_635 (hp : Nat.Prime 635) (hm : 635 % 3 = 1) (hx : ¬ (4*635+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 635 ∧ (k*635+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_636 (hp : Nat.Prime 636) (hm : 636 % 3 = 1) (hx : ¬ (4*636+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 636 ∧ (k*636+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_637 (hp : Nat.Prime 637) (hm : 637 % 3 = 1) (hx : ¬ (4*637+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 637 ∧ (k*637+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_638 (hp : Nat.Prime 638) (hm : 638 % 3 = 1) (hx : ¬ (4*638+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 638 ∧ (k*638+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_639 (hp : Nat.Prime 639) (hm : 639 % 3 = 1) (hx : ¬ (4*639+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 639 ∧ (k*639+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_640 (hp : Nat.Prime 640) (hm : 640 % 3 = 1) (hx : ¬ (4*640+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 640 ∧ (k*640+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_641 (hp : Nat.Prime 641) (hm : 641 % 3 = 1) (hx : ¬ (4*641+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 641 ∧ (k*641+1).Prime :=
  absurd hm (by decide)
private theorem exists_642 (hp : Nat.Prime 642) (hm : 642 % 3 = 1) (hx : ¬ (4*642+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 642 ∧ (k*642+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_643 (hp : Nat.Prime 643) (hm : 643 % 3 = 1) (hx : ¬ (4*643+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 643 ∧ (k*643+1).Prime :=
  ⟨12, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_644 (hp : Nat.Prime 644) (hm : 644 % 3 = 1) (hx : ¬ (4*644+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 644 ∧ (k*644+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_645 (hp : Nat.Prime 645) (hm : 645 % 3 = 1) (hx : ¬ (4*645+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 645 ∧ (k*645+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_646 (hp : Nat.Prime 646) (hm : 646 % 3 = 1) (hx : ¬ (4*646+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 646 ∧ (k*646+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_647 (hp : Nat.Prime 647) (hm : 647 % 3 = 1) (hx : ¬ (4*647+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 647 ∧ (k*647+1).Prime :=
  absurd hm (by decide)
private theorem exists_648 (hp : Nat.Prime 648) (hm : 648 % 3 = 1) (hx : ¬ (4*648+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 648 ∧ (k*648+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_649 (hp : Nat.Prime 649) (hm : 649 % 3 = 1) (hx : ¬ (4*649+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 649 ∧ (k*649+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_650 (hp : Nat.Prime 650) (hm : 650 % 3 = 1) (hx : ¬ (4*650+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 650 ∧ (k*650+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_651 (hp : Nat.Prime 651) (hm : 651 % 3 = 1) (hx : ¬ (4*651+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 651 ∧ (k*651+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_652 (hp : Nat.Prime 652) (hm : 652 % 3 = 1) (hx : ¬ (4*652+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 652 ∧ (k*652+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_653 (hp : Nat.Prime 653) (hm : 653 % 3 = 1) (hx : ¬ (4*653+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 653 ∧ (k*653+1).Prime :=
  absurd hm (by decide)
private theorem exists_654 (hp : Nat.Prime 654) (hm : 654 % 3 = 1) (hx : ¬ (4*654+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 654 ∧ (k*654+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_655 (hp : Nat.Prime 655) (hm : 655 % 3 = 1) (hx : ¬ (4*655+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 655 ∧ (k*655+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_656 (hp : Nat.Prime 656) (hm : 656 % 3 = 1) (hx : ¬ (4*656+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 656 ∧ (k*656+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_657 (hp : Nat.Prime 657) (hm : 657 % 3 = 1) (hx : ¬ (4*657+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 657 ∧ (k*657+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_658 (hp : Nat.Prime 658) (hm : 658 % 3 = 1) (hx : ¬ (4*658+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 658 ∧ (k*658+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_659 (hp : Nat.Prime 659) (hm : 659 % 3 = 1) (hx : ¬ (4*659+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 659 ∧ (k*659+1).Prime :=
  absurd hm (by decide)
private theorem exists_660 (hp : Nat.Prime 660) (hm : 660 % 3 = 1) (hx : ¬ (4*660+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 660 ∧ (k*660+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_661 (hp : Nat.Prime 661) (hm : 661 % 3 = 1) (hx : ¬ (4*661+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 661 ∧ (k*661+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_662 (hp : Nat.Prime 662) (hm : 662 % 3 = 1) (hx : ¬ (4*662+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 662 ∧ (k*662+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_663 (hp : Nat.Prime 663) (hm : 663 % 3 = 1) (hx : ¬ (4*663+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 663 ∧ (k*663+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_664 (hp : Nat.Prime 664) (hm : 664 % 3 = 1) (hx : ¬ (4*664+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 664 ∧ (k*664+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_665 (hp : Nat.Prime 665) (hm : 665 % 3 = 1) (hx : ¬ (4*665+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 665 ∧ (k*665+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_666 (hp : Nat.Prime 666) (hm : 666 % 3 = 1) (hx : ¬ (4*666+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 666 ∧ (k*666+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_667 (hp : Nat.Prime 667) (hm : 667 % 3 = 1) (hx : ¬ (4*667+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 667 ∧ (k*667+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_668 (hp : Nat.Prime 668) (hm : 668 % 3 = 1) (hx : ¬ (4*668+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 668 ∧ (k*668+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_669 (hp : Nat.Prime 669) (hm : 669 % 3 = 1) (hx : ¬ (4*669+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 669 ∧ (k*669+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_670 (hp : Nat.Prime 670) (hm : 670 % 3 = 1) (hx : ¬ (4*670+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 670 ∧ (k*670+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_671 (hp : Nat.Prime 671) (hm : 671 % 3 = 1) (hx : ¬ (4*671+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 671 ∧ (k*671+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_672 (hp : Nat.Prime 672) (hm : 672 % 3 = 1) (hx : ¬ (4*672+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 672 ∧ (k*672+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_673 (hp : Nat.Prime 673) (hm : 673 % 3 = 1) (hx : ¬ (4*673+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 673 ∧ (k*673+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_674 (hp : Nat.Prime 674) (hm : 674 % 3 = 1) (hx : ¬ (4*674+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 674 ∧ (k*674+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_675 (hp : Nat.Prime 675) (hm : 675 % 3 = 1) (hx : ¬ (4*675+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 675 ∧ (k*675+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_676 (hp : Nat.Prime 676) (hm : 676 % 3 = 1) (hx : ¬ (4*676+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 676 ∧ (k*676+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_677 (hp : Nat.Prime 677) (hm : 677 % 3 = 1) (hx : ¬ (4*677+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 677 ∧ (k*677+1).Prime :=
  absurd hm (by decide)
private theorem exists_678 (hp : Nat.Prime 678) (hm : 678 % 3 = 1) (hx : ¬ (4*678+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 678 ∧ (k*678+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_679 (hp : Nat.Prime 679) (hm : 679 % 3 = 1) (hx : ¬ (4*679+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 679 ∧ (k*679+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_680 (hp : Nat.Prime 680) (hm : 680 % 3 = 1) (hx : ¬ (4*680+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 680 ∧ (k*680+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_681 (hp : Nat.Prime 681) (hm : 681 % 3 = 1) (hx : ¬ (4*681+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 681 ∧ (k*681+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_682 (hp : Nat.Prime 682) (hm : 682 % 3 = 1) (hx : ¬ (4*682+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 682 ∧ (k*682+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_683 (hp : Nat.Prime 683) (hm : 683 % 3 = 1) (hx : ¬ (4*683+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 683 ∧ (k*683+1).Prime :=
  absurd hm (by decide)
private theorem exists_684 (hp : Nat.Prime 684) (hm : 684 % 3 = 1) (hx : ¬ (4*684+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 684 ∧ (k*684+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_685 (hp : Nat.Prime 685) (hm : 685 % 3 = 1) (hx : ¬ (4*685+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 685 ∧ (k*685+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_686 (hp : Nat.Prime 686) (hm : 686 % 3 = 1) (hx : ¬ (4*686+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 686 ∧ (k*686+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_687 (hp : Nat.Prime 687) (hm : 687 % 3 = 1) (hx : ¬ (4*687+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 687 ∧ (k*687+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_688 (hp : Nat.Prime 688) (hm : 688 % 3 = 1) (hx : ¬ (4*688+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 688 ∧ (k*688+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_689 (hp : Nat.Prime 689) (hm : 689 % 3 = 1) (hx : ¬ (4*689+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 689 ∧ (k*689+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_690 (hp : Nat.Prime 690) (hm : 690 % 3 = 1) (hx : ¬ (4*690+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 690 ∧ (k*690+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_691 (hp : Nat.Prime 691) (hm : 691 % 3 = 1) (hx : ¬ (4*691+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 691 ∧ (k*691+1).Prime :=
  ⟨10, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_692 (hp : Nat.Prime 692) (hm : 692 % 3 = 1) (hx : ¬ (4*692+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 692 ∧ (k*692+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_693 (hp : Nat.Prime 693) (hm : 693 % 3 = 1) (hx : ¬ (4*693+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 693 ∧ (k*693+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_694 (hp : Nat.Prime 694) (hm : 694 % 3 = 1) (hx : ¬ (4*694+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 694 ∧ (k*694+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_695 (hp : Nat.Prime 695) (hm : 695 % 3 = 1) (hx : ¬ (4*695+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 695 ∧ (k*695+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_696 (hp : Nat.Prime 696) (hm : 696 % 3 = 1) (hx : ¬ (4*696+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 696 ∧ (k*696+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_697 (hp : Nat.Prime 697) (hm : 697 % 3 = 1) (hx : ¬ (4*697+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 697 ∧ (k*697+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_698 (hp : Nat.Prime 698) (hm : 698 % 3 = 1) (hx : ¬ (4*698+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 698 ∧ (k*698+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_699 (hp : Nat.Prime 699) (hm : 699 % 3 = 1) (hx : ¬ (4*699+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 699 ∧ (k*699+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_700 (hp : Nat.Prime 700) (hm : 700 % 3 = 1) (hx : ¬ (4*700+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 700 ∧ (k*700+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_701 (hp : Nat.Prime 701) (hm : 701 % 3 = 1) (hx : ¬ (4*701+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 701 ∧ (k*701+1).Prime :=
  absurd hm (by decide)
private theorem exists_702 (hp : Nat.Prime 702) (hm : 702 % 3 = 1) (hx : ¬ (4*702+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 702 ∧ (k*702+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_703 (hp : Nat.Prime 703) (hm : 703 % 3 = 1) (hx : ¬ (4*703+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 703 ∧ (k*703+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_704 (hp : Nat.Prime 704) (hm : 704 % 3 = 1) (hx : ¬ (4*704+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 704 ∧ (k*704+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_705 (hp : Nat.Prime 705) (hm : 705 % 3 = 1) (hx : ¬ (4*705+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 705 ∧ (k*705+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_706 (hp : Nat.Prime 706) (hm : 706 % 3 = 1) (hx : ¬ (4*706+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 706 ∧ (k*706+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_707 (hp : Nat.Prime 707) (hm : 707 % 3 = 1) (hx : ¬ (4*707+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 707 ∧ (k*707+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_708 (hp : Nat.Prime 708) (hm : 708 % 3 = 1) (hx : ¬ (4*708+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 708 ∧ (k*708+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_709 (hp : Nat.Prime 709) (hm : 709 % 3 = 1) (hx : ¬ (4*709+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 709 ∧ (k*709+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_710 (hp : Nat.Prime 710) (hm : 710 % 3 = 1) (hx : ¬ (4*710+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 710 ∧ (k*710+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_711 (hp : Nat.Prime 711) (hm : 711 % 3 = 1) (hx : ¬ (4*711+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 711 ∧ (k*711+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_712 (hp : Nat.Prime 712) (hm : 712 % 3 = 1) (hx : ¬ (4*712+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 712 ∧ (k*712+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_713 (hp : Nat.Prime 713) (hm : 713 % 3 = 1) (hx : ¬ (4*713+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 713 ∧ (k*713+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_714 (hp : Nat.Prime 714) (hm : 714 % 3 = 1) (hx : ¬ (4*714+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 714 ∧ (k*714+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_715 (hp : Nat.Prime 715) (hm : 715 % 3 = 1) (hx : ¬ (4*715+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 715 ∧ (k*715+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_716 (hp : Nat.Prime 716) (hm : 716 % 3 = 1) (hx : ¬ (4*716+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 716 ∧ (k*716+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_717 (hp : Nat.Prime 717) (hm : 717 % 3 = 1) (hx : ¬ (4*717+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 717 ∧ (k*717+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_718 (hp : Nat.Prime 718) (hm : 718 % 3 = 1) (hx : ¬ (4*718+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 718 ∧ (k*718+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_719 (hp : Nat.Prime 719) (hm : 719 % 3 = 1) (hx : ¬ (4*719+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 719 ∧ (k*719+1).Prime :=
  absurd hm (by decide)
private theorem exists_720 (hp : Nat.Prime 720) (hm : 720 % 3 = 1) (hx : ¬ (4*720+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 720 ∧ (k*720+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_721 (hp : Nat.Prime 721) (hm : 721 % 3 = 1) (hx : ¬ (4*721+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 721 ∧ (k*721+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_722 (hp : Nat.Prime 722) (hm : 722 % 3 = 1) (hx : ¬ (4*722+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 722 ∧ (k*722+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_723 (hp : Nat.Prime 723) (hm : 723 % 3 = 1) (hx : ¬ (4*723+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 723 ∧ (k*723+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_724 (hp : Nat.Prime 724) (hm : 724 % 3 = 1) (hx : ¬ (4*724+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 724 ∧ (k*724+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_725 (hp : Nat.Prime 725) (hm : 725 % 3 = 1) (hx : ¬ (4*725+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 725 ∧ (k*725+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_726 (hp : Nat.Prime 726) (hm : 726 % 3 = 1) (hx : ¬ (4*726+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 726 ∧ (k*726+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_727 (hp : Nat.Prime 727) (hm : 727 % 3 = 1) (hx : ¬ (4*727+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 727 ∧ (k*727+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_728 (hp : Nat.Prime 728) (hm : 728 % 3 = 1) (hx : ¬ (4*728+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 728 ∧ (k*728+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_729 (hp : Nat.Prime 729) (hm : 729 % 3 = 1) (hx : ¬ (4*729+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 729 ∧ (k*729+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_730 (hp : Nat.Prime 730) (hm : 730 % 3 = 1) (hx : ¬ (4*730+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 730 ∧ (k*730+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_731 (hp : Nat.Prime 731) (hm : 731 % 3 = 1) (hx : ¬ (4*731+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 731 ∧ (k*731+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_732 (hp : Nat.Prime 732) (hm : 732 % 3 = 1) (hx : ¬ (4*732+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 732 ∧ (k*732+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_733 (hp : Nat.Prime 733) (hm : 733 % 3 = 1) (hx : ¬ (4*733+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 733 ∧ (k*733+1).Prime :=
  ⟨10, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_734 (hp : Nat.Prime 734) (hm : 734 % 3 = 1) (hx : ¬ (4*734+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 734 ∧ (k*734+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_735 (hp : Nat.Prime 735) (hm : 735 % 3 = 1) (hx : ¬ (4*735+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 735 ∧ (k*735+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_736 (hp : Nat.Prime 736) (hm : 736 % 3 = 1) (hx : ¬ (4*736+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 736 ∧ (k*736+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_737 (hp : Nat.Prime 737) (hm : 737 % 3 = 1) (hx : ¬ (4*737+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 737 ∧ (k*737+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_738 (hp : Nat.Prime 738) (hm : 738 % 3 = 1) (hx : ¬ (4*738+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 738 ∧ (k*738+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_739 (hp : Nat.Prime 739) (hm : 739 % 3 = 1) (hx : ¬ (4*739+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 739 ∧ (k*739+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_740 (hp : Nat.Prime 740) (hm : 740 % 3 = 1) (hx : ¬ (4*740+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 740 ∧ (k*740+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_741 (hp : Nat.Prime 741) (hm : 741 % 3 = 1) (hx : ¬ (4*741+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 741 ∧ (k*741+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_742 (hp : Nat.Prime 742) (hm : 742 % 3 = 1) (hx : ¬ (4*742+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 742 ∧ (k*742+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_743 (hp : Nat.Prime 743) (hm : 743 % 3 = 1) (hx : ¬ (4*743+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 743 ∧ (k*743+1).Prime :=
  absurd hm (by decide)
private theorem exists_744 (hp : Nat.Prime 744) (hm : 744 % 3 = 1) (hx : ¬ (4*744+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 744 ∧ (k*744+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_745 (hp : Nat.Prime 745) (hm : 745 % 3 = 1) (hx : ¬ (4*745+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 745 ∧ (k*745+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_746 (hp : Nat.Prime 746) (hm : 746 % 3 = 1) (hx : ¬ (4*746+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 746 ∧ (k*746+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_747 (hp : Nat.Prime 747) (hm : 747 % 3 = 1) (hx : ¬ (4*747+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 747 ∧ (k*747+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_748 (hp : Nat.Prime 748) (hm : 748 % 3 = 1) (hx : ¬ (4*748+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 748 ∧ (k*748+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_749 (hp : Nat.Prime 749) (hm : 749 % 3 = 1) (hx : ¬ (4*749+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 749 ∧ (k*749+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_750 (hp : Nat.Prime 750) (hm : 750 % 3 = 1) (hx : ¬ (4*750+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 750 ∧ (k*750+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_751 (hp : Nat.Prime 751) (hm : 751 % 3 = 1) (hx : ¬ (4*751+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 751 ∧ (k*751+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_752 (hp : Nat.Prime 752) (hm : 752 % 3 = 1) (hx : ¬ (4*752+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 752 ∧ (k*752+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_753 (hp : Nat.Prime 753) (hm : 753 % 3 = 1) (hx : ¬ (4*753+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 753 ∧ (k*753+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_754 (hp : Nat.Prime 754) (hm : 754 % 3 = 1) (hx : ¬ (4*754+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 754 ∧ (k*754+1).Prime :=
  absurd hp (by norm_num)

private theorem block_605_629 (q : ℕ) (hlo : 605 ≤ q) (hhi : q ≤ 629) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_605 h0 h1 h2
  · exact exists_606 h0 h1 h2
  · exact exists_607 h0 h1 h2
  · exact exists_608 h0 h1 h2
  · exact exists_609 h0 h1 h2
  · exact exists_610 h0 h1 h2
  · exact exists_611 h0 h1 h2
  · exact exists_612 h0 h1 h2
  · exact exists_613 h0 h1 h2
  · exact exists_614 h0 h1 h2
  · exact exists_615 h0 h1 h2
  · exact exists_616 h0 h1 h2
  · exact exists_617 h0 h1 h2
  · exact exists_618 h0 h1 h2
  · exact exists_619 h0 h1 h2
  · exact exists_620 h0 h1 h2
  · exact exists_621 h0 h1 h2
  · exact exists_622 h0 h1 h2
  · exact exists_623 h0 h1 h2
  · exact exists_624 h0 h1 h2
  · exact exists_625 h0 h1 h2
  · exact exists_626 h0 h1 h2
  · exact exists_627 h0 h1 h2
  · exact exists_628 h0 h1 h2
  · exact exists_629 h0 h1 h2
private theorem block_630_654 (q : ℕ) (hlo : 630 ≤ q) (hhi : q ≤ 654) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_630 h0 h1 h2
  · exact exists_631 h0 h1 h2
  · exact exists_632 h0 h1 h2
  · exact exists_633 h0 h1 h2
  · exact exists_634 h0 h1 h2
  · exact exists_635 h0 h1 h2
  · exact exists_636 h0 h1 h2
  · exact exists_637 h0 h1 h2
  · exact exists_638 h0 h1 h2
  · exact exists_639 h0 h1 h2
  · exact exists_640 h0 h1 h2
  · exact exists_641 h0 h1 h2
  · exact exists_642 h0 h1 h2
  · exact exists_643 h0 h1 h2
  · exact exists_644 h0 h1 h2
  · exact exists_645 h0 h1 h2
  · exact exists_646 h0 h1 h2
  · exact exists_647 h0 h1 h2
  · exact exists_648 h0 h1 h2
  · exact exists_649 h0 h1 h2
  · exact exists_650 h0 h1 h2
  · exact exists_651 h0 h1 h2
  · exact exists_652 h0 h1 h2
  · exact exists_653 h0 h1 h2
  · exact exists_654 h0 h1 h2
private theorem block_655_679 (q : ℕ) (hlo : 655 ≤ q) (hhi : q ≤ 679) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_655 h0 h1 h2
  · exact exists_656 h0 h1 h2
  · exact exists_657 h0 h1 h2
  · exact exists_658 h0 h1 h2
  · exact exists_659 h0 h1 h2
  · exact exists_660 h0 h1 h2
  · exact exists_661 h0 h1 h2
  · exact exists_662 h0 h1 h2
  · exact exists_663 h0 h1 h2
  · exact exists_664 h0 h1 h2
  · exact exists_665 h0 h1 h2
  · exact exists_666 h0 h1 h2
  · exact exists_667 h0 h1 h2
  · exact exists_668 h0 h1 h2
  · exact exists_669 h0 h1 h2
  · exact exists_670 h0 h1 h2
  · exact exists_671 h0 h1 h2
  · exact exists_672 h0 h1 h2
  · exact exists_673 h0 h1 h2
  · exact exists_674 h0 h1 h2
  · exact exists_675 h0 h1 h2
  · exact exists_676 h0 h1 h2
  · exact exists_677 h0 h1 h2
  · exact exists_678 h0 h1 h2
  · exact exists_679 h0 h1 h2
private theorem block_680_704 (q : ℕ) (hlo : 680 ≤ q) (hhi : q ≤ 704) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_680 h0 h1 h2
  · exact exists_681 h0 h1 h2
  · exact exists_682 h0 h1 h2
  · exact exists_683 h0 h1 h2
  · exact exists_684 h0 h1 h2
  · exact exists_685 h0 h1 h2
  · exact exists_686 h0 h1 h2
  · exact exists_687 h0 h1 h2
  · exact exists_688 h0 h1 h2
  · exact exists_689 h0 h1 h2
  · exact exists_690 h0 h1 h2
  · exact exists_691 h0 h1 h2
  · exact exists_692 h0 h1 h2
  · exact exists_693 h0 h1 h2
  · exact exists_694 h0 h1 h2
  · exact exists_695 h0 h1 h2
  · exact exists_696 h0 h1 h2
  · exact exists_697 h0 h1 h2
  · exact exists_698 h0 h1 h2
  · exact exists_699 h0 h1 h2
  · exact exists_700 h0 h1 h2
  · exact exists_701 h0 h1 h2
  · exact exists_702 h0 h1 h2
  · exact exists_703 h0 h1 h2
  · exact exists_704 h0 h1 h2
private theorem block_705_729 (q : ℕ) (hlo : 705 ≤ q) (hhi : q ≤ 729) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_705 h0 h1 h2
  · exact exists_706 h0 h1 h2
  · exact exists_707 h0 h1 h2
  · exact exists_708 h0 h1 h2
  · exact exists_709 h0 h1 h2
  · exact exists_710 h0 h1 h2
  · exact exists_711 h0 h1 h2
  · exact exists_712 h0 h1 h2
  · exact exists_713 h0 h1 h2
  · exact exists_714 h0 h1 h2
  · exact exists_715 h0 h1 h2
  · exact exists_716 h0 h1 h2
  · exact exists_717 h0 h1 h2
  · exact exists_718 h0 h1 h2
  · exact exists_719 h0 h1 h2
  · exact exists_720 h0 h1 h2
  · exact exists_721 h0 h1 h2
  · exact exists_722 h0 h1 h2
  · exact exists_723 h0 h1 h2
  · exact exists_724 h0 h1 h2
  · exact exists_725 h0 h1 h2
  · exact exists_726 h0 h1 h2
  · exact exists_727 h0 h1 h2
  · exact exists_728 h0 h1 h2
  · exact exists_729 h0 h1 h2
private theorem block_730_754 (q : ℕ) (hlo : 730 ≤ q) (hhi : q ≤ 754) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_730 h0 h1 h2
  · exact exists_731 h0 h1 h2
  · exact exists_732 h0 h1 h2
  · exact exists_733 h0 h1 h2
  · exact exists_734 h0 h1 h2
  · exact exists_735 h0 h1 h2
  · exact exists_736 h0 h1 h2
  · exact exists_737 h0 h1 h2
  · exact exists_738 h0 h1 h2
  · exact exists_739 h0 h1 h2
  · exact exists_740 h0 h1 h2
  · exact exists_741 h0 h1 h2
  · exact exists_742 h0 h1 h2
  · exact exists_743 h0 h1 h2
  · exact exists_744 h0 h1 h2
  · exact exists_745 h0 h1 h2
  · exact exists_746 h0 h1 h2
  · exact exists_747 h0 h1 h2
  · exact exists_748 h0 h1 h2
  · exact exists_749 h0 h1 h2
  · exact exists_750 h0 h1 h2
  · exact exists_751 h0 h1 h2
  · exact exists_752 h0 h1 h2
  · exact exists_753 h0 h1 h2
  · exact exists_754 h0 h1 h2

private theorem of_range (q : ℕ) (hlo : 605 ≤ q) (hN : q ≤ 754) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  rcases Nat.lt_or_ge q 630 with h630 | h630
  · exact block_605_629 q hlo (Nat.lt_succ_iff.mp h630) h0 h1 h2
  rcases Nat.lt_or_ge q 655 with h655 | h655
  · exact block_630_654 q h630 (Nat.lt_succ_iff.mp h655) h0 h1 h2
  rcases Nat.lt_or_ge q 680 with h680 | h680
  · exact block_655_679 q h655 (Nat.lt_succ_iff.mp h680) h0 h1 h2
  rcases Nat.lt_or_ge q 705 with h705 | h705
  · exact block_680_704 q h680 (Nat.lt_succ_iff.mp h705) h0 h1 h2
  rcases Nat.lt_or_ge q 730 with h730 | h730
  · exact block_705_729 q h705 (Nat.lt_succ_iff.mp h730) h0 h1 h2
  exact block_730_754 q h730 hN h0 h1 h2

def H1 : Prop := ∀ q : ℕ, 604 < q → q ≤ 754 → q.Prime → q % 3 = 1 → ¬ (4*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

def H2 : Prop := ∀ q : ℕ, 754 < q → q.Prime → q % 3 = 1 → ¬ (4*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

theorem H1_holds : H1 := by
  intro q hlo hhi h0 h1 h2
  have hl : 605 ≤ q := by omega
  exact of_range q hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a035095_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q hlo a0 a1 a2
  by_cases hle : q ≤ 754
  · exact h1 q hlo hle a0 a1 a2
  · exact h2 q (by omega) a0 a1 a2

end OMA.R_oeis_a035095_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
