import OMAReductions.R_oeis_a154940_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154940.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a154940_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a154940

private theorem exists_601 (_h5 : 5 ≤ 601) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 601 := by
  refine ⟨599, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_602 (_h5 : 5 ≤ 602) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 602 := by
  refine ⟨599, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_603 (_h5 : 5 ≤ 603) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 603 := by
  refine ⟨601, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_604 (_h5 : 5 ≤ 604) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 604 := by
  refine ⟨601, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_605 (_h5 : 5 ≤ 605) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 605 := by
  refine ⟨601, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_606 (_h5 : 5 ≤ 606) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 606 := by
  refine ⟨601, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_607 (_h5 : 5 ≤ 607) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 607 := by
  refine ⟨599, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_608 (_h5 : 5 ≤ 608) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 608 := by
  refine ⟨599, 4, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_609 (_h5 : 5 ≤ 609) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 609 := by
  refine ⟨607, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_610 (_h5 : 5 ≤ 610) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 610 := by
  refine ⟨607, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_611 (_h5 : 5 ≤ 611) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 611 := by
  refine ⟨607, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_612 (_h5 : 5 ≤ 612) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 612 := by
  refine ⟨607, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_613 (_h5 : 5 ≤ 613) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 613 := by
  refine ⟨601, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_614 (_h5 : 5 ≤ 614) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 614 := by
  refine ⟨601, 5, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_615 (_h5 : 5 ≤ 615) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 615 := by
  refine ⟨613, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_616 (_h5 : 5 ≤ 616) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 616 := by
  refine ⟨613, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_617 (_h5 : 5 ≤ 617) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 617 := by
  refine ⟨613, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_618 (_h5 : 5 ≤ 618) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 618 := by
  refine ⟨613, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_619 (_h5 : 5 ≤ 619) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 619 := by
  refine ⟨617, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_620 (_h5 : 5 ≤ 620) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 620 := by
  refine ⟨617, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_621 (_h5 : 5 ≤ 621) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 621 := by
  refine ⟨619, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_622 (_h5 : 5 ≤ 622) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 622 := by
  refine ⟨619, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_623 (_h5 : 5 ≤ 623) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 623 := by
  refine ⟨619, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_624 (_h5 : 5 ≤ 624) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 624 := by
  refine ⟨619, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_625 (_h5 : 5 ≤ 625) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 625 := by
  refine ⟨617, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_626 (_h5 : 5 ≤ 626) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 626 := by
  refine ⟨607, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_627 (_h5 : 5 ≤ 627) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 627 := by
  refine ⟨619, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_628 (_h5 : 5 ≤ 628) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 628 := by
  refine ⟨619, 4, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_629 (_h5 : 5 ≤ 629) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 629 := by
  refine ⟨617, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_630 (_h5 : 5 ≤ 630) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 630 := by
  refine ⟨307, 12, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 12 = 322 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_631 (_h5 : 5 ≤ 631) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 631 := by
  refine ⟨619, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_632 (_h5 : 5 ≤ 632) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 632 := by
  refine ⟨613, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_633 (_h5 : 5 ≤ 633) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 633 := by
  refine ⟨631, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_634 (_h5 : 5 ≤ 634) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 634 := by
  refine ⟨631, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_635 (_h5 : 5 ≤ 635) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 635 := by
  refine ⟨631, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_636 (_h5 : 5 ≤ 636) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 636 := by
  refine ⟨631, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_637 (_h5 : 5 ≤ 637) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 637 := by
  refine ⟨607, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_638 (_h5 : 5 ≤ 638) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 638 := by
  refine ⟨619, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_639 (_h5 : 5 ≤ 639) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 639 := by
  refine ⟨631, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_640 (_h5 : 5 ≤ 640) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 640 := by
  refine ⟨563, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_641 (_h5 : 5 ≤ 641) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 641 := by
  refine ⟨593, 8, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 8 = 47 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_642 (_h5 : 5 ≤ 642) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 642 := by
  refine ⟨593, 8, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 8 = 47 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_643 (_h5 : 5 ≤ 643) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 643 := by
  refine ⟨641, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_644 (_h5 : 5 ≤ 644) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 644 := by
  refine ⟨641, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_645 (_h5 : 5 ≤ 645) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 645 := by
  refine ⟨643, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_646 (_h5 : 5 ≤ 646) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 646 := by
  refine ⟨643, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_647 (_h5 : 5 ≤ 647) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 647 := by
  refine ⟨643, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_648 (_h5 : 5 ≤ 648) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 648 := by
  refine ⟨643, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_649 (_h5 : 5 ≤ 649) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 649 := by
  refine ⟨647, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_650 (_h5 : 5 ≤ 650) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 650 := by
  refine ⟨647, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_651 (_h5 : 5 ≤ 651) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 651 := by
  refine ⟨647, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_652 (_h5 : 5 ≤ 652) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 652 := by
  refine ⟨647, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_653 (_h5 : 5 ≤ 653) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 653 := by
  refine ⟨641, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_654 (_h5 : 5 ≤ 654) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 654 := by
  refine ⟨577, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_655 (_h5 : 5 ≤ 655) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 655 := by
  refine ⟨653, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_656 (_h5 : 5 ≤ 656) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 656 := by
  refine ⟨653, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_657 (_h5 : 5 ≤ 657) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 657 := by
  refine ⟨653, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_658 (_h5 : 5 ≤ 658) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 658 := by
  refine ⟨653, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_659 (_h5 : 5 ≤ 659) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 659 := by
  refine ⟨647, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_660 (_h5 : 5 ≤ 660) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 660 := by
  refine ⟨641, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_661 (_h5 : 5 ≤ 661) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 661 := by
  refine ⟨659, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_662 (_h5 : 5 ≤ 662) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 662 := by
  refine ⟨659, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_663 (_h5 : 5 ≤ 663) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 663 := by
  refine ⟨661, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_664 (_h5 : 5 ≤ 664) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 664 := by
  refine ⟨661, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_665 (_h5 : 5 ≤ 665) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 665 := by
  refine ⟨661, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_666 (_h5 : 5 ≤ 666) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 666 := by
  refine ⟨661, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_667 (_h5 : 5 ≤ 667) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 667 := by
  refine ⟨659, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_668 (_h5 : 5 ≤ 668) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 668 := by
  refine ⟨659, 4, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_669 (_h5 : 5 ≤ 669) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 669 := by
  refine ⟨661, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_670 (_h5 : 5 ≤ 670) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 670 := by
  refine ⟨593, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_671 (_h5 : 5 ≤ 671) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 671 := by
  refine ⟨659, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_672 (_h5 : 5 ≤ 672) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 672 := by
  refine ⟨653, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_673 (_h5 : 5 ≤ 673) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 673 := by
  refine ⟨661, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_674 (_h5 : 5 ≤ 674) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 674 := by
  refine ⟨661, 5, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_675 (_h5 : 5 ≤ 675) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 675 := by
  refine ⟨673, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_676 (_h5 : 5 ≤ 676) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 676 := by
  refine ⟨673, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_677 (_h5 : 5 ≤ 677) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 677 := by
  refine ⟨673, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_678 (_h5 : 5 ≤ 678) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 678 := by
  refine ⟨673, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_679 (_h5 : 5 ≤ 679) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 679 := by
  refine ⟨677, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_680 (_h5 : 5 ≤ 680) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 680 := by
  refine ⟨677, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_681 (_h5 : 5 ≤ 681) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 681 := by
  refine ⟨677, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_682 (_h5 : 5 ≤ 682) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 682 := by
  refine ⟨677, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_683 (_h5 : 5 ≤ 683) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 683 := by
  refine ⟨653, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_684 (_h5 : 5 ≤ 684) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 684 := by
  refine ⟨607, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_685 (_h5 : 5 ≤ 685) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 685 := by
  refine ⟨683, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_686 (_h5 : 5 ≤ 686) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 686 := by
  refine ⟨683, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_687 (_h5 : 5 ≤ 687) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 687 := by
  refine ⟨683, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_688 (_h5 : 5 ≤ 688) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 688 := by
  refine ⟨683, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_689 (_h5 : 5 ≤ 689) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 689 := by
  refine ⟨677, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_690 (_h5 : 5 ≤ 690) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 690 := by
  refine ⟨613, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_691 (_h5 : 5 ≤ 691) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 691 := by
  refine ⟨683, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_692 (_h5 : 5 ≤ 692) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 692 := by
  refine ⟨673, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_693 (_h5 : 5 ≤ 693) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 693 := by
  refine ⟨691, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_694 (_h5 : 5 ≤ 694) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 694 := by
  refine ⟨691, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_695 (_h5 : 5 ≤ 695) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 695 := by
  refine ⟨691, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_696 (_h5 : 5 ≤ 696) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 696 := by
  refine ⟨691, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_697 (_h5 : 5 ≤ 697) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 697 := by
  refine ⟨691, 3, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_698 (_h5 : 5 ≤ 698) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 698 := by
  refine ⟨691, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_699 (_h5 : 5 ≤ 699) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 699 := by
  refine ⟨691, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_700 (_h5 : 5 ≤ 700) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 700 := by
  refine ⟨691, 4, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_701 (_h5 : 5 ≤ 701) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 701 := by
  refine ⟨653, 8, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 8 = 47 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_702 (_h5 : 5 ≤ 702) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 702 := by
  refine ⟨683, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_703 (_h5 : 5 ≤ 703) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 703 := by
  refine ⟨701, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_704 (_h5 : 5 ≤ 704) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 704 := by
  refine ⟨701, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_705 (_h5 : 5 ≤ 705) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 705 := by
  refine ⟨701, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_706 (_h5 : 5 ≤ 706) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 706 := by
  refine ⟨701, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_707 (_h5 : 5 ≤ 707) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 707 := by
  refine ⟨677, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_708 (_h5 : 5 ≤ 708) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 708 := by
  refine ⟨631, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_709 (_h5 : 5 ≤ 709) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 709 := by
  refine ⟨701, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_710 (_h5 : 5 ≤ 710) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 710 := by
  refine ⟨691, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_711 (_h5 : 5 ≤ 711) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 711 := by
  refine ⟨709, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_712 (_h5 : 5 ≤ 712) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 712 := by
  refine ⟨709, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_713 (_h5 : 5 ≤ 713) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 713 := by
  refine ⟨709, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_714 (_h5 : 5 ≤ 714) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 714 := by
  refine ⟨709, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_715 (_h5 : 5 ≤ 715) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 715 := by
  refine ⟨193, 13, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 13 = 521 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_716 (_h5 : 5 ≤ 716) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 716 := by
  refine ⟨193, 13, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 13 = 521 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_717 (_h5 : 5 ≤ 717) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 717 := by
  refine ⟨709, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_718 (_h5 : 5 ≤ 718) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 718 := by
  refine ⟨641, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_719 (_h5 : 5 ≤ 719) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 719 := by
  refine ⟨197, 13, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 13 = 521 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_720 (_h5 : 5 ≤ 720) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 720 := by
  refine ⟨701, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_721 (_h5 : 5 ≤ 721) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 721 := by
  refine ⟨719, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_722 (_h5 : 5 ≤ 722) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 722 := by
  refine ⟨719, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_723 (_h5 : 5 ≤ 723) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 723 := by
  refine ⟨719, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_724 (_h5 : 5 ≤ 724) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 724 := by
  refine ⟨719, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_725 (_h5 : 5 ≤ 725) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 725 := by
  refine ⟨677, 8, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 8 = 47 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_726 (_h5 : 5 ≤ 726) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 726 := by
  refine ⟨677, 8, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 8 = 47 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_727 (_h5 : 5 ≤ 727) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 727 := by
  refine ⟨719, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_728 (_h5 : 5 ≤ 728) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 728 := by
  refine ⟨709, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_729 (_h5 : 5 ≤ 729) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 729 := by
  refine ⟨727, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_730 (_h5 : 5 ≤ 730) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 730 := by
  refine ⟨727, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_731 (_h5 : 5 ≤ 731) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 731 := by
  refine ⟨727, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_732 (_h5 : 5 ≤ 732) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 732 := by
  refine ⟨727, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_733 (_h5 : 5 ≤ 733) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 733 := by
  refine ⟨211, 13, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 13 = 521 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_734 (_h5 : 5 ≤ 734) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 734 := by
  refine ⟨211, 13, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 13 = 521 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_735 (_h5 : 5 ≤ 735) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 735 := by
  refine ⟨733, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_736 (_h5 : 5 ≤ 736) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 736 := by
  refine ⟨733, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_737 (_h5 : 5 ≤ 737) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 737 := by
  refine ⟨733, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_738 (_h5 : 5 ≤ 738) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 738 := by
  refine ⟨733, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_739 (_h5 : 5 ≤ 739) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 739 := by
  refine ⟨727, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_740 (_h5 : 5 ≤ 740) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 740 := by
  refine ⟨727, 5, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_741 (_h5 : 5 ≤ 741) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 741 := by
  refine ⟨739, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_742 (_h5 : 5 ≤ 742) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 742 := by
  refine ⟨739, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_743 (_h5 : 5 ≤ 743) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 743 := by
  refine ⟨739, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_744 (_h5 : 5 ≤ 744) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 744 := by
  refine ⟨739, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_745 (_h5 : 5 ≤ 745) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 745 := by
  refine ⟨743, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_746 (_h5 : 5 ≤ 746) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 746 := by
  refine ⟨743, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_747 (_h5 : 5 ≤ 747) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 747 := by
  refine ⟨743, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_748 (_h5 : 5 ≤ 748) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 748 := by
  refine ⟨743, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_749 (_h5 : 5 ≤ 749) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 749 := by
  refine ⟨719, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_750 (_h5 : 5 ≤ 750) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 750 := by
  refine ⟨673, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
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
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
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
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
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
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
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
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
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
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0
  exact block_726_750 n h726 hN h0

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → 5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n

def H2 : Prop := ∀ n : ℕ, 750 < n → 5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154940_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a154940_R1_H2_R1_H2_R1_H2_R1
