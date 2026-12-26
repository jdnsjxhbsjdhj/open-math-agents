import OMAReductions.R_oeis_a230223_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230223.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a230223_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a230223

private theorem exists_601 (h35 : 35 < 601) (he : Even 601) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 601 :=
  absurd he (by decide)
private theorem exists_602 (h35 : 35 < 602) (he : Even 602) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 602 :=
  by refine ⟨7, 7, 47, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_603 (h35 : 35 < 603) (he : Even 603) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 603 :=
  absurd he (by decide)
private theorem exists_604 (h35 : 35 < 604) (he : Even 604) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 604 :=
  by refine ⟨7, 11, 107, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_605 (h35 : 35 < 605) (he : Even 605) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 605 :=
  absurd he (by decide)
private theorem exists_606 (h35 : 35 < 606) (he : Even 606) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 606 :=
  by refine ⟨7, 11, 47, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_607 (h35 : 35 < 607) (he : Even 607) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 607 :=
  absurd he (by decide)
private theorem exists_608 (h35 : 35 < 608) (he : Even 608) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 608 :=
  by refine ⟨7, 19, 151, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_609 (h35 : 35 < 609) (he : Even 609) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 609 :=
  absurd he (by decide)
private theorem exists_610 (h35 : 35 < 610) (he : Even 610) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 610 :=
  by refine ⟨7, 7, 229, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_611 (h35 : 35 < 611) (he : Even 611) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 611 :=
  absurd he (by decide)
private theorem exists_612 (h35 : 35 < 612) (he : Even 612) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 612 :=
  by refine ⟨7, 17, 47, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_613 (h35 : 35 < 613) (he : Even 613) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 613 :=
  absurd he (by decide)
private theorem exists_614 (h35 : 35 < 614) (he : Even 614) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 614 :=
  by refine ⟨7, 7, 59, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_615 (h35 : 35 < 615) (he : Even 615) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 615 :=
  absurd he (by decide)
private theorem exists_616 (h35 : 35 < 616) (he : Even 616) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 616 :=
  by refine ⟨7, 31, 37, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_617 (h35 : 35 < 617) (he : Even 617) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 617 :=
  absurd he (by decide)
private theorem exists_618 (h35 : 35 < 618) (he : Even 618) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 618 :=
  by refine ⟨7, 11, 59, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_619 (h35 : 35 < 619) (he : Even 619) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 619 :=
  absurd he (by decide)
private theorem exists_620 (h35 : 35 < 620) (he : Even 620) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 620 :=
  by refine ⟨7, 7, 107, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_621 (h35 : 35 < 621) (he : Even 621) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 621 :=
  absurd he (by decide)
private theorem exists_622 (h35 : 35 < 622) (he : Even 622) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 622 :=
  by refine ⟨7, 19, 229, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_623 (h35 : 35 < 623) (he : Even 623) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 623 :=
  absurd he (by decide)
private theorem exists_624 (h35 : 35 < 624) (he : Even 624) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 624 :=
  by refine ⟨7, 7, 131, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_625 (h35 : 35 < 625) (he : Even 625) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 625 :=
  absurd he (by decide)
private theorem exists_626 (h35 : 35 < 626) (he : Even 626) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 626 :=
  by refine ⟨7, 19, 59, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_627 (h35 : 35 < 627) (he : Even 627) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 627 :=
  absurd he (by decide)
private theorem exists_628 (h35 : 35 < 628) (he : Even 628) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 628 :=
  by refine ⟨7, 11, 131, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_629 (h35 : 35 < 629) (he : Even 629) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 629 :=
  absurd he (by decide)
private theorem exists_630 (h35 : 35 < 630) (he : Even 630) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 630 :=
  by refine ⟨7, 17, 107, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_631 (h35 : 35 < 631) (he : Even 631) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 631 :=
  absurd he (by decide)
private theorem exists_632 (h35 : 35 < 632) (he : Even 632) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 632 :=
  by refine ⟨7, 19, 107, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_633 (h35 : 35 < 633) (he : Even 633) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 633 :=
  absurd he (by decide)
private theorem exists_634 (h35 : 35 < 634) (he : Even 634) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 634 :=
  by refine ⟨7, 7, 79, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_635 (h35 : 35 < 635) (he : Even 635) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 635 :=
  absurd he (by decide)
private theorem exists_636 (h35 : 35 < 636) (he : Even 636) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 636 :=
  by refine ⟨7, 19, 131, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_637 (h35 : 35 < 637) (he : Even 637) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 637 :=
  absurd he (by decide)
private theorem exists_638 (h35 : 35 < 638) (he : Even 638) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 638 :=
  by refine ⟨7, 11, 79, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_639 (h35 : 35 < 639) (he : Even 639) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 639 :=
  absurd he (by decide)
private theorem exists_640 (h35 : 35 < 640) (he : Even 640) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 640 :=
  by refine ⟨7, 37, 229, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_641 (h35 : 35 < 641) (he : Even 641) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 641 :=
  absurd he (by decide)
private theorem exists_642 (h35 : 35 < 642) (he : Even 642) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 642 :=
  by refine ⟨7, 7, 107, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_643 (h35 : 35 < 643) (he : Even 643) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 643 :=
  absurd he (by decide)
private theorem exists_644 (h35 : 35 < 644) (he : Even 644) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 644 :=
  by refine ⟨7, 7, 131, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_645 (h35 : 35 < 645) (he : Even 645) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 645 :=
  absurd he (by decide)
private theorem exists_646 (h35 : 35 < 646) (he : Even 646) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 646 :=
  by refine ⟨7, 11, 107, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_647 (h35 : 35 < 647) (he : Even 647) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 647 :=
  absurd he (by decide)
private theorem exists_648 (h35 : 35 < 648) (he : Even 648) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 648 :=
  by refine ⟨7, 7, 317, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_649 (h35 : 35 < 649) (he : Even 649) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 649 :=
  absurd he (by decide)
private theorem exists_650 (h35 : 35 < 650) (he : Even 650) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 650 :=
  by refine ⟨7, 7, 157, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_651 (h35 : 35 < 651) (he : Even 651) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 651 :=
  absurd he (by decide)
private theorem exists_652 (h35 : 35 < 652) (he : Even 652) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 652 :=
  by refine ⟨7, 7, 229, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_653 (h35 : 35 < 653) (he : Even 653) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 653 :=
  absurd he (by decide)
private theorem exists_654 (h35 : 35 < 654) (he : Even 654) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 654 :=
  by refine ⟨7, 11, 157, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_655 (h35 : 35 < 655) (he : Even 655) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 655 :=
  absurd he (by decide)
private theorem exists_656 (h35 : 35 < 656) (he : Even 656) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 656 :=
  by refine ⟨7, 11, 229, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_657 (h35 : 35 < 657) (he : Even 657) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 657 :=
  absurd he (by decide)
private theorem exists_658 (h35 : 35 < 658) (he : Even 658) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 658 :=
  by refine ⟨7, 17, 317, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_659 (h35 : 35 < 659) (he : Even 659) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 659 :=
  absurd he (by decide)
private theorem exists_660 (h35 : 35 < 660) (he : Even 660) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 660 :=
  by refine ⟨7, 17, 157, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_661 (h35 : 35 < 661) (he : Even 661) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 661 :=
  absurd he (by decide)
private theorem exists_662 (h35 : 35 < 662) (he : Even 662) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 662 :=
  by refine ⟨7, 7, 107, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_663 (h35 : 35 < 663) (he : Even 663) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 663 :=
  absurd he (by decide)
private theorem exists_664 (h35 : 35 < 664) (he : Even 664) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 664 :=
  by refine ⟨7, 7, 151, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_665 (h35 : 35 < 665) (he : Even 665) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 665 :=
  absurd he (by decide)
private theorem exists_666 (h35 : 35 < 666) (he : Even 666) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 666 :=
  by refine ⟨7, 7, 131, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_667 (h35 : 35 < 667) (he : Even 667) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 667 :=
  absurd he (by decide)
private theorem exists_668 (h35 : 35 < 668) (he : Even 668) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 668 :=
  by refine ⟨7, 11, 151, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_669 (h35 : 35 < 669) (he : Even 669) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 669 :=
  absurd he (by decide)
private theorem exists_670 (h35 : 35 < 670) (he : Even 670) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 670 :=
  by refine ⟨7, 7, 157, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_671 (h35 : 35 < 671) (he : Even 671) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 671 :=
  absurd he (by decide)
private theorem exists_672 (h35 : 35 < 672) (he : Even 672) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 672 :=
  by refine ⟨7, 17, 107, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_673 (h35 : 35 < 673) (he : Even 673) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 673 :=
  absurd he (by decide)
private theorem exists_674 (h35 : 35 < 674) (he : Even 674) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 674 :=
  by refine ⟨7, 7, 229, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_675 (h35 : 35 < 675) (he : Even 675) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 675 :=
  absurd he (by decide)
private theorem exists_676 (h35 : 35 < 676) (he : Even 676) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 676 :=
  by refine ⟨7, 17, 131, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_677 (h35 : 35 < 677) (he : Even 677) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 677 :=
  absurd he (by decide)
private theorem exists_678 (h35 : 35 < 678) (he : Even 678) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 678 :=
  by refine ⟨7, 11, 229, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_679 (h35 : 35 < 679) (he : Even 679) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 679 :=
  absurd he (by decide)
private theorem exists_680 (h35 : 35 < 680) (he : Even 680) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 680 :=
  by refine ⟨7, 17, 157, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_681 (h35 : 35 < 681) (he : Even 681) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 681 :=
  absurd he (by decide)
private theorem exists_682 (h35 : 35 < 682) (he : Even 682) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 682 :=
  by refine ⟨7, 19, 157, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_683 (h35 : 35 < 683) (he : Even 683) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 683 :=
  absurd he (by decide)
private theorem exists_684 (h35 : 35 < 684) (he : Even 684) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 684 :=
  by refine ⟨7, 17, 229, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_685 (h35 : 35 < 685) (he : Even 685) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 685 :=
  absurd he (by decide)
private theorem exists_686 (h35 : 35 < 686) (he : Even 686) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 686 :=
  by refine ⟨7, 7, 131, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_687 (h35 : 35 < 687) (he : Even 687) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 687 :=
  absurd he (by decide)
private theorem exists_688 (h35 : 35 < 688) (he : Even 688) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 688 :=
  by refine ⟨7, 31, 151, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_689 (h35 : 35 < 689) (he : Even 689) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 689 :=
  absurd he (by decide)
private theorem exists_690 (h35 : 35 < 690) (he : Even 690) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 690 :=
  by refine ⟨7, 11, 131, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_691 (h35 : 35 < 691) (he : Even 691) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 691 :=
  absurd he (by decide)
private theorem exists_692 (h35 : 35 < 692) (he : Even 692) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 692 :=
  by refine ⟨7, 7, 157, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_693 (h35 : 35 < 693) (he : Even 693) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 693 :=
  absurd he (by decide)
private theorem exists_694 (h35 : 35 < 694) (he : Even 694) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 694 :=
  by refine ⟨7, 31, 157, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_695 (h35 : 35 < 695) (he : Even 695) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 695 :=
  absurd he (by decide)
private theorem exists_696 (h35 : 35 < 696) (he : Even 696) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 696 :=
  by refine ⟨7, 11, 157, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_697 (h35 : 35 < 697) (he : Even 697) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 697 :=
  absurd he (by decide)
private theorem exists_698 (h35 : 35 < 698) (he : Even 698) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 698 :=
  by refine ⟨7, 7, 317, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_699 (h35 : 35 < 699) (he : Even 699) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 699 :=
  absurd he (by decide)
private theorem exists_700 (h35 : 35 < 700) (he : Even 700) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 700 :=
  by refine ⟨7, 37, 157, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_701 (h35 : 35 < 701) (he : Even 701) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 701 :=
  absurd he (by decide)
private theorem exists_702 (h35 : 35 < 702) (he : Even 702) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 702 :=
  by refine ⟨7, 11, 317, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_703 (h35 : 35 < 703) (he : Even 703) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 703 :=
  absurd he (by decide)
private theorem exists_704 (h35 : 35 < 704) (he : Even 704) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 704 :=
  by refine ⟨7, 19, 157, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_705 (h35 : 35 < 705) (he : Even 705) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 705 :=
  absurd he (by decide)
private theorem exists_706 (h35 : 35 < 706) (he : Even 706) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 706 :=
  by refine ⟨7, 7, 151, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_707 (h35 : 35 < 707) (he : Even 707) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 707 :=
  absurd he (by decide)
private theorem exists_708 (h35 : 35 < 708) (he : Even 708) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 708 :=
  by refine ⟨7, 17, 317, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_709 (h35 : 35 < 709) (he : Even 709) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 709 :=
  absurd he (by decide)
private theorem exists_710 (h35 : 35 < 710) (he : Even 710) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 710 :=
  by refine ⟨7, 11, 151, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_711 (h35 : 35 < 711) (he : Even 711) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 711 :=
  absurd he (by decide)
private theorem exists_712 (h35 : 35 < 712) (he : Even 712) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 712 :=
  by refine ⟨7, 7, 157, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_713 (h35 : 35 < 713) (he : Even 713) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 713 :=
  absurd he (by decide)
private theorem exists_714 (h35 : 35 < 714) (he : Even 714) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 714 :=
  by refine ⟨7, 47, 229, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_715 (h35 : 35 < 715) (he : Even 715) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 715 :=
  absurd he (by decide)
private theorem exists_716 (h35 : 35 < 716) (he : Even 716) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 716 :=
  by refine ⟨7, 11, 157, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_717 (h35 : 35 < 717) (he : Even 717) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 717 :=
  absurd he (by decide)
private theorem exists_718 (h35 : 35 < 718) (he : Even 718) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 718 :=
  by refine ⟨7, 19, 151, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_719 (h35 : 35 < 719) (he : Even 719) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 719 :=
  absurd he (by decide)
private theorem exists_720 (h35 : 35 < 720) (he : Even 720) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 720 :=
  by refine ⟨7, 79, 317, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_721 (h35 : 35 < 721) (he : Even 721) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 721 :=
  absurd he (by decide)
private theorem exists_722 (h35 : 35 < 722) (he : Even 722) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 722 :=
  by refine ⟨7, 7, 229, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_723 (h35 : 35 < 723) (he : Even 723) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 723 :=
  absurd he (by decide)
private theorem exists_724 (h35 : 35 < 724) (he : Even 724) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 724 :=
  by refine ⟨7, 19, 157, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_725 (h35 : 35 < 725) (he : Even 725) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 725 :=
  absurd he (by decide)
private theorem exists_726 (h35 : 35 < 726) (he : Even 726) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 726 :=
  by refine ⟨7, 11, 229, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_727 (h35 : 35 < 727) (he : Even 727) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 727 :=
  absurd he (by decide)
private theorem exists_728 (h35 : 35 < 728) (he : Even 728) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 728 :=
  by refine ⟨7, 37, 317, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_729 (h35 : 35 < 729) (he : Even 729) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 729 :=
  absurd he (by decide)
private theorem exists_730 (h35 : 35 < 730) (he : Even 730) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 730 :=
  by refine ⟨7, 31, 151, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_731 (h35 : 35 < 731) (he : Even 731) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 731 :=
  absurd he (by decide)
private theorem exists_732 (h35 : 35 < 732) (he : Even 732) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 732 :=
  by refine ⟨7, 17, 229, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_733 (h35 : 35 < 733) (he : Even 733) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 733 :=
  absurd he (by decide)
private theorem exists_734 (h35 : 35 < 734) (he : Even 734) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 734 :=
  by refine ⟨7, 19, 229, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_735 (h35 : 35 < 735) (he : Even 735) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 735 :=
  absurd he (by decide)
private theorem exists_736 (h35 : 35 < 736) (he : Even 736) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 736 :=
  by refine ⟨7, 31, 157, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_737 (h35 : 35 < 737) (he : Even 737) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 737 :=
  absurd he (by decide)
private theorem exists_738 (h35 : 35 < 738) (he : Even 738) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 738 :=
  by refine ⟨7, 47, 317, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_739 (h35 : 35 < 739) (he : Even 739) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 739 :=
  absurd he (by decide)
private theorem exists_740 (h35 : 35 < 740) (he : Even 740) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 740 :=
  by refine ⟨7, 7, 317, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_741 (h35 : 35 < 741) (he : Even 741) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 741 :=
  absurd he (by decide)
private theorem exists_742 (h35 : 35 < 742) (he : Even 742) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 742 :=
  by refine ⟨7, 7, 229, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_743 (h35 : 35 < 743) (he : Even 743) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 743 :=
  absurd he (by decide)
private theorem exists_744 (h35 : 35 < 744) (he : Even 744) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 744 :=
  by refine ⟨7, 11, 317, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_745 (h35 : 35 < 745) (he : Even 745) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 745 :=
  absurd he (by decide)
private theorem exists_746 (h35 : 35 < 746) (he : Even 746) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 746 :=
  by refine ⟨7, 11, 229, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_747 (h35 : 35 < 747) (he : Even 747) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 747 :=
  absurd he (by decide)
private theorem exists_748 (h35 : 35 < 748) (he : Even 748) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 748 :=
  by refine ⟨7, 7, 367, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_749 (h35 : 35 < 749) (he : Even 749) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 749 :=
  absurd he (by decide)
private theorem exists_750 (h35 : 35 < 750) (he : Even 750) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 750 :=
  by refine ⟨7, 17, 317, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_601 h0 h1
  · exact exists_602 h0 h1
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_626 h0 h1
  · exact exists_627 h0 h1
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
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_651 h0 h1
  · exact exists_652 h0 h1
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
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_676 h0 h1
  · exact exists_677 h0 h1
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
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_701 h0 h1
  · exact exists_702 h0 h1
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_726 h0 h1
  · exact exists_727 h0 h1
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

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0 h1
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0 h1
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0 h1
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0 h1
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0 h1
  exact block_726_750 n h726 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → 35 < n → Even n → ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n

def H2 : Prop := ∀ n : ℕ, 750 < n → 35 < n → Even n → ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a230223_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a230223_R1_H2_R1_H2_R1_H2_R1
