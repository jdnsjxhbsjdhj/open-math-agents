import OMAReductions.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a098700.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 762 (cases in [613, 762]). -/

namespace OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a098700
private lemma ad_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : arithDeriv (p*q) = p + q := by
  have hpq : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  rw [Finset.sum_union (by simpa [Finset.disjoint_singleton] using hne), Finset.sum_singleton, Finset.sum_singleton, Nat.factorization_mul hp.ne_zero hq.ne_zero]
  simp [hp.factorization, hq.factorization, hne, hne.symm, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]
  omega

private lemma ad_sq {p : ℕ} (hp : p.Prime) : arithDeriv (p*p) = 2*p := by
  have hpq : p * p ≠ 0 := Nat.mul_ne_zero hp.ne_zero hp.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hp.ne_zero, hp.primeFactors]
  simp [Nat.factorization_mul hp.ne_zero hp.ne_zero, hp.factorization, Nat.mul_div_cancel _ hp.pos]

private theorem exists_613 (he : Even 613) :
    ∃ x : ℕ, arithDeriv x = 613 :=
  absurd he (by decide)
private theorem exists_614 (he : Even 614) :
    ∃ x : ℕ, arithDeriv x = 614 :=
  ⟨4249, by rw [show (4249:ℕ) = 7*607 by norm_num, ad_semiprime (p := 7) (q := 607) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_615 (he : Even 615) :
    ∃ x : ℕ, arithDeriv x = 615 :=
  absurd he (by decide)
private theorem exists_616 (he : Even 616) :
    ∃ x : ℕ, arithDeriv x = 616 :=
  ⟨1839, by rw [show (1839:ℕ) = 3*613 by norm_num, ad_semiprime (p := 3) (q := 613) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_617 (he : Even 617) :
    ∃ x : ℕ, arithDeriv x = 617 :=
  absurd he (by decide)
private theorem exists_618 (he : Even 618) :
    ∃ x : ℕ, arithDeriv x = 618 :=
  ⟨3065, by rw [show (3065:ℕ) = 5*613 by norm_num, ad_semiprime (p := 5) (q := 613) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_619 (he : Even 619) :
    ∃ x : ℕ, arithDeriv x = 619 :=
  absurd he (by decide)
private theorem exists_620 (he : Even 620) :
    ∃ x : ℕ, arithDeriv x = 620 :=
  ⟨1851, by rw [show (1851:ℕ) = 3*617 by norm_num, ad_semiprime (p := 3) (q := 617) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_621 (he : Even 621) :
    ∃ x : ℕ, arithDeriv x = 621 :=
  absurd he (by decide)
private theorem exists_622 (he : Even 622) :
    ∃ x : ℕ, arithDeriv x = 622 :=
  ⟨1857, by rw [show (1857:ℕ) = 3*619 by norm_num, ad_semiprime (p := 3) (q := 619) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_623 (he : Even 623) :
    ∃ x : ℕ, arithDeriv x = 623 :=
  absurd he (by decide)
private theorem exists_624 (he : Even 624) :
    ∃ x : ℕ, arithDeriv x = 624 :=
  ⟨3095, by rw [show (3095:ℕ) = 5*619 by norm_num, ad_semiprime (p := 5) (q := 619) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_625 (he : Even 625) :
    ∃ x : ℕ, arithDeriv x = 625 :=
  absurd he (by decide)
private theorem exists_626 (he : Even 626) :
    ∃ x : ℕ, arithDeriv x = 626 :=
  ⟨4333, by rw [show (4333:ℕ) = 7*619 by norm_num, ad_semiprime (p := 7) (q := 619) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_627 (he : Even 627) :
    ∃ x : ℕ, arithDeriv x = 627 :=
  absurd he (by decide)
private theorem exists_628 (he : Even 628) :
    ∃ x : ℕ, arithDeriv x = 628 :=
  ⟨6787, by rw [show (6787:ℕ) = 11*617 by norm_num, ad_semiprime (p := 11) (q := 617) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_629 (he : Even 629) :
    ∃ x : ℕ, arithDeriv x = 629 :=
  absurd he (by decide)
private theorem exists_630 (he : Even 630) :
    ∃ x : ℕ, arithDeriv x = 630 :=
  ⟨6809, by rw [show (6809:ℕ) = 11*619 by norm_num, ad_semiprime (p := 11) (q := 619) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_631 (he : Even 631) :
    ∃ x : ℕ, arithDeriv x = 631 :=
  absurd he (by decide)
private theorem exists_632 (he : Even 632) :
    ∃ x : ℕ, arithDeriv x = 632 :=
  ⟨8047, by rw [show (8047:ℕ) = 13*619 by norm_num, ad_semiprime (p := 13) (q := 619) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_633 (he : Even 633) :
    ∃ x : ℕ, arithDeriv x = 633 :=
  absurd he (by decide)
private theorem exists_634 (he : Even 634) :
    ∃ x : ℕ, arithDeriv x = 634 :=
  ⟨1893, by rw [show (1893:ℕ) = 3*631 by norm_num, ad_semiprime (p := 3) (q := 631) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_635 (he : Even 635) :
    ∃ x : ℕ, arithDeriv x = 635 :=
  absurd he (by decide)
private theorem exists_636 (he : Even 636) :
    ∃ x : ℕ, arithDeriv x = 636 :=
  ⟨3155, by rw [show (3155:ℕ) = 5*631 by norm_num, ad_semiprime (p := 5) (q := 631) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_637 (he : Even 637) :
    ∃ x : ℕ, arithDeriv x = 637 :=
  absurd he (by decide)
private theorem exists_638 (he : Even 638) :
    ∃ x : ℕ, arithDeriv x = 638 :=
  ⟨4417, by rw [show (4417:ℕ) = 7*631 by norm_num, ad_semiprime (p := 7) (q := 631) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_639 (he : Even 639) :
    ∃ x : ℕ, arithDeriv x = 639 :=
  absurd he (by decide)
private theorem exists_640 (he : Even 640) :
    ∃ x : ℕ, arithDeriv x = 640 :=
  ⟨14191, by rw [show (14191:ℕ) = 23*617 by norm_num, ad_semiprime (p := 23) (q := 617) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_641 (he : Even 641) :
    ∃ x : ℕ, arithDeriv x = 641 :=
  absurd he (by decide)
private theorem exists_642 (he : Even 642) :
    ∃ x : ℕ, arithDeriv x = 642 :=
  ⟨6941, by rw [show (6941:ℕ) = 11*631 by norm_num, ad_semiprime (p := 11) (q := 631) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_643 (he : Even 643) :
    ∃ x : ℕ, arithDeriv x = 643 :=
  absurd he (by decide)
private theorem exists_644 (he : Even 644) :
    ∃ x : ℕ, arithDeriv x = 644 :=
  ⟨1923, by rw [show (1923:ℕ) = 3*641 by norm_num, ad_semiprime (p := 3) (q := 641) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_645 (he : Even 645) :
    ∃ x : ℕ, arithDeriv x = 645 :=
  absurd he (by decide)
private theorem exists_646 (he : Even 646) :
    ∃ x : ℕ, arithDeriv x = 646 :=
  ⟨1929, by rw [show (1929:ℕ) = 3*643 by norm_num, ad_semiprime (p := 3) (q := 643) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_647 (he : Even 647) :
    ∃ x : ℕ, arithDeriv x = 647 :=
  absurd he (by decide)
private theorem exists_648 (he : Even 648) :
    ∃ x : ℕ, arithDeriv x = 648 :=
  ⟨3215, by rw [show (3215:ℕ) = 5*643 by norm_num, ad_semiprime (p := 5) (q := 643) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_649 (he : Even 649) :
    ∃ x : ℕ, arithDeriv x = 649 :=
  absurd he (by decide)
private theorem exists_650 (he : Even 650) :
    ∃ x : ℕ, arithDeriv x = 650 :=
  ⟨1941, by rw [show (1941:ℕ) = 3*647 by norm_num, ad_semiprime (p := 3) (q := 647) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_651 (he : Even 651) :
    ∃ x : ℕ, arithDeriv x = 651 :=
  absurd he (by decide)
private theorem exists_652 (he : Even 652) :
    ∃ x : ℕ, arithDeriv x = 652 :=
  ⟨3235, by rw [show (3235:ℕ) = 5*647 by norm_num, ad_semiprime (p := 5) (q := 647) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_653 (he : Even 653) :
    ∃ x : ℕ, arithDeriv x = 653 :=
  absurd he (by decide)
private theorem exists_654 (he : Even 654) :
    ∃ x : ℕ, arithDeriv x = 654 :=
  ⟨4529, by rw [show (4529:ℕ) = 7*647 by norm_num, ad_semiprime (p := 7) (q := 647) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_655 (he : Even 655) :
    ∃ x : ℕ, arithDeriv x = 655 :=
  absurd he (by decide)
private theorem exists_656 (he : Even 656) :
    ∃ x : ℕ, arithDeriv x = 656 :=
  ⟨1959, by rw [show (1959:ℕ) = 3*653 by norm_num, ad_semiprime (p := 3) (q := 653) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_657 (he : Even 657) :
    ∃ x : ℕ, arithDeriv x = 657 :=
  absurd he (by decide)
private theorem exists_658 (he : Even 658) :
    ∃ x : ℕ, arithDeriv x = 658 :=
  ⟨3265, by rw [show (3265:ℕ) = 5*653 by norm_num, ad_semiprime (p := 5) (q := 653) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_659 (he : Even 659) :
    ∃ x : ℕ, arithDeriv x = 659 :=
  absurd he (by decide)
private theorem exists_660 (he : Even 660) :
    ∃ x : ℕ, arithDeriv x = 660 :=
  ⟨4571, by rw [show (4571:ℕ) = 7*653 by norm_num, ad_semiprime (p := 7) (q := 653) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_661 (he : Even 661) :
    ∃ x : ℕ, arithDeriv x = 661 :=
  absurd he (by decide)
private theorem exists_662 (he : Even 662) :
    ∃ x : ℕ, arithDeriv x = 662 :=
  ⟨1977, by rw [show (1977:ℕ) = 3*659 by norm_num, ad_semiprime (p := 3) (q := 659) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_663 (he : Even 663) :
    ∃ x : ℕ, arithDeriv x = 663 :=
  absurd he (by decide)
private theorem exists_664 (he : Even 664) :
    ∃ x : ℕ, arithDeriv x = 664 :=
  ⟨1983, by rw [show (1983:ℕ) = 3*661 by norm_num, ad_semiprime (p := 3) (q := 661) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_665 (he : Even 665) :
    ∃ x : ℕ, arithDeriv x = 665 :=
  absurd he (by decide)
private theorem exists_666 (he : Even 666) :
    ∃ x : ℕ, arithDeriv x = 666 :=
  ⟨3305, by rw [show (3305:ℕ) = 5*661 by norm_num, ad_semiprime (p := 5) (q := 661) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_667 (he : Even 667) :
    ∃ x : ℕ, arithDeriv x = 667 :=
  absurd he (by decide)
private theorem exists_668 (he : Even 668) :
    ∃ x : ℕ, arithDeriv x = 668 :=
  ⟨4627, by rw [show (4627:ℕ) = 7*661 by norm_num, ad_semiprime (p := 7) (q := 661) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_669 (he : Even 669) :
    ∃ x : ℕ, arithDeriv x = 669 :=
  absurd he (by decide)
private theorem exists_670 (he : Even 670) :
    ∃ x : ℕ, arithDeriv x = 670 :=
  ⟨7249, by rw [show (7249:ℕ) = 11*659 by norm_num, ad_semiprime (p := 11) (q := 659) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_671 (he : Even 671) :
    ∃ x : ℕ, arithDeriv x = 671 :=
  absurd he (by decide)
private theorem exists_672 (he : Even 672) :
    ∃ x : ℕ, arithDeriv x = 672 :=
  ⟨7271, by rw [show (7271:ℕ) = 11*661 by norm_num, ad_semiprime (p := 11) (q := 661) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_673 (he : Even 673) :
    ∃ x : ℕ, arithDeriv x = 673 :=
  absurd he (by decide)
private theorem exists_674 (he : Even 674) :
    ∃ x : ℕ, arithDeriv x = 674 :=
  ⟨8593, by rw [show (8593:ℕ) = 13*661 by norm_num, ad_semiprime (p := 13) (q := 661) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_675 (he : Even 675) :
    ∃ x : ℕ, arithDeriv x = 675 :=
  absurd he (by decide)
private theorem exists_676 (he : Even 676) :
    ∃ x : ℕ, arithDeriv x = 676 :=
  ⟨2019, by rw [show (2019:ℕ) = 3*673 by norm_num, ad_semiprime (p := 3) (q := 673) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_677 (he : Even 677) :
    ∃ x : ℕ, arithDeriv x = 677 :=
  absurd he (by decide)
private theorem exists_678 (he : Even 678) :
    ∃ x : ℕ, arithDeriv x = 678 :=
  ⟨3365, by rw [show (3365:ℕ) = 5*673 by norm_num, ad_semiprime (p := 5) (q := 673) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_679 (he : Even 679) :
    ∃ x : ℕ, arithDeriv x = 679 :=
  absurd he (by decide)
private theorem exists_680 (he : Even 680) :
    ∃ x : ℕ, arithDeriv x = 680 :=
  ⟨2031, by rw [show (2031:ℕ) = 3*677 by norm_num, ad_semiprime (p := 3) (q := 677) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_681 (he : Even 681) :
    ∃ x : ℕ, arithDeriv x = 681 :=
  absurd he (by decide)
private theorem exists_682 (he : Even 682) :
    ∃ x : ℕ, arithDeriv x = 682 :=
  ⟨3385, by rw [show (3385:ℕ) = 5*677 by norm_num, ad_semiprime (p := 5) (q := 677) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_683 (he : Even 683) :
    ∃ x : ℕ, arithDeriv x = 683 :=
  absurd he (by decide)
private theorem exists_684 (he : Even 684) :
    ∃ x : ℕ, arithDeriv x = 684 :=
  ⟨4739, by rw [show (4739:ℕ) = 7*677 by norm_num, ad_semiprime (p := 7) (q := 677) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_685 (he : Even 685) :
    ∃ x : ℕ, arithDeriv x = 685 :=
  absurd he (by decide)
private theorem exists_686 (he : Even 686) :
    ∃ x : ℕ, arithDeriv x = 686 :=
  ⟨2049, by rw [show (2049:ℕ) = 3*683 by norm_num, ad_semiprime (p := 3) (q := 683) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_687 (he : Even 687) :
    ∃ x : ℕ, arithDeriv x = 687 :=
  absurd he (by decide)
private theorem exists_688 (he : Even 688) :
    ∃ x : ℕ, arithDeriv x = 688 :=
  ⟨3415, by rw [show (3415:ℕ) = 5*683 by norm_num, ad_semiprime (p := 5) (q := 683) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_689 (he : Even 689) :
    ∃ x : ℕ, arithDeriv x = 689 :=
  absurd he (by decide)
private theorem exists_690 (he : Even 690) :
    ∃ x : ℕ, arithDeriv x = 690 :=
  ⟨4781, by rw [show (4781:ℕ) = 7*683 by norm_num, ad_semiprime (p := 7) (q := 683) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_691 (he : Even 691) :
    ∃ x : ℕ, arithDeriv x = 691 :=
  absurd he (by decide)
private theorem exists_692 (he : Even 692) :
    ∃ x : ℕ, arithDeriv x = 692 :=
  ⟨12787, by rw [show (12787:ℕ) = 19*673 by norm_num, ad_semiprime (p := 19) (q := 673) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_693 (he : Even 693) :
    ∃ x : ℕ, arithDeriv x = 693 :=
  absurd he (by decide)
private theorem exists_694 (he : Even 694) :
    ∃ x : ℕ, arithDeriv x = 694 :=
  ⟨2073, by rw [show (2073:ℕ) = 3*691 by norm_num, ad_semiprime (p := 3) (q := 691) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_695 (he : Even 695) :
    ∃ x : ℕ, arithDeriv x = 695 :=
  absurd he (by decide)
private theorem exists_696 (he : Even 696) :
    ∃ x : ℕ, arithDeriv x = 696 :=
  ⟨3455, by rw [show (3455:ℕ) = 5*691 by norm_num, ad_semiprime (p := 5) (q := 691) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_697 (he : Even 697) :
    ∃ x : ℕ, arithDeriv x = 697 :=
  absurd he (by decide)
private theorem exists_698 (he : Even 698) :
    ∃ x : ℕ, arithDeriv x = 698 :=
  ⟨4837, by rw [show (4837:ℕ) = 7*691 by norm_num, ad_semiprime (p := 7) (q := 691) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_699 (he : Even 699) :
    ∃ x : ℕ, arithDeriv x = 699 :=
  absurd he (by decide)
private theorem exists_700 (he : Even 700) :
    ∃ x : ℕ, arithDeriv x = 700 :=
  ⟨11611, by rw [show (11611:ℕ) = 17*683 by norm_num, ad_semiprime (p := 17) (q := 683) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_701 (he : Even 701) :
    ∃ x : ℕ, arithDeriv x = 701 :=
  absurd he (by decide)
private theorem exists_702 (he : Even 702) :
    ∃ x : ℕ, arithDeriv x = 702 :=
  ⟨7601, by rw [show (7601:ℕ) = 11*691 by norm_num, ad_semiprime (p := 11) (q := 691) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_703 (he : Even 703) :
    ∃ x : ℕ, arithDeriv x = 703 :=
  absurd he (by decide)
private theorem exists_704 (he : Even 704) :
    ∃ x : ℕ, arithDeriv x = 704 :=
  ⟨2103, by rw [show (2103:ℕ) = 3*701 by norm_num, ad_semiprime (p := 3) (q := 701) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_705 (he : Even 705) :
    ∃ x : ℕ, arithDeriv x = 705 :=
  absurd he (by decide)
private theorem exists_706 (he : Even 706) :
    ∃ x : ℕ, arithDeriv x = 706 :=
  ⟨3505, by rw [show (3505:ℕ) = 5*701 by norm_num, ad_semiprime (p := 5) (q := 701) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_707 (he : Even 707) :
    ∃ x : ℕ, arithDeriv x = 707 :=
  absurd he (by decide)
private theorem exists_708 (he : Even 708) :
    ∃ x : ℕ, arithDeriv x = 708 :=
  ⟨4907, by rw [show (4907:ℕ) = 7*701 by norm_num, ad_semiprime (p := 7) (q := 701) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_709 (he : Even 709) :
    ∃ x : ℕ, arithDeriv x = 709 :=
  absurd he (by decide)
private theorem exists_710 (he : Even 710) :
    ∃ x : ℕ, arithDeriv x = 710 :=
  ⟨13129, by rw [show (13129:ℕ) = 19*691 by norm_num, ad_semiprime (p := 19) (q := 691) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_711 (he : Even 711) :
    ∃ x : ℕ, arithDeriv x = 711 :=
  absurd he (by decide)
private theorem exists_712 (he : Even 712) :
    ∃ x : ℕ, arithDeriv x = 712 :=
  ⟨2127, by rw [show (2127:ℕ) = 3*709 by norm_num, ad_semiprime (p := 3) (q := 709) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_713 (he : Even 713) :
    ∃ x : ℕ, arithDeriv x = 713 :=
  absurd he (by decide)
private theorem exists_714 (he : Even 714) :
    ∃ x : ℕ, arithDeriv x = 714 :=
  ⟨3545, by rw [show (3545:ℕ) = 5*709 by norm_num, ad_semiprime (p := 5) (q := 709) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_715 (he : Even 715) :
    ∃ x : ℕ, arithDeriv x = 715 :=
  absurd he (by decide)
private theorem exists_716 (he : Even 716) :
    ∃ x : ℕ, arithDeriv x = 716 :=
  ⟨4963, by rw [show (4963:ℕ) = 7*709 by norm_num, ad_semiprime (p := 7) (q := 709) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_717 (he : Even 717) :
    ∃ x : ℕ, arithDeriv x = 717 :=
  absurd he (by decide)
private theorem exists_718 (he : Even 718) :
    ∃ x : ℕ, arithDeriv x = 718 :=
  ⟨11917, by rw [show (11917:ℕ) = 17*701 by norm_num, ad_semiprime (p := 17) (q := 701) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_719 (he : Even 719) :
    ∃ x : ℕ, arithDeriv x = 719 :=
  absurd he (by decide)
private theorem exists_720 (he : Even 720) :
    ∃ x : ℕ, arithDeriv x = 720 :=
  ⟨7799, by rw [show (7799:ℕ) = 11*709 by norm_num, ad_semiprime (p := 11) (q := 709) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_721 (he : Even 721) :
    ∃ x : ℕ, arithDeriv x = 721 :=
  absurd he (by decide)
private theorem exists_722 (he : Even 722) :
    ∃ x : ℕ, arithDeriv x = 722 :=
  ⟨2157, by rw [show (2157:ℕ) = 3*719 by norm_num, ad_semiprime (p := 3) (q := 719) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_723 (he : Even 723) :
    ∃ x : ℕ, arithDeriv x = 723 :=
  absurd he (by decide)
private theorem exists_724 (he : Even 724) :
    ∃ x : ℕ, arithDeriv x = 724 :=
  ⟨3595, by rw [show (3595:ℕ) = 5*719 by norm_num, ad_semiprime (p := 5) (q := 719) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_725 (he : Even 725) :
    ∃ x : ℕ, arithDeriv x = 725 :=
  absurd he (by decide)
private theorem exists_726 (he : Even 726) :
    ∃ x : ℕ, arithDeriv x = 726 :=
  ⟨5033, by rw [show (5033:ℕ) = 7*719 by norm_num, ad_semiprime (p := 7) (q := 719) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_727 (he : Even 727) :
    ∃ x : ℕ, arithDeriv x = 727 :=
  absurd he (by decide)
private theorem exists_728 (he : Even 728) :
    ∃ x : ℕ, arithDeriv x = 728 :=
  ⟨13471, by rw [show (13471:ℕ) = 19*709 by norm_num, ad_semiprime (p := 19) (q := 709) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_729 (he : Even 729) :
    ∃ x : ℕ, arithDeriv x = 729 :=
  absurd he (by decide)
private theorem exists_730 (he : Even 730) :
    ∃ x : ℕ, arithDeriv x = 730 :=
  ⟨2181, by rw [show (2181:ℕ) = 3*727 by norm_num, ad_semiprime (p := 3) (q := 727) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_731 (he : Even 731) :
    ∃ x : ℕ, arithDeriv x = 731 :=
  absurd he (by decide)
private theorem exists_732 (he : Even 732) :
    ∃ x : ℕ, arithDeriv x = 732 :=
  ⟨3635, by rw [show (3635:ℕ) = 5*727 by norm_num, ad_semiprime (p := 5) (q := 727) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_733 (he : Even 733) :
    ∃ x : ℕ, arithDeriv x = 733 :=
  absurd he (by decide)
private theorem exists_734 (he : Even 734) :
    ∃ x : ℕ, arithDeriv x = 734 :=
  ⟨5089, by rw [show (5089:ℕ) = 7*727 by norm_num, ad_semiprime (p := 7) (q := 727) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_735 (he : Even 735) :
    ∃ x : ℕ, arithDeriv x = 735 :=
  absurd he (by decide)
private theorem exists_736 (he : Even 736) :
    ∃ x : ℕ, arithDeriv x = 736 :=
  ⟨2199, by rw [show (2199:ℕ) = 3*733 by norm_num, ad_semiprime (p := 3) (q := 733) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_737 (he : Even 737) :
    ∃ x : ℕ, arithDeriv x = 737 :=
  absurd he (by decide)
private theorem exists_738 (he : Even 738) :
    ∃ x : ℕ, arithDeriv x = 738 :=
  ⟨3665, by rw [show (3665:ℕ) = 5*733 by norm_num, ad_semiprime (p := 5) (q := 733) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_739 (he : Even 739) :
    ∃ x : ℕ, arithDeriv x = 739 :=
  absurd he (by decide)
private theorem exists_740 (he : Even 740) :
    ∃ x : ℕ, arithDeriv x = 740 :=
  ⟨5131, by rw [show (5131:ℕ) = 7*733 by norm_num, ad_semiprime (p := 7) (q := 733) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_741 (he : Even 741) :
    ∃ x : ℕ, arithDeriv x = 741 :=
  absurd he (by decide)
private theorem exists_742 (he : Even 742) :
    ∃ x : ℕ, arithDeriv x = 742 :=
  ⟨2217, by rw [show (2217:ℕ) = 3*739 by norm_num, ad_semiprime (p := 3) (q := 739) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_743 (he : Even 743) :
    ∃ x : ℕ, arithDeriv x = 743 :=
  absurd he (by decide)
private theorem exists_744 (he : Even 744) :
    ∃ x : ℕ, arithDeriv x = 744 :=
  ⟨3695, by rw [show (3695:ℕ) = 5*739 by norm_num, ad_semiprime (p := 5) (q := 739) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_745 (he : Even 745) :
    ∃ x : ℕ, arithDeriv x = 745 :=
  absurd he (by decide)
private theorem exists_746 (he : Even 746) :
    ∃ x : ℕ, arithDeriv x = 746 :=
  ⟨2229, by rw [show (2229:ℕ) = 3*743 by norm_num, ad_semiprime (p := 3) (q := 743) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_747 (he : Even 747) :
    ∃ x : ℕ, arithDeriv x = 747 :=
  absurd he (by decide)
private theorem exists_748 (he : Even 748) :
    ∃ x : ℕ, arithDeriv x = 748 :=
  ⟨3715, by rw [show (3715:ℕ) = 5*743 by norm_num, ad_semiprime (p := 5) (q := 743) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_749 (he : Even 749) :
    ∃ x : ℕ, arithDeriv x = 749 :=
  absurd he (by decide)
private theorem exists_750 (he : Even 750) :
    ∃ x : ℕ, arithDeriv x = 750 :=
  ⟨5201, by rw [show (5201:ℕ) = 7*743 by norm_num, ad_semiprime (p := 7) (q := 743) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_751 (he : Even 751) :
    ∃ x : ℕ, arithDeriv x = 751 :=
  absurd he (by decide)
private theorem exists_752 (he : Even 752) :
    ∃ x : ℕ, arithDeriv x = 752 :=
  ⟨9607, by rw [show (9607:ℕ) = 13*739 by norm_num, ad_semiprime (p := 13) (q := 739) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_753 (he : Even 753) :
    ∃ x : ℕ, arithDeriv x = 753 :=
  absurd he (by decide)
private theorem exists_754 (he : Even 754) :
    ∃ x : ℕ, arithDeriv x = 754 :=
  ⟨2253, by rw [show (2253:ℕ) = 3*751 by norm_num, ad_semiprime (p := 3) (q := 751) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_755 (he : Even 755) :
    ∃ x : ℕ, arithDeriv x = 755 :=
  absurd he (by decide)
private theorem exists_756 (he : Even 756) :
    ∃ x : ℕ, arithDeriv x = 756 :=
  ⟨3755, by rw [show (3755:ℕ) = 5*751 by norm_num, ad_semiprime (p := 5) (q := 751) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_757 (he : Even 757) :
    ∃ x : ℕ, arithDeriv x = 757 :=
  absurd he (by decide)
private theorem exists_758 (he : Even 758) :
    ∃ x : ℕ, arithDeriv x = 758 :=
  ⟨5257, by rw [show (5257:ℕ) = 7*751 by norm_num, ad_semiprime (p := 7) (q := 751) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_759 (he : Even 759) :
    ∃ x : ℕ, arithDeriv x = 759 :=
  absurd he (by decide)
private theorem exists_760 (he : Even 760) :
    ∃ x : ℕ, arithDeriv x = 760 :=
  ⟨2271, by rw [show (2271:ℕ) = 3*757 by norm_num, ad_semiprime (p := 3) (q := 757) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_761 (he : Even 761) :
    ∃ x : ℕ, arithDeriv x = 761 :=
  absurd he (by decide)
private theorem exists_762 (he : Even 762) :
    ∃ x : ℕ, arithDeriv x = 762 :=
  ⟨3785, by rw [show (3785:ℕ) = 5*757 by norm_num, ad_semiprime (p := 5) (q := 757) (by norm_num) (by norm_num) (by norm_num)]⟩

private theorem block_613_637 (k : ℕ) (hlo : 613 ≤ k) (hhi : k ≤ 637) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
private theorem block_638_662 (k : ℕ) (hlo : 638 ≤ k) (hhi : k ≤ 662) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
private theorem block_663_687 (k : ℕ) (hlo : 663 ≤ k) (hhi : k ≤ 687) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
private theorem block_688_712 (k : ℕ) (hlo : 688 ≤ k) (hhi : k ≤ 712) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
private theorem block_713_737 (k : ℕ) (hlo : 713 ≤ k) (hhi : k ≤ 737) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
private theorem block_738_762 (k : ℕ) (hlo : 738 ≤ k) (hhi : k ≤ 762) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_759 h0
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0

private theorem of_range (k : ℕ) (hlo : 613 ≤ k) (hN : k ≤ 762) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  rcases Nat.lt_or_ge k 638 with h638 | h638
  · exact block_613_637 k hlo (Nat.lt_succ_iff.mp h638) h0
  rcases Nat.lt_or_ge k 663 with h663 | h663
  · exact block_638_662 k h638 (Nat.lt_succ_iff.mp h663) h0
  rcases Nat.lt_or_ge k 688 with h688 | h688
  · exact block_663_687 k h663 (Nat.lt_succ_iff.mp h688) h0
  rcases Nat.lt_or_ge k 713 with h713 | h713
  · exact block_688_712 k h688 (Nat.lt_succ_iff.mp h713) h0
  rcases Nat.lt_or_ge k 738 with h738 | h738
  · exact block_713_737 k h713 (Nat.lt_succ_iff.mp h738) h0
  exact block_738_762 k h738 hN h0

def H1 : Prop := ∀ k : ℕ, 612 < k → k ≤ 762 → Even k → ∃ x : ℕ, arithDeriv x = k

def H2 : Prop := ∀ k : ℕ, 762 < k → Even k → ∃ x : ℕ, arithDeriv x = k

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 613 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 762
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
