import OMAReductions.R_oeis_a185091_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a185091.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a185091_R1_H2_R1_H2_R1

open OMA.S_oeis_a185091

private theorem exists_601 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 601 - 1 = 2 * p + q :=
  ⟨7, 1187, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_602 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 602 - 1 = 2 * p + q :=
  ⟨1, 1201, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_603 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 603 - 1 = 2 * p + q :=
  ⟨2, 1201, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_604 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 604 - 1 = 2 * p + q :=
  ⟨3, 1201, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_605 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 605 - 1 = 2 * p + q :=
  ⟨11, 1187, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_606 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 606 - 1 = 2 * p + q :=
  ⟨5, 1201, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_607 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 607 - 1 = 2 * p + q :=
  ⟨13, 1187, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_608 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 608 - 1 = 2 * p + q :=
  ⟨1, 1213, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_609 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 609 - 1 = 2 * p + q :=
  ⟨2, 1213, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_610 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 610 - 1 = 2 * p + q :=
  ⟨1, 1217, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_611 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 611 - 1 = 2 * p + q :=
  ⟨2, 1217, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_612 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 612 - 1 = 2 * p + q :=
  ⟨3, 1217, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_613 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 613 - 1 = 2 * p + q :=
  ⟨1, 1223, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_614 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 614 - 1 = 2 * p + q :=
  ⟨2, 1223, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_615 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 615 - 1 = 2 * p + q :=
  ⟨3, 1223, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_616 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 616 - 1 = 2 * p + q :=
  ⟨1, 1229, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_617 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 617 - 1 = 2 * p + q :=
  ⟨1, 1231, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_618 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 618 - 1 = 2 * p + q :=
  ⟨2, 1231, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_619 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 619 - 1 = 2 * p + q :=
  ⟨3, 1231, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_620 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 620 - 1 = 2 * p + q :=
  ⟨1, 1237, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_621 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 621 - 1 = 2 * p + q :=
  ⟨2, 1237, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_622 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 622 - 1 = 2 * p + q :=
  ⟨3, 1237, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_623 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 623 - 1 = 2 * p + q :=
  ⟨7, 1231, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_624 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 624 - 1 = 2 * p + q :=
  ⟨5, 1237, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_625 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 625 - 1 = 2 * p + q :=
  ⟨13, 1223, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_626 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 626 - 1 = 2 * p + q :=
  ⟨1, 1249, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_627 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 627 - 1 = 2 * p + q :=
  ⟨2, 1249, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_628 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 628 - 1 = 2 * p + q :=
  ⟨3, 1249, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_629 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 629 - 1 = 2 * p + q :=
  ⟨13, 1231, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_630 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 630 - 1 = 2 * p + q :=
  ⟨5, 1249, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_631 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 631 - 1 = 2 * p + q :=
  ⟨1, 1259, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_632 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 632 - 1 = 2 * p + q :=
  ⟨2, 1259, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_633 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 633 - 1 = 2 * p + q :=
  ⟨3, 1259, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_634 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 634 - 1 = 2 * p + q :=
  ⟨19, 1229, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_635 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 635 - 1 = 2 * p + q :=
  ⟨5, 1259, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_636 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 636 - 1 = 2 * p + q :=
  ⟨11, 1249, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_637 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 637 - 1 = 2 * p + q :=
  ⟨7, 1259, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_638 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 638 - 1 = 2 * p + q :=
  ⟨13, 1249, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_639 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 639 - 1 = 2 * p + q :=
  ⟨23, 1231, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_640 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 640 - 1 = 2 * p + q :=
  ⟨1, 1277, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_641 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 641 - 1 = 2 * p + q :=
  ⟨1, 1279, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_642 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 642 - 1 = 2 * p + q :=
  ⟨2, 1279, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_643 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 643 - 1 = 2 * p + q :=
  ⟨1, 1283, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_644 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 644 - 1 = 2 * p + q :=
  ⟨2, 1283, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_645 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 645 - 1 = 2 * p + q :=
  ⟨3, 1283, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_646 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 646 - 1 = 2 * p + q :=
  ⟨1, 1289, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_647 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 647 - 1 = 2 * p + q :=
  ⟨1, 1291, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_648 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 648 - 1 = 2 * p + q :=
  ⟨2, 1291, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_649 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 649 - 1 = 2 * p + q :=
  ⟨3, 1291, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_650 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 650 - 1 = 2 * p + q :=
  ⟨1, 1297, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_651 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 651 - 1 = 2 * p + q :=
  ⟨2, 1297, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_652 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 652 - 1 = 2 * p + q :=
  ⟨1, 1301, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_653 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 653 - 1 = 2 * p + q :=
  ⟨1, 1303, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_654 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 654 - 1 = 2 * p + q :=
  ⟨2, 1303, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_655 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 655 - 1 = 2 * p + q :=
  ⟨1, 1307, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_656 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 656 - 1 = 2 * p + q :=
  ⟨2, 1307, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_657 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 657 - 1 = 2 * p + q :=
  ⟨3, 1307, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_658 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 658 - 1 = 2 * p + q :=
  ⟨7, 1301, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_659 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 659 - 1 = 2 * p + q :=
  ⟨5, 1307, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_660 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 660 - 1 = 2 * p + q :=
  ⟨11, 1297, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_661 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 661 - 1 = 2 * p + q :=
  ⟨1, 1319, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_662 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 662 - 1 = 2 * p + q :=
  ⟨1, 1321, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_663 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 663 - 1 = 2 * p + q :=
  ⟨2, 1321, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_664 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 664 - 1 = 2 * p + q :=
  ⟨3, 1321, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_665 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 665 - 1 = 2 * p + q :=
  ⟨1, 1327, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_666 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 666 - 1 = 2 * p + q :=
  ⟨2, 1327, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_667 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 667 - 1 = 2 * p + q :=
  ⟨3, 1327, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_668 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 668 - 1 = 2 * p + q :=
  ⟨7, 1321, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_669 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 669 - 1 = 2 * p + q :=
  ⟨5, 1327, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_670 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 670 - 1 = 2 * p + q :=
  ⟨19, 1301, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_671 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 671 - 1 = 2 * p + q :=
  ⟨7, 1327, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_672 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 672 - 1 = 2 * p + q :=
  ⟨11, 1321, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_673 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 673 - 1 = 2 * p + q :=
  ⟨13, 1319, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_674 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 674 - 1 = 2 * p + q :=
  ⟨13, 1321, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_675 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 675 - 1 = 2 * p + q :=
  ⟨11, 1327, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_676 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 676 - 1 = 2 * p + q :=
  ⟨31, 1289, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_677 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 677 - 1 = 2 * p + q :=
  ⟨13, 1327, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_678 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 678 - 1 = 2 * p + q :=
  ⟨17, 1321, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_679 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 679 - 1 = 2 * p + q :=
  ⟨19, 1319, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_680 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 680 - 1 = 2 * p + q :=
  ⟨19, 1321, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_681 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 681 - 1 = 2 * p + q :=
  ⟨17, 1327, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_682 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 682 - 1 = 2 * p + q :=
  ⟨1, 1361, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_683 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 683 - 1 = 2 * p + q :=
  ⟨2, 1361, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_684 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 684 - 1 = 2 * p + q :=
  ⟨3, 1361, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_685 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 685 - 1 = 2 * p + q :=
  ⟨1, 1367, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_686 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 686 - 1 = 2 * p + q :=
  ⟨2, 1367, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_687 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 687 - 1 = 2 * p + q :=
  ⟨3, 1367, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_688 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 688 - 1 = 2 * p + q :=
  ⟨1, 1373, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_689 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 689 - 1 = 2 * p + q :=
  ⟨2, 1373, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_690 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 690 - 1 = 2 * p + q :=
  ⟨3, 1373, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_691 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 691 - 1 = 2 * p + q :=
  ⟨7, 1367, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_692 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 692 - 1 = 2 * p + q :=
  ⟨1, 1381, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_693 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 693 - 1 = 2 * p + q :=
  ⟨2, 1381, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_694 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 694 - 1 = 2 * p + q :=
  ⟨3, 1381, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_695 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 695 - 1 = 2 * p + q :=
  ⟨11, 1367, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_696 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 696 - 1 = 2 * p + q :=
  ⟨5, 1381, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_697 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 697 - 1 = 2 * p + q :=
  ⟨13, 1367, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_698 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 698 - 1 = 2 * p + q :=
  ⟨7, 1381, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_699 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 699 - 1 = 2 * p + q :=
  ⟨47, 1303, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_700 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 700 - 1 = 2 * p + q :=
  ⟨13, 1373, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_701 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 701 - 1 = 2 * p + q :=
  ⟨1, 1399, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_702 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 702 - 1 = 2 * p + q :=
  ⟨2, 1399, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_703 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 703 - 1 = 2 * p + q :=
  ⟨3, 1399, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_704 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 704 - 1 = 2 * p + q :=
  ⟨13, 1381, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_705 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 705 - 1 = 2 * p + q :=
  ⟨5, 1399, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_706 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 706 - 1 = 2 * p + q :=
  ⟨1, 1409, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_707 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 707 - 1 = 2 * p + q :=
  ⟨2, 1409, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_708 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 708 - 1 = 2 * p + q :=
  ⟨3, 1409, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_709 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 709 - 1 = 2 * p + q :=
  ⟨67, 1283, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_710 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 710 - 1 = 2 * p + q :=
  ⟨5, 1409, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_711 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 711 - 1 = 2 * p + q :=
  ⟨11, 1399, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_712 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 712 - 1 = 2 * p + q :=
  ⟨7, 1409, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_713 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 713 - 1 = 2 * p + q :=
  ⟨1, 1423, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_714 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 714 - 1 = 2 * p + q :=
  ⟨2, 1423, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_715 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 715 - 1 = 2 * p + q :=
  ⟨1, 1427, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_716 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 716 - 1 = 2 * p + q :=
  ⟨1, 1429, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_717 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 717 - 1 = 2 * p + q :=
  ⟨2, 1429, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_718 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 718 - 1 = 2 * p + q :=
  ⟨1, 1433, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_719 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 719 - 1 = 2 * p + q :=
  ⟨2, 1433, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_720 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 720 - 1 = 2 * p + q :=
  ⟨3, 1433, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_721 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 721 - 1 = 2 * p + q :=
  ⟨1, 1439, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_722 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 722 - 1 = 2 * p + q :=
  ⟨2, 1439, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_723 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 723 - 1 = 2 * p + q :=
  ⟨3, 1439, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_724 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 724 - 1 = 2 * p + q :=
  ⟨7, 1433, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_725 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 725 - 1 = 2 * p + q :=
  ⟨1, 1447, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_726 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 726 - 1 = 2 * p + q :=
  ⟨2, 1447, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_727 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 727 - 1 = 2 * p + q :=
  ⟨1, 1451, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_728 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 728 - 1 = 2 * p + q :=
  ⟨1, 1453, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_729 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 729 - 1 = 2 * p + q :=
  ⟨2, 1453, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_730 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 730 - 1 = 2 * p + q :=
  ⟨3, 1453, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_731 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 731 - 1 = 2 * p + q :=
  ⟨1, 1459, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_732 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 732 - 1 = 2 * p + q :=
  ⟨2, 1459, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_733 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 733 - 1 = 2 * p + q :=
  ⟨3, 1459, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_734 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 734 - 1 = 2 * p + q :=
  ⟨7, 1453, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_735 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 735 - 1 = 2 * p + q :=
  ⟨5, 1459, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_736 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 736 - 1 = 2 * p + q :=
  ⟨19, 1433, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_737 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 737 - 1 = 2 * p + q :=
  ⟨1, 1471, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_738 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 738 - 1 = 2 * p + q :=
  ⟨2, 1471, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_739 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 739 - 1 = 2 * p + q :=
  ⟨3, 1471, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_740 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 740 - 1 = 2 * p + q :=
  ⟨13, 1453, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_741 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 741 - 1 = 2 * p + q :=
  ⟨5, 1471, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_742 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 742 - 1 = 2 * p + q :=
  ⟨1, 1481, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_743 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 743 - 1 = 2 * p + q :=
  ⟨1, 1483, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_744 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 744 - 1 = 2 * p + q :=
  ⟨2, 1483, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_745 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 745 - 1 = 2 * p + q :=
  ⟨1, 1487, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_746 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 746 - 1 = 2 * p + q :=
  ⟨1, 1489, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_747 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 747 - 1 = 2 * p + q :=
  ⟨2, 1489, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_748 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 748 - 1 = 2 * p + q :=
  ⟨1, 1493, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_749 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 749 - 1 = 2 * p + q :=
  ⟨2, 1493, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_750 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 750 - 1 = 2 * p + q :=
  ⟨3, 1493, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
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
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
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
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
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
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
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

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626)
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651)
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676)
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701)
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726)
  exact block_726_750 n h726 hN

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q

def H2 : Prop := ∀ n : ℕ, 750 < n → ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a185091_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a185091_R1_H2_R1_H2_R1
