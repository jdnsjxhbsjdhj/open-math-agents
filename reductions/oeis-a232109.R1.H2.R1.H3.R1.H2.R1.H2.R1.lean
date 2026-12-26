import OMAReductions.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H3.R1.H2.R1 at m = 782 (cases in [633, 782]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1

private theorem exists_633 (h1 : ¬ (3 * 633 + 2).Prime) (h2 : ¬ (3 * 633 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 633 ∧ (6 * k + 7).Prime ∧ (3 * 633 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_634 (h1 : ¬ (3 * 634 + 2).Prime) (h2 : ¬ (3 * 634 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 634 ∧ (6 * k + 7).Prime ∧ (3 * 634 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_635 (h1 : ¬ (3 * 635 + 2).Prime) (h2 : ¬ (3 * 635 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 635 ∧ (6 * k + 7).Prime ∧ (3 * 635 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_636 (h1 : ¬ (3 * 636 + 2).Prime) (h2 : ¬ (3 * 636 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 636 ∧ (6 * k + 7).Prime ∧ (3 * 636 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_637 (h1 : ¬ (3 * 637 + 2).Prime) (h2 : ¬ (3 * 637 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 637 ∧ (6 * k + 7).Prime ∧ (3 * 637 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_638 (h1 : ¬ (3 * 638 + 2).Prime) (h2 : ¬ (3 * 638 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 638 ∧ (6 * k + 7).Prime ∧ (3 * 638 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (h1 : ¬ (3 * 639 + 2).Prime) (h2 : ¬ (3 * 639 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 639 ∧ (6 * k + 7).Prime ∧ (3 * 639 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (h1 : ¬ (3 * 640 + 2).Prime) (h2 : ¬ (3 * 640 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 640 ∧ (6 * k + 7).Prime ∧ (3 * 640 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (h1 : ¬ (3 * 641 + 2).Prime) (h2 : ¬ (3 * 641 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 641 ∧ (6 * k + 7).Prime ∧ (3 * 641 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (h1 : ¬ (3 * 642 + 2).Prime) (h2 : ¬ (3 * 642 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 642 ∧ (6 * k + 7).Prime ∧ (3 * 642 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_643 (h1 : ¬ (3 * 643 + 2).Prime) (h2 : ¬ (3 * 643 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 643 ∧ (6 * k + 7).Prime ∧ (3 * 643 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_644 (h1 : ¬ (3 * 644 + 2).Prime) (h2 : ¬ (3 * 644 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 644 ∧ (6 * k + 7).Prime ∧ (3 * 644 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (h1 : ¬ (3 * 645 + 2).Prime) (h2 : ¬ (3 * 645 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 645 ∧ (6 * k + 7).Prime ∧ (3 * 645 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (h1 : ¬ (3 * 646 + 2).Prime) (h2 : ¬ (3 * 646 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 646 ∧ (6 * k + 7).Prime ∧ (3 * 646 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (h1 : ¬ (3 * 647 + 2).Prime) (h2 : ¬ (3 * 647 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 647 ∧ (6 * k + 7).Prime ∧ (3 * 647 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (h1 : ¬ (3 * 648 + 2).Prime) (h2 : ¬ (3 * 648 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 648 ∧ (6 * k + 7).Prime ∧ (3 * 648 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_649 (h1 : ¬ (3 * 649 + 2).Prime) (h2 : ¬ (3 * 649 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 649 ∧ (6 * k + 7).Prime ∧ (3 * 649 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_650 (h1 : ¬ (3 * 650 + 2).Prime) (h2 : ¬ (3 * 650 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 650 ∧ (6 * k + 7).Prime ∧ (3 * 650 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (h1 : ¬ (3 * 651 + 2).Prime) (h2 : ¬ (3 * 651 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 651 ∧ (6 * k + 7).Prime ∧ (3 * 651 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (h1 : ¬ (3 * 652 + 2).Prime) (h2 : ¬ (3 * 652 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 652 ∧ (6 * k + 7).Prime ∧ (3 * 652 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (h1 : ¬ (3 * 653 + 2).Prime) (h2 : ¬ (3 * 653 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 653 ∧ (6 * k + 7).Prime ∧ (3 * 653 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (h1 : ¬ (3 * 654 + 2).Prime) (h2 : ¬ (3 * 654 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 654 ∧ (6 * k + 7).Prime ∧ (3 * 654 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (h1 : ¬ (3 * 655 + 2).Prime) (h2 : ¬ (3 * 655 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 655 ∧ (6 * k + 7).Prime ∧ (3 * 655 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (h1 : ¬ (3 * 656 + 2).Prime) (h2 : ¬ (3 * 656 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 656 ∧ (6 * k + 7).Prime ∧ (3 * 656 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_657 (h1 : ¬ (3 * 657 + 2).Prime) (h2 : ¬ (3 * 657 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 657 ∧ (6 * k + 7).Prime ∧ (3 * 657 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_658 (h1 : ¬ (3 * 658 + 2).Prime) (h2 : ¬ (3 * 658 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 658 ∧ (6 * k + 7).Prime ∧ (3 * 658 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_659 (h1 : ¬ (3 * 659 + 2).Prime) (h2 : ¬ (3 * 659 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 659 ∧ (6 * k + 7).Prime ∧ (3 * 659 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_660 (h1 : ¬ (3 * 660 + 2).Prime) (h2 : ¬ (3 * 660 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 660 ∧ (6 * k + 7).Prime ∧ (3 * 660 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (h1 : ¬ (3 * 661 + 2).Prime) (h2 : ¬ (3 * 661 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 661 ∧ (6 * k + 7).Prime ∧ (3 * 661 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (h1 : ¬ (3 * 662 + 2).Prime) (h2 : ¬ (3 * 662 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 662 ∧ (6 * k + 7).Prime ∧ (3 * 662 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (h1 : ¬ (3 * 663 + 2).Prime) (h2 : ¬ (3 * 663 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 663 ∧ (6 * k + 7).Prime ∧ (3 * 663 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (h1 : ¬ (3 * 664 + 2).Prime) (h2 : ¬ (3 * 664 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 664 ∧ (6 * k + 7).Prime ∧ (3 * 664 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_665 (h1 : ¬ (3 * 665 + 2).Prime) (h2 : ¬ (3 * 665 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 665 ∧ (6 * k + 7).Prime ∧ (3 * 665 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_666 (h1 : ¬ (3 * 666 + 2).Prime) (h2 : ¬ (3 * 666 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 666 ∧ (6 * k + 7).Prime ∧ (3 * 666 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_667 (h1 : ¬ (3 * 667 + 2).Prime) (h2 : ¬ (3 * 667 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 667 ∧ (6 * k + 7).Prime ∧ (3 * 667 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_668 (h1 : ¬ (3 * 668 + 2).Prime) (h2 : ¬ (3 * 668 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 668 ∧ (6 * k + 7).Prime ∧ (3 * 668 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (h1 : ¬ (3 * 669 + 2).Prime) (h2 : ¬ (3 * 669 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 669 ∧ (6 * k + 7).Prime ∧ (3 * 669 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (h1 : ¬ (3 * 670 + 2).Prime) (h2 : ¬ (3 * 670 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 670 ∧ (6 * k + 7).Prime ∧ (3 * 670 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (h1 : ¬ (3 * 671 + 2).Prime) (h2 : ¬ (3 * 671 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 671 ∧ (6 * k + 7).Prime ∧ (3 * 671 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (h1 : ¬ (3 * 672 + 2).Prime) (h2 : ¬ (3 * 672 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 672 ∧ (6 * k + 7).Prime ∧ (3 * 672 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (h1 : ¬ (3 * 673 + 2).Prime) (h2 : ¬ (3 * 673 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 673 ∧ (6 * k + 7).Prime ∧ (3 * 673 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (h1 : ¬ (3 * 674 + 2).Prime) (h2 : ¬ (3 * 674 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 674 ∧ (6 * k + 7).Prime ∧ (3 * 674 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_675 (h1 : ¬ (3 * 675 + 2).Prime) (h2 : ¬ (3 * 675 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 675 ∧ (6 * k + 7).Prime ∧ (3 * 675 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_676 (h1 : ¬ (3 * 676 + 2).Prime) (h2 : ¬ (3 * 676 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 676 ∧ (6 * k + 7).Prime ∧ (3 * 676 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (h1 : ¬ (3 * 677 + 2).Prime) (h2 : ¬ (3 * 677 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 677 ∧ (6 * k + 7).Prime ∧ (3 * 677 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (h1 : ¬ (3 * 678 + 2).Prime) (h2 : ¬ (3 * 678 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 678 ∧ (6 * k + 7).Prime ∧ (3 * 678 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_679 (h1 : ¬ (3 * 679 + 2).Prime) (h2 : ¬ (3 * 679 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 679 ∧ (6 * k + 7).Prime ∧ (3 * 679 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_680 (h1 : ¬ (3 * 680 + 2).Prime) (h2 : ¬ (3 * 680 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 680 ∧ (6 * k + 7).Prime ∧ (3 * 680 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (h1 : ¬ (3 * 681 + 2).Prime) (h2 : ¬ (3 * 681 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 681 ∧ (6 * k + 7).Prime ∧ (3 * 681 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (h1 : ¬ (3 * 682 + 2).Prime) (h2 : ¬ (3 * 682 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 682 ∧ (6 * k + 7).Prime ∧ (3 * 682 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (h1 : ¬ (3 * 683 + 2).Prime) (h2 : ¬ (3 * 683 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 683 ∧ (6 * k + 7).Prime ∧ (3 * 683 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (h1 : ¬ (3 * 684 + 2).Prime) (h2 : ¬ (3 * 684 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 684 ∧ (6 * k + 7).Prime ∧ (3 * 684 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (h1 : ¬ (3 * 685 + 2).Prime) (h2 : ¬ (3 * 685 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 685 ∧ (6 * k + 7).Prime ∧ (3 * 685 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (h1 : ¬ (3 * 686 + 2).Prime) (h2 : ¬ (3 * 686 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 686 ∧ (6 * k + 7).Prime ∧ (3 * 686 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_687 (h1 : ¬ (3 * 687 + 2).Prime) (h2 : ¬ (3 * 687 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 687 ∧ (6 * k + 7).Prime ∧ (3 * 687 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_688 (h1 : ¬ (3 * 688 + 2).Prime) (h2 : ¬ (3 * 688 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 688 ∧ (6 * k + 7).Prime ∧ (3 * 688 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_689 (h1 : ¬ (3 * 689 + 2).Prime) (h2 : ¬ (3 * 689 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 689 ∧ (6 * k + 7).Prime ∧ (3 * 689 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_690 (h1 : ¬ (3 * 690 + 2).Prime) (h2 : ¬ (3 * 690 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 690 ∧ (6 * k + 7).Prime ∧ (3 * 690 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (h1 : ¬ (3 * 691 + 2).Prime) (h2 : ¬ (3 * 691 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 691 ∧ (6 * k + 7).Prime ∧ (3 * 691 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (h1 : ¬ (3 * 692 + 2).Prime) (h2 : ¬ (3 * 692 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 692 ∧ (6 * k + 7).Prime ∧ (3 * 692 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_693 (h1 : ¬ (3 * 693 + 2).Prime) (h2 : ¬ (3 * 693 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 693 ∧ (6 * k + 7).Prime ∧ (3 * 693 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_694 (h1 : ¬ (3 * 694 + 2).Prime) (h2 : ¬ (3 * 694 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 694 ∧ (6 * k + 7).Prime ∧ (3 * 694 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_695 (h1 : ¬ (3 * 695 + 2).Prime) (h2 : ¬ (3 * 695 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 695 ∧ (6 * k + 7).Prime ∧ (3 * 695 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_696 (h1 : ¬ (3 * 696 + 2).Prime) (h2 : ¬ (3 * 696 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 696 ∧ (6 * k + 7).Prime ∧ (3 * 696 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (h1 : ¬ (3 * 697 + 2).Prime) (h2 : ¬ (3 * 697 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 697 ∧ (6 * k + 7).Prime ∧ (3 * 697 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (h1 : ¬ (3 * 698 + 2).Prime) (h2 : ¬ (3 * 698 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 698 ∧ (6 * k + 7).Prime ∧ (3 * 698 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_699 (h1 : ¬ (3 * 699 + 2).Prime) (h2 : ¬ (3 * 699 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 699 ∧ (6 * k + 7).Prime ∧ (3 * 699 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_700 (h1 : ¬ (3 * 700 + 2).Prime) (h2 : ¬ (3 * 700 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 700 ∧ (6 * k + 7).Prime ∧ (3 * 700 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (h1 : ¬ (3 * 701 + 2).Prime) (h2 : ¬ (3 * 701 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 701 ∧ (6 * k + 7).Prime ∧ (3 * 701 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (h1 : ¬ (3 * 702 + 2).Prime) (h2 : ¬ (3 * 702 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 702 ∧ (6 * k + 7).Prime ∧ (3 * 702 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_703 (h1 : ¬ (3 * 703 + 2).Prime) (h2 : ¬ (3 * 703 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 703 ∧ (6 * k + 7).Prime ∧ (3 * 703 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_704 (h1 : ¬ (3 * 704 + 2).Prime) (h2 : ¬ (3 * 704 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 704 ∧ (6 * k + 7).Prime ∧ (3 * 704 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (h1 : ¬ (3 * 705 + 2).Prime) (h2 : ¬ (3 * 705 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 705 ∧ (6 * k + 7).Prime ∧ (3 * 705 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (h1 : ¬ (3 * 706 + 2).Prime) (h2 : ¬ (3 * 706 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 706 ∧ (6 * k + 7).Prime ∧ (3 * 706 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (h1 : ¬ (3 * 707 + 2).Prime) (h2 : ¬ (3 * 707 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 707 ∧ (6 * k + 7).Prime ∧ (3 * 707 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (h1 : ¬ (3 * 708 + 2).Prime) (h2 : ¬ (3 * 708 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 708 ∧ (6 * k + 7).Prime ∧ (3 * 708 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_709 (h1 : ¬ (3 * 709 + 2).Prime) (h2 : ¬ (3 * 709 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 709 ∧ (6 * k + 7).Prime ∧ (3 * 709 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_710 (h1 : ¬ (3 * 710 + 2).Prime) (h2 : ¬ (3 * 710 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 710 ∧ (6 * k + 7).Prime ∧ (3 * 710 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (h1 : ¬ (3 * 711 + 2).Prime) (h2 : ¬ (3 * 711 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 711 ∧ (6 * k + 7).Prime ∧ (3 * 711 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (h1 : ¬ (3 * 712 + 2).Prime) (h2 : ¬ (3 * 712 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 712 ∧ (6 * k + 7).Prime ∧ (3 * 712 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_713 (h1 : ¬ (3 * 713 + 2).Prime) (h2 : ¬ (3 * 713 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 713 ∧ (6 * k + 7).Prime ∧ (3 * 713 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_714 (h1 : ¬ (3 * 714 + 2).Prime) (h2 : ¬ (3 * 714 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 714 ∧ (6 * k + 7).Prime ∧ (3 * 714 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (h1 : ¬ (3 * 715 + 2).Prime) (h2 : ¬ (3 * 715 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 715 ∧ (6 * k + 7).Prime ∧ (3 * 715 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (h1 : ¬ (3 * 716 + 2).Prime) (h2 : ¬ (3 * 716 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 716 ∧ (6 * k + 7).Prime ∧ (3 * 716 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_717 (h1 : ¬ (3 * 717 + 2).Prime) (h2 : ¬ (3 * 717 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 717 ∧ (6 * k + 7).Prime ∧ (3 * 717 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_718 (h1 : ¬ (3 * 718 + 2).Prime) (h2 : ¬ (3 * 718 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 718 ∧ (6 * k + 7).Prime ∧ (3 * 718 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (h1 : ¬ (3 * 719 + 2).Prime) (h2 : ¬ (3 * 719 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 719 ∧ (6 * k + 7).Prime ∧ (3 * 719 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (h1 : ¬ (3 * 720 + 2).Prime) (h2 : ¬ (3 * 720 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 720 ∧ (6 * k + 7).Prime ∧ (3 * 720 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 (h1 : ¬ (3 * 721 + 2).Prime) (h2 : ¬ (3 * 721 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 721 ∧ (6 * k + 7).Prime ∧ (3 * 721 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (h1 : ¬ (3 * 722 + 2).Prime) (h2 : ¬ (3 * 722 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 722 ∧ (6 * k + 7).Prime ∧ (3 * 722 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (h1 : ¬ (3 * 723 + 2).Prime) (h2 : ¬ (3 * 723 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 723 ∧ (6 * k + 7).Prime ∧ (3 * 723 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (h1 : ¬ (3 * 724 + 2).Prime) (h2 : ¬ (3 * 724 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 724 ∧ (6 * k + 7).Prime ∧ (3 * 724 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (h1 : ¬ (3 * 725 + 2).Prime) (h2 : ¬ (3 * 725 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 725 ∧ (6 * k + 7).Prime ∧ (3 * 725 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (h1 : ¬ (3 * 726 + 2).Prime) (h2 : ¬ (3 * 726 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 726 ∧ (6 * k + 7).Prime ∧ (3 * 726 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (h1 : ¬ (3 * 727 + 2).Prime) (h2 : ¬ (3 * 727 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 727 ∧ (6 * k + 7).Prime ∧ (3 * 727 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (h1 : ¬ (3 * 728 + 2).Prime) (h2 : ¬ (3 * 728 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 728 ∧ (6 * k + 7).Prime ∧ (3 * 728 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (h1 : ¬ (3 * 729 + 2).Prime) (h2 : ¬ (3 * 729 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 729 ∧ (6 * k + 7).Prime ∧ (3 * 729 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (h1 : ¬ (3 * 730 + 2).Prime) (h2 : ¬ (3 * 730 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 730 ∧ (6 * k + 7).Prime ∧ (3 * 730 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (h1 : ¬ (3 * 731 + 2).Prime) (h2 : ¬ (3 * 731 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 731 ∧ (6 * k + 7).Prime ∧ (3 * 731 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (h1 : ¬ (3 * 732 + 2).Prime) (h2 : ¬ (3 * 732 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 732 ∧ (6 * k + 7).Prime ∧ (3 * 732 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (h1 : ¬ (3 * 733 + 2).Prime) (h2 : ¬ (3 * 733 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 733 ∧ (6 * k + 7).Prime ∧ (3 * 733 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (h1 : ¬ (3 * 734 + 2).Prime) (h2 : ¬ (3 * 734 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 734 ∧ (6 * k + 7).Prime ∧ (3 * 734 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_735 (h1 : ¬ (3 * 735 + 2).Prime) (h2 : ¬ (3 * 735 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 735 ∧ (6 * k + 7).Prime ∧ (3 * 735 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_736 (h1 : ¬ (3 * 736 + 2).Prime) (h2 : ¬ (3 * 736 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 736 ∧ (6 * k + 7).Prime ∧ (3 * 736 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_737 (h1 : ¬ (3 * 737 + 2).Prime) (h2 : ¬ (3 * 737 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 737 ∧ (6 * k + 7).Prime ∧ (3 * 737 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_738 (h1 : ¬ (3 * 738 + 2).Prime) (h2 : ¬ (3 * 738 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 738 ∧ (6 * k + 7).Prime ∧ (3 * 738 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (h1 : ¬ (3 * 739 + 2).Prime) (h2 : ¬ (3 * 739 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 739 ∧ (6 * k + 7).Prime ∧ (3 * 739 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (h1 : ¬ (3 * 740 + 2).Prime) (h2 : ¬ (3 * 740 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 740 ∧ (6 * k + 7).Prime ∧ (3 * 740 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (h1 : ¬ (3 * 741 + 2).Prime) (h2 : ¬ (3 * 741 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 741 ∧ (6 * k + 7).Prime ∧ (3 * 741 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (h1 : ¬ (3 * 742 + 2).Prime) (h2 : ¬ (3 * 742 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 742 ∧ (6 * k + 7).Prime ∧ (3 * 742 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (h1 : ¬ (3 * 743 + 2).Prime) (h2 : ¬ (3 * 743 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 743 ∧ (6 * k + 7).Prime ∧ (3 * 743 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (h1 : ¬ (3 * 744 + 2).Prime) (h2 : ¬ (3 * 744 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 744 ∧ (6 * k + 7).Prime ∧ (3 * 744 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_745 (h1 : ¬ (3 * 745 + 2).Prime) (h2 : ¬ (3 * 745 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 745 ∧ (6 * k + 7).Prime ∧ (3 * 745 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_746 (h1 : ¬ (3 * 746 + 2).Prime) (h2 : ¬ (3 * 746 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 746 ∧ (6 * k + 7).Prime ∧ (3 * 746 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_747 (h1 : ¬ (3 * 747 + 2).Prime) (h2 : ¬ (3 * 747 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 747 ∧ (6 * k + 7).Prime ∧ (3 * 747 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_748 (h1 : ¬ (3 * 748 + 2).Prime) (h2 : ¬ (3 * 748 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 748 ∧ (6 * k + 7).Prime ∧ (3 * 748 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (h1 : ¬ (3 * 749 + 2).Prime) (h2 : ¬ (3 * 749 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 749 ∧ (6 * k + 7).Prime ∧ (3 * 749 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (h1 : ¬ (3 * 750 + 2).Prime) (h2 : ¬ (3 * 750 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 750 ∧ (6 * k + 7).Prime ∧ (3 * 750 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 (h1 : ¬ (3 * 751 + 2).Prime) (h2 : ¬ (3 * 751 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 751 ∧ (6 * k + 7).Prime ∧ (3 * 751 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (h1 : ¬ (3 * 752 + 2).Prime) (h2 : ¬ (3 * 752 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 752 ∧ (6 * k + 7).Prime ∧ (3 * 752 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 (h1 : ¬ (3 * 753 + 2).Prime) (h2 : ¬ (3 * 753 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 753 ∧ (6 * k + 7).Prime ∧ (3 * 753 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (h1 : ¬ (3 * 754 + 2).Prime) (h2 : ¬ (3 * 754 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 754 ∧ (6 * k + 7).Prime ∧ (3 * 754 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_755 (h1 : ¬ (3 * 755 + 2).Prime) (h2 : ¬ (3 * 755 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 755 ∧ (6 * k + 7).Prime ∧ (3 * 755 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_756 (h1 : ¬ (3 * 756 + 2).Prime) (h2 : ¬ (3 * 756 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 756 ∧ (6 * k + 7).Prime ∧ (3 * 756 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_757 (h1 : ¬ (3 * 757 + 2).Prime) (h2 : ¬ (3 * 757 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 757 ∧ (6 * k + 7).Prime ∧ (3 * 757 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_758 (h1 : ¬ (3 * 758 + 2).Prime) (h2 : ¬ (3 * 758 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 758 ∧ (6 * k + 7).Prime ∧ (3 * 758 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (h1 : ¬ (3 * 759 + 2).Prime) (h2 : ¬ (3 * 759 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 759 ∧ (6 * k + 7).Prime ∧ (3 * 759 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (h1 : ¬ (3 * 760 + 2).Prime) (h2 : ¬ (3 * 760 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 760 ∧ (6 * k + 7).Prime ∧ (3 * 760 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (h1 : ¬ (3 * 761 + 2).Prime) (h2 : ¬ (3 * 761 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 761 ∧ (6 * k + 7).Prime ∧ (3 * 761 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (h1 : ¬ (3 * 762 + 2).Prime) (h2 : ¬ (3 * 762 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 762 ∧ (6 * k + 7).Prime ∧ (3 * 762 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (h1 : ¬ (3 * 763 + 2).Prime) (h2 : ¬ (3 * 763 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 763 ∧ (6 * k + 7).Prime ∧ (3 * 763 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (h1 : ¬ (3 * 764 + 2).Prime) (h2 : ¬ (3 * 764 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 764 ∧ (6 * k + 7).Prime ∧ (3 * 764 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_765 (h1 : ¬ (3 * 765 + 2).Prime) (h2 : ¬ (3 * 765 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 765 ∧ (6 * k + 7).Prime ∧ (3 * 765 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_766 (h1 : ¬ (3 * 766 + 2).Prime) (h2 : ¬ (3 * 766 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 766 ∧ (6 * k + 7).Prime ∧ (3 * 766 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (h1 : ¬ (3 * 767 + 2).Prime) (h2 : ¬ (3 * 767 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 767 ∧ (6 * k + 7).Prime ∧ (3 * 767 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (h1 : ¬ (3 * 768 + 2).Prime) (h2 : ¬ (3 * 768 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 768 ∧ (6 * k + 7).Prime ∧ (3 * 768 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_769 (h1 : ¬ (3 * 769 + 2).Prime) (h2 : ¬ (3 * 769 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 769 ∧ (6 * k + 7).Prime ∧ (3 * 769 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_770 (h1 : ¬ (3 * 770 + 2).Prime) (h2 : ¬ (3 * 770 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 770 ∧ (6 * k + 7).Prime ∧ (3 * 770 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (h1 : ¬ (3 * 771 + 2).Prime) (h2 : ¬ (3 * 771 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 771 ∧ (6 * k + 7).Prime ∧ (3 * 771 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (h1 : ¬ (3 * 772 + 2).Prime) (h2 : ¬ (3 * 772 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 772 ∧ (6 * k + 7).Prime ∧ (3 * 772 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (h1 : ¬ (3 * 773 + 2).Prime) (h2 : ¬ (3 * 773 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 773 ∧ (6 * k + 7).Prime ∧ (3 * 773 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (h1 : ¬ (3 * 774 + 2).Prime) (h2 : ¬ (3 * 774 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 774 ∧ (6 * k + 7).Prime ∧ (3 * 774 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (h1 : ¬ (3 * 775 + 2).Prime) (h2 : ¬ (3 * 775 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 775 ∧ (6 * k + 7).Prime ∧ (3 * 775 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 (h1 : ¬ (3 * 776 + 2).Prime) (h2 : ¬ (3 * 776 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 776 ∧ (6 * k + 7).Prime ∧ (3 * 776 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_777 (h1 : ¬ (3 * 777 + 2).Prime) (h2 : ¬ (3 * 777 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 777 ∧ (6 * k + 7).Prime ∧ (3 * 777 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_778 (h1 : ¬ (3 * 778 + 2).Prime) (h2 : ¬ (3 * 778 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 778 ∧ (6 * k + 7).Prime ∧ (3 * 778 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_779 (h1 : ¬ (3 * 779 + 2).Prime) (h2 : ¬ (3 * 779 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 779 ∧ (6 * k + 7).Prime ∧ (3 * 779 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_780 (h1 : ¬ (3 * 780 + 2).Prime) (h2 : ¬ (3 * 780 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 780 ∧ (6 * k + 7).Prime ∧ (3 * 780 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (h1 : ¬ (3 * 781 + 2).Prime) (h2 : ¬ (3 * 781 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 781 ∧ (6 * k + 7).Prime ∧ (3 * 781 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (h1 : ¬ (3 * 782 + 2).Prime) (h2 : ¬ (3 * 782 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 782 ∧ (6 * k + 7).Prime ∧ (3 * 782 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2

private theorem block_633_657 (m : ℕ) (hlo : 633 ≤ m) (hhi : m ≤ 657) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_653 h0 h1
  · exact exists_654 h0 h1
  · exact exists_655 h0 h1
  · exact exists_656 h0 h1
  · exact exists_657 h0 h1
private theorem block_658_682 (m : ℕ) (hlo : 658 ≤ m) (hhi : m ≤ 682) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_678 h0 h1
  · exact exists_679 h0 h1
  · exact exists_680 h0 h1
  · exact exists_681 h0 h1
  · exact exists_682 h0 h1
private theorem block_683_707 (m : ℕ) (hlo : 683 ≤ m) (hhi : m ≤ 707) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_703 h0 h1
  · exact exists_704 h0 h1
  · exact exists_705 h0 h1
  · exact exists_706 h0 h1
  · exact exists_707 h0 h1
private theorem block_708_732 (m : ℕ) (hlo : 708 ≤ m) (hhi : m ≤ 732) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_728 h0 h1
  · exact exists_729 h0 h1
  · exact exists_730 h0 h1
  · exact exists_731 h0 h1
  · exact exists_732 h0 h1
private theorem block_733_757 (m : ℕ) (hlo : 733 ≤ m) (hhi : m ≤ 757) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_753 h0 h1
  · exact exists_754 h0 h1
  · exact exists_755 h0 h1
  · exact exists_756 h0 h1
  · exact exists_757 h0 h1
private theorem block_758_782 (m : ℕ) (hlo : 758 ≤ m) (hhi : m ≤ 782) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_758 h0 h1
  · exact exists_759 h0 h1
  · exact exists_760 h0 h1
  · exact exists_761 h0 h1
  · exact exists_762 h0 h1
  · exact exists_763 h0 h1
  · exact exists_764 h0 h1
  · exact exists_765 h0 h1
  · exact exists_766 h0 h1
  · exact exists_767 h0 h1
  · exact exists_768 h0 h1
  · exact exists_769 h0 h1
  · exact exists_770 h0 h1
  · exact exists_771 h0 h1
  · exact exists_772 h0 h1
  · exact exists_773 h0 h1
  · exact exists_774 h0 h1
  · exact exists_775 h0 h1
  · exact exists_776 h0 h1
  · exact exists_777 h0 h1
  · exact exists_778 h0 h1
  · exact exists_779 h0 h1
  · exact exists_780 h0 h1
  · exact exists_781 h0 h1
  · exact exists_782 h0 h1

private theorem of_range (m : ℕ) (hlo : 633 ≤ m) (hN : m ≤ 782) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  rcases Nat.lt_or_ge m 658 with h658 | h658
  · exact block_633_657 m hlo (Nat.lt_succ_iff.mp h658) h0 h1
  rcases Nat.lt_or_ge m 683 with h683 | h683
  · exact block_658_682 m h658 (Nat.lt_succ_iff.mp h683) h0 h1
  rcases Nat.lt_or_ge m 708 with h708 | h708
  · exact block_683_707 m h683 (Nat.lt_succ_iff.mp h708) h0 h1
  rcases Nat.lt_or_ge m 733 with h733 | h733
  · exact block_708_732 m h708 (Nat.lt_succ_iff.mp h733) h0 h1
  rcases Nat.lt_or_ge m 758 with h758 | h758
  · exact block_733_757 m h733 (Nat.lt_succ_iff.mp h758) h0 h1
  exact block_758_782 m h758 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 632 < m → m ≤ 782 → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

def H2 : Prop := ∀ m : ℕ, 782 < m → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 633 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 782
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1
