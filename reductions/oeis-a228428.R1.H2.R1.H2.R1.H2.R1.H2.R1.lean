import OMAReductions.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a228428.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a228428

private theorem exists_751 (h1 : 1 < 751) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 751 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 747, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 747 = 27307171 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_752 (h1 : 1 < 752) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 752 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 746, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 746 = 27234937 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_753 (h1 : 1 < 753) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 753 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 749, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 749 = 27453683 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_754 (h1 : 1 < 754) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 754 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 752, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 752 = 27673699 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_755 (h1 : 1 < 755) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 755 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 754, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 754 = 27821093 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_756 (h1 : 1 < 756) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 756 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 746, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 746 = 27237851 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_757 (h1 : 1 < 757) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 757 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 756, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 756 = 27968977 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_758 (h1 : 1 < 758) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 758 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 755, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 755 = 27895279 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_759 (h1 : 1 < 759) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 759 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨32, 727, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 32 + polygonal 100 727 = 25911169 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_760 (h1 : 1 < 760) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 760 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 758, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 758 = 28117351 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_761 (h1 : 1 < 761) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 761 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 749, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 749 = 27459511 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_762 (h1 : 1 < 762) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 762 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 736, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 736 = 26539327 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_763 (h1 : 1 < 763) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 763 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 759, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 759 = 28192123 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_764 (h1 : 1 < 764) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 764 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 745, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 745 = 27177071 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_765 (h1 : 1 < 765) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 765 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 749, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 749 = 27464753 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_766 (h1 : 1 < 766) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 766 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 748, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 748 = 27394651 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_767 (h1 : 1 < 767) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 767 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨57, 710, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 57 + polygonal 100 710 = 24821689 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_768 (h1 : 1 < 768) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 768 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨35, 733, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 35 + polygonal 100 733 = 26349727 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_769 (h1 : 1 < 769) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 769 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 752, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 752 = 27686809 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_770 (h1 : 1 < 770) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 770 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 767, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 767 = 28789639 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_771 (h1 : 1 < 771) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 771 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 767, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 767 = 28789931 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_772 (h1 : 1 < 772) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 772 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 769, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 769 = 28940071 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_773 (h1 : 1 < 773) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 773 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 764, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 764 = 28567933 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_774 (h1 : 1 < 774) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 774 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 772, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 772 = 29166259 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_775 (h1 : 1 < 775) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 775 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 763, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 763 = 28496071 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_776 (h1 : 1 < 776) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 776 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 749, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 749 = 27487171 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_777 (h1 : 1 < 777) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 777 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨53, 724, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 53 + polygonal 100 724 = 25783591 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_778 (h1 : 1 < 778) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 778 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 775, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 775 = 29393719 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_779 (h1 : 1 < 779) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 779 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 767, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 767 = 28795759 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_780 (h1 : 1 < 780) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 780 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 758, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 758 = 28139681 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_781 (h1 : 1 < 781) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 781 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 769, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 769 = 28946191 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_782 (h1 : 1 < 782) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 782 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨54, 728, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 54 + polygonal 100 728 = 26073133 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_783 (h1 : 1 < 783) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 783 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 782, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 782 = 29927141 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_784 (h1 : 1 < 784) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 784 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨30, 754, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 30 + polygonal 100 754 = 27863317 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_785 (h1 : 1 < 785) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 785 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 784, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 784 = 30080513 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_786 (h1 : 1 < 786) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 786 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 779, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 779 = 29699861 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_787 (h1 : 1 < 787) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 787 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 759, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 759 = 28228231 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_788 (h1 : 1 < 788) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 788 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 782, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 782 = 29928601 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_789 (h1 : 1 < 789) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 789 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 785, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 785 = 30157931 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_790 (h1 : 1 < 790) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 790 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 788, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 788 = 30388531 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_791 (h1 : 1 < 791) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 791 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 766, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 766 = 28743401 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_792 (h1 : 1 < 792) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 792 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 761, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 761 = 28385537 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_793 (h1 : 1 < 793) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 793 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨33, 760, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 33 + polygonal 100 760 = 28317169 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_794 (h1 : 1 < 794) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 794 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 788, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 788 = 30389893 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_795 (h1 : 1 < 795) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 795 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 791, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 791 = 30620987 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_796 (h1 : 1 < 796) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 796 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 781, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 781 = 29860801 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_797 (h1 : 1 < 797) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 797 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 785, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 785 = 30163759 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_798 (h1 : 1 < 798) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 798 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 788, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 788 = 30392807 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_799 (h1 : 1 < 799) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 799 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 787, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 787 = 30317719 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_800 (h1 : 1 < 800) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 800 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 793, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 793 = 30777581 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_801 (h1 : 1 < 801) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 801 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 797, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 797 = 31087571 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_802 (h1 : 1 < 802) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 802 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 795, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 795 = 30933109 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_803 (h1 : 1 < 803) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 803 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 782, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 782 = 29947531 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_804 (h1 : 1 < 804) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 804 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 802, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 802 = 31478599 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_805 (h1 : 1 < 805) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 805 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 801, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 801 = 31400587 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_806 (h1 : 1 < 806) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 806 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 803, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 803 = 31557391 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_807 (h1 : 1 < 807) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 807 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 806, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 806 = 31793477 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_808 (h1 : 1 < 808) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 808 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 802, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 802 = 31479961 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_809 (h1 : 1 < 809) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 809 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 805, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 805 = 31715171 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_810 (h1 : 1 < 810) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 810 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 808, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 808 = 31951651 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_811 (h1 : 1 < 811) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 811 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 803, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 803 = 31559821 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_812 (h1 : 1 < 812) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 812 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 809, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 809 = 32031031 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_813 (h1 : 1 < 813) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 813 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 809, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 809 = 32031323 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_814 (h1 : 1 < 814) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 814 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 812, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 812 = 32268979 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_815 (h1 : 1 < 815) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 815 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 806, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 806 = 31796977 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_816 (h1 : 1 < 816) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 816 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 805, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 805 = 31719931 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_817 (h1 : 1 < 817) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 817 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨24, 793, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 24 + polygonal 100 793 = 30802333 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_818 (h1 : 1 < 818) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 818 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 808, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 808 = 31955927 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_819 (h1 : 1 < 819) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 819 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨44, 775, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 44 + polygonal 100 775 = 29485231 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_820 (h1 : 1 < 820) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 820 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 813, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 813 = 32350501 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_821 (h1 : 1 < 821) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 821 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 800, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 800 = 31341991 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_822 (h1 : 1 < 822) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 822 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 820, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 820 = 32908339 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_823 (h1 : 1 < 823) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 823 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 810, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 810 = 32117599 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_824 (h1 : 1 < 824) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 824 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 797, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 797 = 31121059 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_825 (h1 : 1 < 825) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 825 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 808, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 808 = 31964761 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_826 (h1 : 1 < 826) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 826 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 808, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 808 = 31966411 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_827 (h1 : 1 < 827) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 827 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 826, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 826 = 33391877 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_828 (h1 : 1 < 828) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 828 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 809, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 809 = 32047343 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_829 (h1 : 1 < 829) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 829 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 825, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 825 = 33311611 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_830 (h1 : 1 < 830) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 830 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 803, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 803 = 31591171 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_831 (h1 : 1 < 831) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 831 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 827, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 827 = 33473411 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_832 (h1 : 1 < 832) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 832 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 830, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 830 = 33716359 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_833 (h1 : 1 < 833) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 833 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 829, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 829 = 33635603 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_834 (h1 : 1 < 834) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 834 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 827, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 827 = 33474869 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_835 (h1 : 1 < 835) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 835 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 826, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 826 = 33395377 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_836 (h1 : 1 < 836) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 836 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨39, 797, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 39 + polygonal 100 797 = 31158901 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_837 (h1 : 1 < 837) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 837 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 836, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 836 = 34205777 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_838 (h1 : 1 < 838) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 838 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 832, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 832 = 33880501 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_839 (h1 : 1 < 839) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 839 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 830, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 830 = 33719761 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_840 (h1 : 1 < 840) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 840 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 806, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 806 = 31847927 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_841 (h1 : 1 < 841) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 841 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 840, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 840 = 34534081 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_842 (h1 : 1 < 842) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 842 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 839, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 839 = 34452151 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_843 (h1 : 1 < 843) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 843 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 842, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 842 = 34698821 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_844 (h1 : 1 < 844) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 844 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 842, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 842 = 34698919 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_845 (h1 : 1 < 845) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 845 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 836, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 836 = 34209277 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_846 (h1 : 1 < 846) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 846 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 839, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 839 = 34453901 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_847 (h1 : 1 < 847) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 847 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 830, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 830 = 33729469 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_848 (h1 : 1 < 848) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 848 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 838, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 838 = 34374107 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_849 (h1 : 1 < 849) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 849 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 848, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 848 = 35195393 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_850 (h1 : 1 < 850) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 850 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 836, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 836 = 34214617 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_851 (h1 : 1 < 851) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 851 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨24, 827, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 24 + polygonal 100 827 = 33499621 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_852 (h1 : 1 < 852) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 852 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 841, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 841 = 34621747 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_853 (h1 : 1 < 853) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 853 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 848, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 848 = 35196367 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_854 (h1 : 1 < 854) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 854 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 820, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 820 = 32962691 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_855 (h1 : 1 < 855) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 855 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨32, 823, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 32 + polygonal 100 823 = 33197761 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_856 (h1 : 1 < 856) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 856 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 846, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 846 = 35033851 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_857 (h1 : 1 < 857) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 857 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 848, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 848 = 35198893 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_858 (h1 : 1 < 858) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 858 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 844, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 844 = 34872793 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_859 (h1 : 1 < 859) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 859 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 855, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 855 = 35779771 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_860 (h1 : 1 < 860) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 860 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 841, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 841 = 34633007 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_861 (h1 : 1 < 861) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 861 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨20, 841, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 20 + polygonal 100 841 = 34634851 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_862 (h1 : 1 < 862) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 862 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 848, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 848 = 35204233 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_863 (h1 : 1 < 863) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 863 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 842, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 842 = 34719211 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_864 (h1 : 1 < 864) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 864 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 853, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 853 = 35617243 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_865 (h1 : 1 < 865) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 865 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 864, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 864 = 36536833 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_866 (h1 : 1 < 866) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 866 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 863, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 863 = 36452551 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_867 (h1 : 1 < 867) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 867 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨29, 838, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 29 + polygonal 100 838 = 34409143 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_868 (h1 : 1 < 868) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 868 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 865, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 865 = 36621799 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_869 (h1 : 1 < 869) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 869 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 857, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 857 = 35953279 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_870 (h1 : 1 < 870) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 870 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨23, 847, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 23 + polygonal 100 847 = 35136949 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_871 (h1 : 1 < 871) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 871 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 867, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 867 = 36791731 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_872 (h1 : 1 < 872) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 872 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 869, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 869 = 36961471 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_873 (h1 : 1 < 873) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 873 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 869, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 869 = 36961763 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_874 (h1 : 1 < 874) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 874 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 852, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 852 = 35550829 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_875 (h1 : 1 < 875) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 875 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 863, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 863 = 36458671 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_876 (h1 : 1 < 876) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 876 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 869, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 869 = 36963221 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_877 (h1 : 1 < 877) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 877 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨24, 853, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 24 + polygonal 100 853 = 35638693 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_878 (h1 : 1 < 878) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 878 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 872, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 872 = 37218421 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_879 (h1 : 1 < 879) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 879 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 878, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 878 = 37731173 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_880 (h1 : 1 < 880) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 880 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 849, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 849 = 35323633 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_881 (h1 : 1 < 881) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 881 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 865, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 865 = 36633161 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_882 (h1 : 1 < 882) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 882 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 851, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 851 = 35490137 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_883 (h1 : 1 < 883) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 883 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 862, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 862 = 36388171 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_884 (h1 : 1 < 884) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 884 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 869, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 869 = 36971377 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_885 (h1 : 1 < 885) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 885 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 881, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 881 = 37990187 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_886 (h1 : 1 < 886) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 886 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 884, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 884 = 38249011 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_887 (h1 : 1 < 887) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 887 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 878, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 878 = 37734673 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_888 (h1 : 1 < 888) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 888 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 869, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 869 = 36977783 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_889 (h1 : 1 < 889) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 889 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 885, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 885 = 38336131 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_890 (h1 : 1 < 890) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 890 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 883, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 883 = 38164421 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_891 (h1 : 1 < 891) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 891 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 863, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 863 = 36488951 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_892 (h1 : 1 < 892) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 892 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 874, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 874 = 37402831 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_893 (h1 : 1 < 893) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 893 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 872, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 872 = 37237351 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_894 (h1 : 1 < 894) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 894 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 887, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 887 = 38511149 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_895 (h1 : 1 < 895) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 895 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 894, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 894 = 39119653 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_896 (h1 : 1 < 896) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 896 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 893, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 893 = 39032431 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_897 (h1 : 1 < 897) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 897 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 896, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 896 = 39294977 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_898 (h1 : 1 < 898) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 898 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 888, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 888 = 38600407 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_899 (h1 : 1 < 899) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 899 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 883, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 883 = 38174033 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_900 (h1 : 1 < 900) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 900 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 898, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 898 = 39470791 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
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
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
  · exact exists_805 h0
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
  · exact exists_855 h0
  · exact exists_856 h0
  · exact exists_857 h0
  · exact exists_858 h0
  · exact exists_859 h0
  · exact exists_860 h0
  · exact exists_861 h0
  · exact exists_862 h0
  · exact exists_863 h0
  · exact exists_864 h0
  · exact exists_865 h0
  · exact exists_866 h0
  · exact exists_867 h0
  · exact exists_868 h0
  · exact exists_869 h0
  · exact exists_870 h0
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  exact block_876_900 n h876 hN h0

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

def H2 : Prop := ∀ n : ℕ, 900 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1
