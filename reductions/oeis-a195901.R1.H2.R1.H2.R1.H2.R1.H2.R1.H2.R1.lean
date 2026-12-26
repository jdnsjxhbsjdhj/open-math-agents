import OMAReductions.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a195901.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a195901

private theorem exists_751 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 751 ∧ Nat.Coprime k 751 ∧ (quots 751 k).foldr max 0 ≤ 5 := by
  refine ⟨129, by decide, by decide, by decide, by decide⟩
private theorem exists_752 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 752 ∧ Nat.Coprime k 752 ∧ (quots 752 k).foldr max 0 ≤ 5 := by
  refine ⟨131, by decide, by decide, by decide, by decide⟩
private theorem exists_753 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 753 ∧ Nat.Coprime k 753 ∧ (quots 753 k).foldr max 0 ≤ 5 := by
  refine ⟨130, by decide, by decide, by decide, by decide⟩
private theorem exists_754 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 754 ∧ Nat.Coprime k 754 ∧ (quots 754 k).foldr max 0 ≤ 5 := by
  refine ⟨129, by decide, by decide, by decide, by decide⟩
private theorem exists_755 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 755 ∧ Nat.Coprime k 755 ∧ (quots 755 k).foldr max 0 ≤ 5 := by
  refine ⟨129, by decide, by decide, by decide, by decide⟩
private theorem exists_756 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 756 ∧ Nat.Coprime k 756 ∧ (quots 756 k).foldr max 0 ≤ 5 := by
  refine ⟨131, by decide, by decide, by decide, by decide⟩
private theorem exists_757 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 757 ∧ Nat.Coprime k 757 ∧ (quots 757 k).foldr max 0 ≤ 5 := by
  refine ⟨132, by decide, by decide, by decide, by decide⟩
private theorem exists_758 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 758 ∧ Nat.Coprime k 758 ∧ (quots 758 k).foldr max 0 ≤ 5 := by
  refine ⟨139, by decide, by decide, by decide, by decide⟩
private theorem exists_759 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 759 ∧ Nat.Coprime k 759 ∧ (quots 759 k).foldr max 0 ≤ 5 := by
  refine ⟨130, by decide, by decide, by decide, by decide⟩
private theorem exists_760 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 760 ∧ Nat.Coprime k 760 ∧ (quots 760 k).foldr max 0 ≤ 5 := by
  refine ⟨137, by decide, by decide, by decide, by decide⟩
private theorem exists_761 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 761 ∧ Nat.Coprime k 761 ∧ (quots 761 k).foldr max 0 ≤ 5 := by
  refine ⟨130, by decide, by decide, by decide, by decide⟩
private theorem exists_762 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 762 ∧ Nat.Coprime k 762 ∧ (quots 762 k).foldr max 0 ≤ 5 := by
  refine ⟨131, by decide, by decide, by decide, by decide⟩
private theorem exists_763 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 763 ∧ Nat.Coprime k 763 ∧ (quots 763 k).foldr max 0 ≤ 5 := by
  refine ⟨131, by decide, by decide, by decide, by decide⟩
private theorem exists_764 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 764 ∧ Nat.Coprime k 764 ∧ (quots 764 k).foldr max 0 ≤ 5 := by
  refine ⟨137, by decide, by decide, by decide, by decide⟩
private theorem exists_765 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 765 ∧ Nat.Coprime k 765 ∧ (quots 765 k).foldr max 0 ≤ 5 := by
  refine ⟨131, by decide, by decide, by decide, by decide⟩
private theorem exists_766 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 766 ∧ Nat.Coprime k 766 ∧ (quots 766 k).foldr max 0 ≤ 5 := by
  refine ⟨131, by decide, by decide, by decide, by decide⟩
private theorem exists_767 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 767 ∧ Nat.Coprime k 767 ∧ (quots 767 k).foldr max 0 ≤ 5 := by
  refine ⟨132, by decide, by decide, by decide, by decide⟩
private theorem exists_768 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 768 ∧ Nat.Coprime k 768 ∧ (quots 768 k).foldr max 0 ≤ 5 := by
  refine ⟨133, by decide, by decide, by decide, by decide⟩
private theorem exists_769 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 769 ∧ Nat.Coprime k 769 ∧ (quots 769 k).foldr max 0 ≤ 5 := by
  refine ⟨132, by decide, by decide, by decide, by decide⟩
private theorem exists_770 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 770 ∧ Nat.Coprime k 770 ∧ (quots 770 k).foldr max 0 ≤ 5 := by
  refine ⟨137, by decide, by decide, by decide, by decide⟩
private theorem exists_771 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 771 ∧ Nat.Coprime k 771 ∧ (quots 771 k).foldr max 0 ≤ 5 := by
  refine ⟨137, by decide, by decide, by decide, by decide⟩
private theorem exists_772 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 772 ∧ Nat.Coprime k 772 ∧ (quots 772 k).foldr max 0 ≤ 5 := by
  refine ⟨135, by decide, by decide, by decide, by decide⟩
private theorem exists_773 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 773 ∧ Nat.Coprime k 773 ∧ (quots 773 k).foldr max 0 ≤ 5 := by
  refine ⟨135, by decide, by decide, by decide, by decide⟩
private theorem exists_774 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 774 ∧ Nat.Coprime k 774 ∧ (quots 774 k).foldr max 0 ≤ 5 := by
  refine ⟨133, by decide, by decide, by decide, by decide⟩
private theorem exists_775 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 775 ∧ Nat.Coprime k 775 ∧ (quots 775 k).foldr max 0 ≤ 5 := by
  refine ⟨133, by decide, by decide, by decide, by decide⟩
private theorem exists_776 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 776 ∧ Nat.Coprime k 776 ∧ (quots 776 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_777 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 777 ∧ Nat.Coprime k 777 ∧ (quots 777 k).foldr max 0 ≤ 5 := by
  refine ⟨139, by decide, by decide, by decide, by decide⟩
private theorem exists_778 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 778 ∧ Nat.Coprime k 778 ∧ (quots 778 k).foldr max 0 ≤ 5 := by
  refine ⟨135, by decide, by decide, by decide, by decide⟩
private theorem exists_779 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 779 ∧ Nat.Coprime k 779 ∧ (quots 779 k).foldr max 0 ≤ 5 := by
  refine ⟨134, by decide, by decide, by decide, by decide⟩
private theorem exists_780 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 780 ∧ Nat.Coprime k 780 ∧ (quots 780 k).foldr max 0 ≤ 5 := by
  refine ⟨137, by decide, by decide, by decide, by decide⟩
private theorem exists_781 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 781 ∧ Nat.Coprime k 781 ∧ (quots 781 k).foldr max 0 ≤ 5 := by
  refine ⟨134, by decide, by decide, by decide, by decide⟩
private theorem exists_782 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 782 ∧ Nat.Coprime k 782 ∧ (quots 782 k).foldr max 0 ≤ 5 := by
  refine ⟨135, by decide, by decide, by decide, by decide⟩
private theorem exists_783 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 783 ∧ Nat.Coprime k 783 ∧ (quots 783 k).foldr max 0 ≤ 5 := by
  refine ⟨134, by decide, by decide, by decide, by decide⟩
private theorem exists_784 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 784 ∧ Nat.Coprime k 784 ∧ (quots 784 k).foldr max 0 ≤ 5 := by
  refine ⟨135, by decide, by decide, by decide, by decide⟩
private theorem exists_785 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 785 ∧ Nat.Coprime k 785 ∧ (quots 785 k).foldr max 0 ≤ 5 := by
  refine ⟨136, by decide, by decide, by decide, by decide⟩
private theorem exists_786 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 786 ∧ Nat.Coprime k 786 ∧ (quots 786 k).foldr max 0 ≤ 5 := by
  refine ⟨149, by decide, by decide, by decide, by decide⟩
private theorem exists_787 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 787 ∧ Nat.Coprime k 787 ∧ (quots 787 k).foldr max 0 ≤ 5 := by
  refine ⟨136, by decide, by decide, by decide, by decide⟩
private theorem exists_788 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 788 ∧ Nat.Coprime k 788 ∧ (quots 788 k).foldr max 0 ≤ 5 := by
  refine ⟨147, by decide, by decide, by decide, by decide⟩
private theorem exists_789 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 789 ∧ Nat.Coprime k 789 ∧ (quots 789 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_790 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 790 ∧ Nat.Coprime k 790 ∧ (quots 790 k).foldr max 0 ≤ 5 := by
  refine ⟨137, by decide, by decide, by decide, by decide⟩
private theorem exists_791 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 791 ∧ Nat.Coprime k 791 ∧ (quots 791 k).foldr max 0 ≤ 5 := by
  refine ⟨136, by decide, by decide, by decide, by decide⟩
private theorem exists_792 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 792 ∧ Nat.Coprime k 792 ∧ (quots 792 k).foldr max 0 ≤ 5 := by
  refine ⟨137, by decide, by decide, by decide, by decide⟩
private theorem exists_793 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 793 ∧ Nat.Coprime k 793 ∧ (quots 793 k).foldr max 0 ≤ 5 := by
  refine ⟨137, by decide, by decide, by decide, by decide⟩
private theorem exists_794 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 794 ∧ Nat.Coprime k 794 ∧ (quots 794 k).foldr max 0 ≤ 5 := by
  refine ⟨143, by decide, by decide, by decide, by decide⟩
private theorem exists_795 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 795 ∧ Nat.Coprime k 795 ∧ (quots 795 k).foldr max 0 ≤ 5 := by
  refine ⟨139, by decide, by decide, by decide, by decide⟩
private theorem exists_796 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 796 ∧ Nat.Coprime k 796 ∧ (quots 796 k).foldr max 0 ≤ 5 := by
  refine ⟨137, by decide, by decide, by decide, by decide⟩
private theorem exists_797 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 797 ∧ Nat.Coprime k 797 ∧ (quots 797 k).foldr max 0 ≤ 5 := by
  refine ⟨138, by decide, by decide, by decide, by decide⟩
private theorem exists_798 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 798 ∧ Nat.Coprime k 798 ∧ (quots 798 k).foldr max 0 ≤ 5 := by
  refine ⟨137, by decide, by decide, by decide, by decide⟩
private theorem exists_799 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 799 ∧ Nat.Coprime k 799 ∧ (quots 799 k).foldr max 0 ≤ 5 := by
  refine ⟨140, by decide, by decide, by decide, by decide⟩
private theorem exists_800 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 800 ∧ Nat.Coprime k 800 ∧ (quots 800 k).foldr max 0 ≤ 5 := by
  refine ⟨137, by decide, by decide, by decide, by decide⟩
private theorem exists_801 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 801 ∧ Nat.Coprime k 801 ∧ (quots 801 k).foldr max 0 ≤ 5 := by
  refine ⟨139, by decide, by decide, by decide, by decide⟩
private theorem exists_802 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 802 ∧ Nat.Coprime k 802 ∧ (quots 802 k).foldr max 0 ≤ 5 := by
  refine ⟨137, by decide, by decide, by decide, by decide⟩
private theorem exists_803 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 803 ∧ Nat.Coprime k 803 ∧ (quots 803 k).foldr max 0 ≤ 5 := by
  refine ⟨140, by decide, by decide, by decide, by decide⟩
private theorem exists_804 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 804 ∧ Nat.Coprime k 804 ∧ (quots 804 k).foldr max 0 ≤ 5 := by
  refine ⟨139, by decide, by decide, by decide, by decide⟩
private theorem exists_805 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 805 ∧ Nat.Coprime k 805 ∧ (quots 805 k).foldr max 0 ≤ 5 := by
  refine ⟨139, by decide, by decide, by decide, by decide⟩
private theorem exists_806 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 806 ∧ Nat.Coprime k 806 ∧ (quots 806 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_807 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 807 ∧ Nat.Coprime k 807 ∧ (quots 807 k).foldr max 0 ≤ 5 := by
  refine ⟨148, by decide, by decide, by decide, by decide⟩
private theorem exists_808 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 808 ∧ Nat.Coprime k 808 ∧ (quots 808 k).foldr max 0 ≤ 5 := by
  refine ⟨141, by decide, by decide, by decide, by decide⟩
private theorem exists_809 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 809 ∧ Nat.Coprime k 809 ∧ (quots 809 k).foldr max 0 ≤ 5 := by
  refine ⟨139, by decide, by decide, by decide, by decide⟩
private theorem exists_810 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 810 ∧ Nat.Coprime k 810 ∧ (quots 810 k).foldr max 0 ≤ 5 := by
  refine ⟨139, by decide, by decide, by decide, by decide⟩
private theorem exists_811 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 811 ∧ Nat.Coprime k 811 ∧ (quots 811 k).foldr max 0 ≤ 5 := by
  refine ⟨140, by decide, by decide, by decide, by decide⟩
private theorem exists_812 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 812 ∧ Nat.Coprime k 812 ∧ (quots 812 k).foldr max 0 ≤ 5 := by
  refine ⟨151, by decide, by decide, by decide, by decide⟩
private theorem exists_813 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 813 ∧ Nat.Coprime k 813 ∧ (quots 813 k).foldr max 0 ≤ 5 := by
  refine ⟨139, by decide, by decide, by decide, by decide⟩
private theorem exists_814 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 814 ∧ Nat.Coprime k 814 ∧ (quots 814 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_815 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 815 ∧ Nat.Coprime k 815 ∧ (quots 815 k).foldr max 0 ≤ 5 := by
  refine ⟨141, by decide, by decide, by decide, by decide⟩
private theorem exists_816 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 816 ∧ Nat.Coprime k 816 ∧ (quots 816 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_817 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 817 ∧ Nat.Coprime k 817 ∧ (quots 817 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_818 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 818 ∧ Nat.Coprime k 818 ∧ (quots 818 k).foldr max 0 ≤ 5 := by
  refine ⟨143, by decide, by decide, by decide, by decide⟩
private theorem exists_819 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 819 ∧ Nat.Coprime k 819 ∧ (quots 819 k).foldr max 0 ≤ 5 := by
  refine ⟨142, by decide, by decide, by decide, by decide⟩
private theorem exists_820 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 820 ∧ Nat.Coprime k 820 ∧ (quots 820 k).foldr max 0 ≤ 5 := by
  refine ⟨141, by decide, by decide, by decide, by decide⟩
private theorem exists_821 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 821 ∧ Nat.Coprime k 821 ∧ (quots 821 k).foldr max 0 ≤ 5 := by
  refine ⟨141, by decide, by decide, by decide, by decide⟩
private theorem exists_822 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 822 ∧ Nat.Coprime k 822 ∧ (quots 822 k).foldr max 0 ≤ 5 := by
  refine ⟨155, by decide, by decide, by decide, by decide⟩
private theorem exists_823 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 823 ∧ Nat.Coprime k 823 ∧ (quots 823 k).foldr max 0 ≤ 5 := by
  refine ⟨148, by decide, by decide, by decide, by decide⟩
private theorem exists_824 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 824 ∧ Nat.Coprime k 824 ∧ (quots 824 k).foldr max 0 ≤ 5 := by
  refine ⟨141, by decide, by decide, by decide, by decide⟩
private theorem exists_825 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 825 ∧ Nat.Coprime k 825 ∧ (quots 825 k).foldr max 0 ≤ 5 := by
  refine ⟨178, by decide, by decide, by decide, by decide⟩
private theorem exists_826 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 826 ∧ Nat.Coprime k 826 ∧ (quots 826 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_827 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 827 ∧ Nat.Coprime k 827 ∧ (quots 827 k).foldr max 0 ≤ 5 := by
  refine ⟨143, by decide, by decide, by decide, by decide⟩
private theorem exists_828 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 828 ∧ Nat.Coprime k 828 ∧ (quots 828 k).foldr max 0 ≤ 5 := by
  refine ⟨143, by decide, by decide, by decide, by decide⟩
private theorem exists_829 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 829 ∧ Nat.Coprime k 829 ∧ (quots 829 k).foldr max 0 ≤ 5 := by
  refine ⟨142, by decide, by decide, by decide, by decide⟩
private theorem exists_830 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 830 ∧ Nat.Coprime k 830 ∧ (quots 830 k).foldr max 0 ≤ 5 := by
  refine ⟨147, by decide, by decide, by decide, by decide⟩
private theorem exists_831 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 831 ∧ Nat.Coprime k 831 ∧ (quots 831 k).foldr max 0 ≤ 5 := by
  refine ⟨142, by decide, by decide, by decide, by decide⟩
private theorem exists_832 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 832 ∧ Nat.Coprime k 832 ∧ (quots 832 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_833 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 833 ∧ Nat.Coprime k 833 ∧ (quots 833 k).foldr max 0 ≤ 5 := by
  refine ⟨143, by decide, by decide, by decide, by decide⟩
private theorem exists_834 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 834 ∧ Nat.Coprime k 834 ∧ (quots 834 k).foldr max 0 ≤ 5 := by
  refine ⟨161, by decide, by decide, by decide, by decide⟩
private theorem exists_835 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 835 ∧ Nat.Coprime k 835 ∧ (quots 835 k).foldr max 0 ≤ 5 := by
  refine ⟨143, by decide, by decide, by decide, by decide⟩
private theorem exists_836 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 836 ∧ Nat.Coprime k 836 ∧ (quots 836 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_837 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 837 ∧ Nat.Coprime k 837 ∧ (quots 837 k).foldr max 0 ≤ 5 := by
  refine ⟨143, by decide, by decide, by decide, by decide⟩
private theorem exists_838 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 838 ∧ Nat.Coprime k 838 ∧ (quots 838 k).foldr max 0 ≤ 5 := by
  refine ⟨155, by decide, by decide, by decide, by decide⟩
private theorem exists_839 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 839 ∧ Nat.Coprime k 839 ∧ (quots 839 k).foldr max 0 ≤ 5 := by
  refine ⟨147, by decide, by decide, by decide, by decide⟩
private theorem exists_840 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 840 ∧ Nat.Coprime k 840 ∧ (quots 840 k).foldr max 0 ≤ 5 := by
  refine ⟨181, by decide, by decide, by decide, by decide⟩
private theorem exists_841 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 841 ∧ Nat.Coprime k 841 ∧ (quots 841 k).foldr max 0 ≤ 5 := by
  refine ⟨144, by decide, by decide, by decide, by decide⟩
private theorem exists_842 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 842 ∧ Nat.Coprime k 842 ∧ (quots 842 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_843 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 843 ∧ Nat.Coprime k 843 ∧ (quots 843 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_844 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 844 ∧ Nat.Coprime k 844 ∧ (quots 844 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_845 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 845 ∧ Nat.Coprime k 845 ∧ (quots 845 k).foldr max 0 ≤ 5 := by
  refine ⟨146, by decide, by decide, by decide, by decide⟩
private theorem exists_846 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 846 ∧ Nat.Coprime k 846 ∧ (quots 846 k).foldr max 0 ≤ 5 := by
  refine ⟨193, by decide, by decide, by decide, by decide⟩
private theorem exists_847 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 847 ∧ Nat.Coprime k 847 ∧ (quots 847 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_848 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 848 ∧ Nat.Coprime k 848 ∧ (quots 848 k).foldr max 0 ≤ 5 := by
  refine ⟨145, by decide, by decide, by decide, by decide⟩
private theorem exists_849 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 849 ∧ Nat.Coprime k 849 ∧ (quots 849 k).foldr max 0 ≤ 5 := by
  refine ⟨146, by decide, by decide, by decide, by decide⟩
private theorem exists_850 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 850 ∧ Nat.Coprime k 850 ∧ (quots 850 k).foldr max 0 ≤ 5 := by
  refine ⟨149, by decide, by decide, by decide, by decide⟩
private theorem exists_851 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 851 ∧ Nat.Coprime k 851 ∧ (quots 851 k).foldr max 0 ≤ 5 := by
  refine ⟨146, by decide, by decide, by decide, by decide⟩
private theorem exists_852 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 852 ∧ Nat.Coprime k 852 ∧ (quots 852 k).foldr max 0 ≤ 5 := by
  refine ⟨149, by decide, by decide, by decide, by decide⟩
private theorem exists_853 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 853 ∧ Nat.Coprime k 853 ∧ (quots 853 k).foldr max 0 ≤ 5 := by
  refine ⟨148, by decide, by decide, by decide, by decide⟩
private theorem exists_854 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 854 ∧ Nat.Coprime k 854 ∧ (quots 854 k).foldr max 0 ≤ 5 := by
  refine ⟨149, by decide, by decide, by decide, by decide⟩
private theorem exists_855 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 855 ∧ Nat.Coprime k 855 ∧ (quots 855 k).foldr max 0 ≤ 5 := by
  refine ⟨149, by decide, by decide, by decide, by decide⟩
private theorem exists_856 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 856 ∧ Nat.Coprime k 856 ∧ (quots 856 k).foldr max 0 ≤ 5 := by
  refine ⟨157, by decide, by decide, by decide, by decide⟩
private theorem exists_857 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 857 ∧ Nat.Coprime k 857 ∧ (quots 857 k).foldr max 0 ≤ 5 := by
  refine ⟨148, by decide, by decide, by decide, by decide⟩
private theorem exists_858 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 858 ∧ Nat.Coprime k 858 ∧ (quots 858 k).foldr max 0 ≤ 5 := by
  refine ⟨163, by decide, by decide, by decide, by decide⟩
private theorem exists_859 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 859 ∧ Nat.Coprime k 859 ∧ (quots 859 k).foldr max 0 ≤ 5 := by
  refine ⟨147, by decide, by decide, by decide, by decide⟩
private theorem exists_860 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 860 ∧ Nat.Coprime k 860 ∧ (quots 860 k).foldr max 0 ≤ 5 := by
  refine ⟨149, by decide, by decide, by decide, by decide⟩
private theorem exists_861 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 861 ∧ Nat.Coprime k 861 ∧ (quots 861 k).foldr max 0 ≤ 5 := by
  refine ⟨151, by decide, by decide, by decide, by decide⟩
private theorem exists_862 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 862 ∧ Nat.Coprime k 862 ∧ (quots 862 k).foldr max 0 ≤ 5 := by
  refine ⟨153, by decide, by decide, by decide, by decide⟩
private theorem exists_863 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 863 ∧ Nat.Coprime k 863 ∧ (quots 863 k).foldr max 0 ≤ 5 := by
  refine ⟨153, by decide, by decide, by decide, by decide⟩
private theorem exists_864 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 864 ∧ Nat.Coprime k 864 ∧ (quots 864 k).foldr max 0 ≤ 5 := by
  refine ⟨161, by decide, by decide, by decide, by decide⟩
private theorem exists_865 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 865 ∧ Nat.Coprime k 865 ∧ (quots 865 k).foldr max 0 ≤ 5 := by
  refine ⟨148, by decide, by decide, by decide, by decide⟩
private theorem exists_866 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 866 ∧ Nat.Coprime k 866 ∧ (quots 866 k).foldr max 0 ≤ 5 := by
  refine ⟨151, by decide, by decide, by decide, by decide⟩
private theorem exists_867 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 867 ∧ Nat.Coprime k 867 ∧ (quots 867 k).foldr max 0 ≤ 5 := by
  refine ⟨152, by decide, by decide, by decide, by decide⟩
private theorem exists_868 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 868 ∧ Nat.Coprime k 868 ∧ (quots 868 k).foldr max 0 ≤ 5 := by
  refine ⟨149, by decide, by decide, by decide, by decide⟩
private theorem exists_869 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 869 ∧ Nat.Coprime k 869 ∧ (quots 869 k).foldr max 0 ≤ 5 := by
  refine ⟨150, by decide, by decide, by decide, by decide⟩
private theorem exists_870 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 870 ∧ Nat.Coprime k 870 ∧ (quots 870 k).foldr max 0 ≤ 5 := by
  refine ⟨149, by decide, by decide, by decide, by decide⟩
private theorem exists_871 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 871 ∧ Nat.Coprime k 871 ∧ (quots 871 k).foldr max 0 ≤ 5 := by
  refine ⟨150, by decide, by decide, by decide, by decide⟩
private theorem exists_872 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 872 ∧ Nat.Coprime k 872 ∧ (quots 872 k).foldr max 0 ≤ 5 := by
  refine ⟨149, by decide, by decide, by decide, by decide⟩
private theorem exists_873 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 873 ∧ Nat.Coprime k 873 ∧ (quots 873 k).foldr max 0 ≤ 5 := by
  refine ⟨151, by decide, by decide, by decide, by decide⟩
private theorem exists_874 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 874 ∧ Nat.Coprime k 874 ∧ (quots 874 k).foldr max 0 ≤ 5 := by
  refine ⟨151, by decide, by decide, by decide, by decide⟩
private theorem exists_875 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 875 ∧ Nat.Coprime k 875 ∧ (quots 875 k).foldr max 0 ≤ 5 := by
  refine ⟨153, by decide, by decide, by decide, by decide⟩
private theorem exists_876 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 876 ∧ Nat.Coprime k 876 ∧ (quots 876 k).foldr max 0 ≤ 5 := by
  refine ⟨157, by decide, by decide, by decide, by decide⟩
private theorem exists_877 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 877 ∧ Nat.Coprime k 877 ∧ (quots 877 k).foldr max 0 ≤ 5 := by
  refine ⟨151, by decide, by decide, by decide, by decide⟩
private theorem exists_878 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 878 ∧ Nat.Coprime k 878 ∧ (quots 878 k).foldr max 0 ≤ 5 := by
  refine ⟨151, by decide, by decide, by decide, by decide⟩
private theorem exists_879 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 879 ∧ Nat.Coprime k 879 ∧ (quots 879 k).foldr max 0 ≤ 5 := by
  refine ⟨151, by decide, by decide, by decide, by decide⟩
private theorem exists_880 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 880 ∧ Nat.Coprime k 880 ∧ (quots 880 k).foldr max 0 ≤ 5 := by
  refine ⟨151, by decide, by decide, by decide, by decide⟩
private theorem exists_881 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 881 ∧ Nat.Coprime k 881 ∧ (quots 881 k).foldr max 0 ≤ 5 := by
  refine ⟨154, by decide, by decide, by decide, by decide⟩
private theorem exists_882 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 882 ∧ Nat.Coprime k 882 ∧ (quots 882 k).foldr max 0 ≤ 5 := by
  refine ⟨151, by decide, by decide, by decide, by decide⟩
private theorem exists_883 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 883 ∧ Nat.Coprime k 883 ∧ (quots 883 k).foldr max 0 ≤ 5 := by
  refine ⟨151, by decide, by decide, by decide, by decide⟩
private theorem exists_884 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 884 ∧ Nat.Coprime k 884 ∧ (quots 884 k).foldr max 0 ≤ 5 := by
  refine ⟨155, by decide, by decide, by decide, by decide⟩
private theorem exists_885 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 885 ∧ Nat.Coprime k 885 ∧ (quots 885 k).foldr max 0 ≤ 5 := by
  refine ⟨152, by decide, by decide, by decide, by decide⟩
private theorem exists_886 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 886 ∧ Nat.Coprime k 886 ∧ (quots 886 k).foldr max 0 ≤ 5 := by
  refine ⟨153, by decide, by decide, by decide, by decide⟩
private theorem exists_887 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 887 ∧ Nat.Coprime k 887 ∧ (quots 887 k).foldr max 0 ≤ 5 := by
  refine ⟨156, by decide, by decide, by decide, by decide⟩
private theorem exists_888 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 888 ∧ Nat.Coprime k 888 ∧ (quots 888 k).foldr max 0 ≤ 5 := by
  refine ⟨155, by decide, by decide, by decide, by decide⟩
private theorem exists_889 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 889 ∧ Nat.Coprime k 889 ∧ (quots 889 k).foldr max 0 ≤ 5 := by
  refine ⟨152, by decide, by decide, by decide, by decide⟩
private theorem exists_890 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 890 ∧ Nat.Coprime k 890 ∧ (quots 890 k).foldr max 0 ≤ 5 := by
  refine ⟨163, by decide, by decide, by decide, by decide⟩
private theorem exists_891 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 891 ∧ Nat.Coprime k 891 ∧ (quots 891 k).foldr max 0 ≤ 5 := by
  refine ⟨158, by decide, by decide, by decide, by decide⟩
private theorem exists_892 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 892 ∧ Nat.Coprime k 892 ∧ (quots 892 k).foldr max 0 ≤ 5 := by
  refine ⟨159, by decide, by decide, by decide, by decide⟩
private theorem exists_893 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 893 ∧ Nat.Coprime k 893 ∧ (quots 893 k).foldr max 0 ≤ 5 := by
  refine ⟨155, by decide, by decide, by decide, by decide⟩
private theorem exists_894 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 894 ∧ Nat.Coprime k 894 ∧ (quots 894 k).foldr max 0 ≤ 5 := by
  refine ⟨155, by decide, by decide, by decide, by decide⟩
private theorem exists_895 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 895 ∧ Nat.Coprime k 895 ∧ (quots 895 k).foldr max 0 ≤ 5 := by
  refine ⟨154, by decide, by decide, by decide, by decide⟩
private theorem exists_896 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 896 ∧ Nat.Coprime k 896 ∧ (quots 896 k).foldr max 0 ≤ 5 := by
  refine ⟨155, by decide, by decide, by decide, by decide⟩
private theorem exists_897 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 897 ∧ Nat.Coprime k 897 ∧ (quots 897 k).foldr max 0 ≤ 5 := by
  refine ⟨154, by decide, by decide, by decide, by decide⟩
private theorem exists_898 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 898 ∧ Nat.Coprime k 898 ∧ (quots 898 k).foldr max 0 ≤ 5 := by
  refine ⟨155, by decide, by decide, by decide, by decide⟩
private theorem exists_899 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 899 ∧ Nat.Coprime k 899 ∧ (quots 899 k).foldr max 0 ≤ 5 := by
  refine ⟨156, by decide, by decide, by decide, by decide⟩
private theorem exists_900 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 900 ∧ Nat.Coprime k 900 ∧ (quots 900 k).foldr max 0 ≤ 5 := by
  refine ⟨157, by decide, by decide, by decide, by decide⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776)
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801)
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826)
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851)
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876)
  exact block_876_900 n h876 hN

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

def H2 : Prop := ∀ n : ℕ, 900 < n → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
