import OMAReductions.R_oeis_a230223_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230223.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a230223_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a230223

private theorem exists_751 (h35 : 35 < 751) (he : Even 751) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 751 :=
  absurd he (by decide)
private theorem exists_752 (h35 : 35 < 752) (he : Even 752) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 752 :=
  by refine ⟨7, 11, 367, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_753 (h35 : 35 < 753) (he : Even 753) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 753 :=
  absurd he (by decide)
private theorem exists_754 (h35 : 35 < 754) (he : Even 754) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 754 :=
  by refine ⟨7, 19, 229, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_755 (h35 : 35 < 755) (he : Even 755) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 755 :=
  absurd he (by decide)
private theorem exists_756 (h35 : 35 < 756) (he : Even 756) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 756 :=
  by refine ⟨11, 11, 367, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_757 (h35 : 35 < 757) (he : Even 757) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 757 :=
  absurd he (by decide)
private theorem exists_758 (h35 : 35 < 758) (he : Even 758) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 758 :=
  by refine ⟨7, 17, 367, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_759 (h35 : 35 < 759) (he : Even 759) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 759 :=
  absurd he (by decide)
private theorem exists_760 (h35 : 35 < 760) (he : Even 760) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 760 :=
  by refine ⟨7, 7, 7, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_761 (h35 : 35 < 761) (he : Even 761) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 761 :=
  absurd he (by decide)
private theorem exists_762 (h35 : 35 < 762) (he : Even 762) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 762 :=
  by refine ⟨7, 7, 317, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_763 (h35 : 35 < 763) (he : Even 763) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 763 :=
  absurd he (by decide)
private theorem exists_764 (h35 : 35 < 764) (he : Even 764) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 764 :=
  by refine ⟨7, 7, 11, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_765 (h35 : 35 < 765) (he : Even 765) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 765 :=
  absurd he (by decide)
private theorem exists_766 (h35 : 35 < 766) (he : Even 766) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 766 :=
  by refine ⟨7, 11, 317, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_767 (h35 : 35 < 767) (he : Even 767) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 767 :=
  absurd he (by decide)
private theorem exists_768 (h35 : 35 < 768) (he : Even 768) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 768 :=
  by refine ⟨7, 11, 11, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_769 (h35 : 35 < 769) (he : Even 769) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 769 :=
  absurd he (by decide)
private theorem exists_770 (h35 : 35 < 770) (he : Even 770) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 770 :=
  by refine ⟨7, 7, 17, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_771 (h35 : 35 < 771) (he : Even 771) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 771 :=
  absurd he (by decide)
private theorem exists_772 (h35 : 35 < 772) (he : Even 772) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 772 :=
  by refine ⟨7, 7, 19, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_773 (h35 : 35 < 773) (he : Even 773) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 773 :=
  absurd he (by decide)
private theorem exists_774 (h35 : 35 < 774) (he : Even 774) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 774 :=
  by refine ⟨7, 11, 17, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_775 (h35 : 35 < 775) (he : Even 775) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 775 :=
  absurd he (by decide)
private theorem exists_776 (h35 : 35 < 776) (he : Even 776) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 776 :=
  by refine ⟨7, 11, 19, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_777 (h35 : 35 < 777) (he : Even 777) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 777 :=
  absurd he (by decide)
private theorem exists_778 (h35 : 35 < 778) (he : Even 778) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 778 :=
  by refine ⟨7, 37, 367, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_779 (h35 : 35 < 779) (he : Even 779) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 779 :=
  absurd he (by decide)
private theorem exists_780 (h35 : 35 < 780) (he : Even 780) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 780 :=
  by refine ⟨7, 17, 17, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_781 (h35 : 35 < 781) (he : Even 781) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 781 :=
  absurd he (by decide)
private theorem exists_782 (h35 : 35 < 782) (he : Even 782) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 782 :=
  by refine ⟨7, 17, 19, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_783 (h35 : 35 < 783) (he : Even 783) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 783 :=
  absurd he (by decide)
private theorem exists_784 (h35 : 35 < 784) (he : Even 784) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 784 :=
  by refine ⟨7, 7, 31, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_785 (h35 : 35 < 785) (he : Even 785) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 785 :=
  absurd he (by decide)
private theorem exists_786 (h35 : 35 < 786) (he : Even 786) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 786 :=
  by refine ⟨7, 31, 317, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_787 (h35 : 35 < 787) (he : Even 787) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 787 :=
  absurd he (by decide)
private theorem exists_788 (h35 : 35 < 788) (he : Even 788) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 788 :=
  by refine ⟨7, 11, 31, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_789 (h35 : 35 < 789) (he : Even 789) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 789 :=
  absurd he (by decide)
private theorem exists_790 (h35 : 35 < 790) (he : Even 790) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 790 :=
  by refine ⟨7, 7, 37, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_791 (h35 : 35 < 791) (he : Even 791) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 791 :=
  absurd he (by decide)
private theorem exists_792 (h35 : 35 < 792) (he : Even 792) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 792 :=
  by refine ⟨7, 37, 317, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_793 (h35 : 35 < 793) (he : Even 793) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 793 :=
  absurd he (by decide)
private theorem exists_794 (h35 : 35 < 794) (he : Even 794) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 794 :=
  by refine ⟨7, 11, 37, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_795 (h35 : 35 < 795) (he : Even 795) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 795 :=
  absurd he (by decide)
private theorem exists_796 (h35 : 35 < 796) (he : Even 796) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 796 :=
  by refine ⟨7, 19, 31, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_797 (h35 : 35 < 797) (he : Even 797) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 797 :=
  absurd he (by decide)
private theorem exists_798 (h35 : 35 < 798) (he : Even 798) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 798 :=
  by refine ⟨7, 107, 317, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_799 (h35 : 35 < 799) (he : Even 799) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 799 :=
  absurd he (by decide)
private theorem exists_800 (h35 : 35 < 800) (he : Even 800) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 800 :=
  by refine ⟨7, 7, 47, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_801 (h35 : 35 < 801) (he : Even 801) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 801 :=
  absurd he (by decide)
private theorem exists_802 (h35 : 35 < 802) (he : Even 802) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 802 :=
  by refine ⟨7, 19, 37, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_803 (h35 : 35 < 803) (he : Even 803) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 803 :=
  absurd he (by decide)
private theorem exists_804 (h35 : 35 < 804) (he : Even 804) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 804 :=
  by refine ⟨7, 11, 47, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_805 (h35 : 35 < 805) (he : Even 805) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 805 :=
  absurd he (by decide)
private theorem exists_806 (h35 : 35 < 806) (he : Even 806) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 806 :=
  by refine ⟨7, 107, 151, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_807 (h35 : 35 < 807) (he : Even 807) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 807 :=
  absurd he (by decide)
private theorem exists_808 (h35 : 35 < 808) (he : Even 808) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 808 :=
  by refine ⟨7, 7, 7, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_809 (h35 : 35 < 809) (he : Even 809) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 809 :=
  absurd he (by decide)
private theorem exists_810 (h35 : 35 < 810) (he : Even 810) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 810 :=
  by refine ⟨7, 7, 317, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_811 (h35 : 35 < 811) (he : Even 811) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 811 :=
  absurd he (by decide)
private theorem exists_812 (h35 : 35 < 812) (he : Even 812) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 812 :=
  by refine ⟨7, 7, 11, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_813 (h35 : 35 < 813) (he : Even 813) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 813 :=
  absurd he (by decide)
private theorem exists_814 (h35 : 35 < 814) (he : Even 814) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 814 :=
  by refine ⟨7, 11, 317, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_815 (h35 : 35 < 815) (he : Even 815) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 815 :=
  absurd he (by decide)
private theorem exists_816 (h35 : 35 < 816) (he : Even 816) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 816 :=
  by refine ⟨7, 11, 11, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_817 (h35 : 35 < 817) (he : Even 817) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 817 :=
  absurd he (by decide)
private theorem exists_818 (h35 : 35 < 818) (he : Even 818) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 818 :=
  by refine ⟨7, 7, 17, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_819 (h35 : 35 < 819) (he : Even 819) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 819 :=
  absurd he (by decide)
private theorem exists_820 (h35 : 35 < 820) (he : Even 820) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 820 :=
  by refine ⟨7, 7, 19, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_821 (h35 : 35 < 821) (he : Even 821) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 821 :=
  absurd he (by decide)
private theorem exists_822 (h35 : 35 < 822) (he : Even 822) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 822 :=
  by refine ⟨7, 11, 17, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_823 (h35 : 35 < 823) (he : Even 823) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 823 :=
  absurd he (by decide)
private theorem exists_824 (h35 : 35 < 824) (he : Even 824) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 824 :=
  by refine ⟨7, 11, 19, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_825 (h35 : 35 < 825) (he : Even 825) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 825 :=
  absurd he (by decide)
private theorem exists_826 (h35 : 35 < 826) (he : Even 826) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 826 :=
  by refine ⟨11, 11, 17, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_827 (h35 : 35 < 827) (he : Even 827) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 827 :=
  absurd he (by decide)
private theorem exists_828 (h35 : 35 < 828) (he : Even 828) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 828 :=
  by refine ⟨7, 17, 17, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_829 (h35 : 35 < 829) (he : Even 829) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 829 :=
  absurd he (by decide)
private theorem exists_830 (h35 : 35 < 830) (he : Even 830) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 830 :=
  by refine ⟨7, 7, 317, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_831 (h35 : 35 < 831) (he : Even 831) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 831 :=
  absurd he (by decide)
private theorem exists_832 (h35 : 35 < 832) (he : Even 832) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 832 :=
  by refine ⟨7, 7, 31, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_833 (h35 : 35 < 833) (he : Even 833) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 833 :=
  absurd he (by decide)
private theorem exists_834 (h35 : 35 < 834) (he : Even 834) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 834 :=
  by refine ⟨7, 11, 317, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_835 (h35 : 35 < 835) (he : Even 835) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 835 :=
  absurd he (by decide)
private theorem exists_836 (h35 : 35 < 836) (he : Even 836) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 836 :=
  by refine ⟨7, 11, 31, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_837 (h35 : 35 < 837) (he : Even 837) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 837 :=
  absurd he (by decide)
private theorem exists_838 (h35 : 35 < 838) (he : Even 838) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 838 :=
  by refine ⟨7, 7, 37, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_839 (h35 : 35 < 839) (he : Even 839) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 839 :=
  absurd he (by decide)
private theorem exists_840 (h35 : 35 < 840) (he : Even 840) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 840 :=
  by refine ⟨7, 17, 317, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_841 (h35 : 35 < 841) (he : Even 841) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 841 :=
  absurd he (by decide)
private theorem exists_842 (h35 : 35 < 842) (he : Even 842) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 842 :=
  by refine ⟨7, 11, 37, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_843 (h35 : 35 < 843) (he : Even 843) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 843 :=
  absurd he (by decide)
private theorem exists_844 (h35 : 35 < 844) (he : Even 844) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 844 :=
  by refine ⟨7, 19, 31, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_845 (h35 : 35 < 845) (he : Even 845) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 845 :=
  absurd he (by decide)
private theorem exists_846 (h35 : 35 < 846) (he : Even 846) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 846 :=
  by refine ⟨7, 131, 229, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_847 (h35 : 35 < 847) (he : Even 847) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 847 :=
  absurd he (by decide)
private theorem exists_848 (h35 : 35 < 848) (he : Even 848) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 848 :=
  by refine ⟨7, 7, 47, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_849 (h35 : 35 < 849) (he : Even 849) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 849 :=
  absurd he (by decide)
private theorem exists_850 (h35 : 35 < 850) (he : Even 850) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 850 :=
  by refine ⟨7, 19, 37, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_851 (h35 : 35 < 851) (he : Even 851) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 851 :=
  absurd he (by decide)
private theorem exists_852 (h35 : 35 < 852) (he : Even 852) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 852 :=
  by refine ⟨7, 7, 317, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_853 (h35 : 35 < 853) (he : Even 853) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 853 :=
  absurd he (by decide)
private theorem exists_854 (h35 : 35 < 854) (he : Even 854) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 854 :=
  by refine ⟨7, 7, 409, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_855 (h35 : 35 < 855) (he : Even 855) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 855 :=
  absurd he (by decide)
private theorem exists_856 (h35 : 35 < 856) (he : Even 856) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 856 :=
  by refine ⟨7, 11, 317, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_857 (h35 : 35 < 857) (he : Even 857) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 857 :=
  absurd he (by decide)
private theorem exists_858 (h35 : 35 < 858) (he : Even 858) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 858 :=
  by refine ⟨7, 11, 409, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_859 (h35 : 35 < 859) (he : Even 859) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 859 :=
  absurd he (by decide)
private theorem exists_860 (h35 : 35 < 860) (he : Even 860) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 860 :=
  by refine ⟨7, 7, 59, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_861 (h35 : 35 < 861) (he : Even 861) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 861 :=
  absurd he (by decide)
private theorem exists_862 (h35 : 35 < 862) (he : Even 862) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 862 :=
  by refine ⟨7, 17, 317, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_863 (h35 : 35 < 863) (he : Even 863) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 863 :=
  absurd he (by decide)
private theorem exists_864 (h35 : 35 < 864) (he : Even 864) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 864 :=
  by refine ⟨7, 11, 59, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_865 (h35 : 35 < 865) (he : Even 865) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 865 :=
  absurd he (by decide)
private theorem exists_866 (h35 : 35 < 866) (he : Even 866) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 866 :=
  by refine ⟨7, 19, 409, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_867 (h35 : 35 < 867) (he : Even 867) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 867 :=
  absurd he (by decide)
private theorem exists_868 (h35 : 35 < 868) (he : Even 868) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 868 :=
  by refine ⟨7, 37, 37, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_869 (h35 : 35 < 869) (he : Even 869) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 869 :=
  absurd he (by decide)
private theorem exists_870 (h35 : 35 < 870) (he : Even 870) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 870 :=
  by refine ⟨7, 17, 59, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_871 (h35 : 35 < 871) (he : Even 871) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 871 :=
  absurd he (by decide)
private theorem exists_872 (h35 : 35 < 872) (he : Even 872) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 872 :=
  by refine ⟨7, 7, 317, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_873 (h35 : 35 < 873) (he : Even 873) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 873 :=
  absurd he (by decide)
private theorem exists_874 (h35 : 35 < 874) (he : Even 874) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 874 :=
  by refine ⟨7, 229, 229, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_875 (h35 : 35 < 875) (he : Even 875) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 875 :=
  absurd he (by decide)
private theorem exists_876 (h35 : 35 < 876) (he : Even 876) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 876 :=
  by refine ⟨7, 7, 431, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_877 (h35 : 35 < 877) (he : Even 877) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 877 :=
  absurd he (by decide)
private theorem exists_878 (h35 : 35 < 878) (he : Even 878) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 878 :=
  by refine ⟨7, 31, 409, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_879 (h35 : 35 < 879) (he : Even 879) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 879 :=
  absurd he (by decide)
private theorem exists_880 (h35 : 35 < 880) (he : Even 880) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 880 :=
  by refine ⟨7, 7, 79, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_881 (h35 : 35 < 881) (he : Even 881) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 881 :=
  absurd he (by decide)
private theorem exists_882 (h35 : 35 < 882) (he : Even 882) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 882 :=
  by refine ⟨7, 17, 317, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_883 (h35 : 35 < 883) (he : Even 883) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 883 :=
  absurd he (by decide)
private theorem exists_884 (h35 : 35 < 884) (he : Even 884) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 884 :=
  by refine ⟨7, 7, 131, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_885 (h35 : 35 < 885) (he : Even 885) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 885 :=
  absurd he (by decide)
private theorem exists_886 (h35 : 35 < 886) (he : Even 886) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 886 :=
  by refine ⟨7, 17, 431, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_887 (h35 : 35 < 887) (he : Even 887) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 887 :=
  absurd he (by decide)
private theorem exists_888 (h35 : 35 < 888) (he : Even 888) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 888 :=
  by refine ⟨7, 11, 131, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_889 (h35 : 35 < 889) (he : Even 889) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 889 :=
  absurd he (by decide)
private theorem exists_890 (h35 : 35 < 890) (he : Even 890) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 890 :=
  by refine ⟨7, 17, 79, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_891 (h35 : 35 < 891) (he : Even 891) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 891 :=
  absurd he (by decide)
private theorem exists_892 (h35 : 35 < 892) (he : Even 892) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 892 :=
  by refine ⟨7, 19, 79, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_893 (h35 : 35 < 893) (he : Even 893) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 893 :=
  absurd he (by decide)
private theorem exists_894 (h35 : 35 < 894) (he : Even 894) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 894 :=
  by refine ⟨7, 17, 131, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_895 (h35 : 35 < 895) (he : Even 895) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 895 :=
  absurd he (by decide)
private theorem exists_896 (h35 : 35 < 896) (he : Even 896) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 896 :=
  by refine ⟨7, 19, 131, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_897 (h35 : 35 < 897) (he : Even 897) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 897 :=
  absurd he (by decide)
private theorem exists_898 (h35 : 35 < 898) (he : Even 898) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 898 :=
  by refine ⟨7, 157, 367, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_899 (h35 : 35 < 899) (he : Even 899) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 899 :=
  absurd he (by decide)
private theorem exists_900 (h35 : 35 < 900) (he : Even 900) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 900 :=
  by refine ⟨7, 31, 431, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_751 h0 h1
  · exact exists_752 h0 h1
  · exact exists_753 h0 h1
  · exact exists_754 h0 h1
  · exact exists_755 h0 h1
  · exact exists_756 h0 h1
  · exact exists_757 h0 h1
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
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_776 h0 h1
  · exact exists_777 h0 h1
  · exact exists_778 h0 h1
  · exact exists_779 h0 h1
  · exact exists_780 h0 h1
  · exact exists_781 h0 h1
  · exact exists_782 h0 h1
  · exact exists_783 h0 h1
  · exact exists_784 h0 h1
  · exact exists_785 h0 h1
  · exact exists_786 h0 h1
  · exact exists_787 h0 h1
  · exact exists_788 h0 h1
  · exact exists_789 h0 h1
  · exact exists_790 h0 h1
  · exact exists_791 h0 h1
  · exact exists_792 h0 h1
  · exact exists_793 h0 h1
  · exact exists_794 h0 h1
  · exact exists_795 h0 h1
  · exact exists_796 h0 h1
  · exact exists_797 h0 h1
  · exact exists_798 h0 h1
  · exact exists_799 h0 h1
  · exact exists_800 h0 h1
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_801 h0 h1
  · exact exists_802 h0 h1
  · exact exists_803 h0 h1
  · exact exists_804 h0 h1
  · exact exists_805 h0 h1
  · exact exists_806 h0 h1
  · exact exists_807 h0 h1
  · exact exists_808 h0 h1
  · exact exists_809 h0 h1
  · exact exists_810 h0 h1
  · exact exists_811 h0 h1
  · exact exists_812 h0 h1
  · exact exists_813 h0 h1
  · exact exists_814 h0 h1
  · exact exists_815 h0 h1
  · exact exists_816 h0 h1
  · exact exists_817 h0 h1
  · exact exists_818 h0 h1
  · exact exists_819 h0 h1
  · exact exists_820 h0 h1
  · exact exists_821 h0 h1
  · exact exists_822 h0 h1
  · exact exists_823 h0 h1
  · exact exists_824 h0 h1
  · exact exists_825 h0 h1
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_826 h0 h1
  · exact exists_827 h0 h1
  · exact exists_828 h0 h1
  · exact exists_829 h0 h1
  · exact exists_830 h0 h1
  · exact exists_831 h0 h1
  · exact exists_832 h0 h1
  · exact exists_833 h0 h1
  · exact exists_834 h0 h1
  · exact exists_835 h0 h1
  · exact exists_836 h0 h1
  · exact exists_837 h0 h1
  · exact exists_838 h0 h1
  · exact exists_839 h0 h1
  · exact exists_840 h0 h1
  · exact exists_841 h0 h1
  · exact exists_842 h0 h1
  · exact exists_843 h0 h1
  · exact exists_844 h0 h1
  · exact exists_845 h0 h1
  · exact exists_846 h0 h1
  · exact exists_847 h0 h1
  · exact exists_848 h0 h1
  · exact exists_849 h0 h1
  · exact exists_850 h0 h1
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_851 h0 h1
  · exact exists_852 h0 h1
  · exact exists_853 h0 h1
  · exact exists_854 h0 h1
  · exact exists_855 h0 h1
  · exact exists_856 h0 h1
  · exact exists_857 h0 h1
  · exact exists_858 h0 h1
  · exact exists_859 h0 h1
  · exact exists_860 h0 h1
  · exact exists_861 h0 h1
  · exact exists_862 h0 h1
  · exact exists_863 h0 h1
  · exact exists_864 h0 h1
  · exact exists_865 h0 h1
  · exact exists_866 h0 h1
  · exact exists_867 h0 h1
  · exact exists_868 h0 h1
  · exact exists_869 h0 h1
  · exact exists_870 h0 h1
  · exact exists_871 h0 h1
  · exact exists_872 h0 h1
  · exact exists_873 h0 h1
  · exact exists_874 h0 h1
  · exact exists_875 h0 h1
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_876 h0 h1
  · exact exists_877 h0 h1
  · exact exists_878 h0 h1
  · exact exists_879 h0 h1
  · exact exists_880 h0 h1
  · exact exists_881 h0 h1
  · exact exists_882 h0 h1
  · exact exists_883 h0 h1
  · exact exists_884 h0 h1
  · exact exists_885 h0 h1
  · exact exists_886 h0 h1
  · exact exists_887 h0 h1
  · exact exists_888 h0 h1
  · exact exists_889 h0 h1
  · exact exists_890 h0 h1
  · exact exists_891 h0 h1
  · exact exists_892 h0 h1
  · exact exists_893 h0 h1
  · exact exists_894 h0 h1
  · exact exists_895 h0 h1
  · exact exists_896 h0 h1
  · exact exists_897 h0 h1
  · exact exists_898 h0 h1
  · exact exists_899 h0 h1
  · exact exists_900 h0 h1

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0 h1
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0 h1
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0 h1
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0 h1
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0 h1
  exact block_876_900 n h876 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → 35 < n → Even n → ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n

def H2 : Prop := ∀ n : ℕ, 900 < n → 35 < n → Even n → ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a230223_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a230223_R1_H2_R1_H2_R1_H2_R1_H2_R1
