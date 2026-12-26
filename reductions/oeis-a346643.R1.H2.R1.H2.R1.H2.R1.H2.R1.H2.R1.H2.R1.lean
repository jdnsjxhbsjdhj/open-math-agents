import OMAReductions.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a346643.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a346643

private theorem exists_751 (he : Even 751) (h16 : ¬ (16 ∣ 751)) (hne : 751 ≠ 158) : ∃ w x y z : ℕ, P 751 w x y z :=
  absurd he (by decide)
private theorem exists_752 (he : Even 752) (h16 : ¬ (16 ∣ 752)) (hne : 752 ≠ 158) : ∃ w x y z : ℕ, P 752 w x y z :=
  absurd (by decide) h16
private theorem exists_753 (he : Even 753) (h16 : ¬ (16 ∣ 753)) (hne : 753 ≠ 158) : ∃ w x y z : ℕ, P 753 w x y z :=
  absurd he (by decide)
private theorem exists_754 (he : Even 754) (h16 : ¬ (16 ∣ 754)) (hne : 754 ≠ 158) : ∃ w x y z : ℕ, P 754 w x y z :=
  ⟨16, 15, 2, 0, by unfold P; norm_num⟩
private theorem exists_755 (he : Even 755) (h16 : ¬ (16 ∣ 755)) (hne : 755 ≠ 158) : ∃ w x y z : ℕ, P 755 w x y z :=
  absurd he (by decide)
private theorem exists_756 (he : Even 756) (h16 : ¬ (16 ∣ 756)) (hne : 756 ≠ 158) : ∃ w x y z : ℕ, P 756 w x y z :=
  ⟨25, 8, 1, 0, by unfold P; norm_num⟩
private theorem exists_757 (he : Even 757) (h16 : ¬ (16 ∣ 757)) (hne : 757 ≠ 158) : ∃ w x y z : ℕ, P 757 w x y z :=
  absurd he (by decide)
private theorem exists_758 (he : Even 758) (h16 : ¬ (16 ∣ 758)) (hne : 758 ≠ 158) : ∃ w x y z : ℕ, P 758 w x y z :=
  ⟨6, 19, 0, 0, by unfold P; norm_num⟩
private theorem exists_759 (he : Even 759) (h16 : ¬ (16 ∣ 759)) (hne : 759 ≠ 158) : ∃ w x y z : ℕ, P 759 w x y z :=
  absurd he (by decide)
private theorem exists_760 (he : Even 760) (h16 : ¬ (16 ∣ 760)) (hne : 760 ≠ 158) : ∃ w x y z : ℕ, P 760 w x y z :=
  ⟨8, 18, 2, 0, by unfold P; norm_num⟩
private theorem exists_761 (he : Even 761) (h16 : ¬ (16 ∣ 761)) (hne : 761 ≠ 158) : ∃ w x y z : ℕ, P 761 w x y z :=
  absurd he (by decide)
private theorem exists_762 (he : Even 762) (h16 : ¬ (16 ∣ 762)) (hne : 762 ≠ 158) : ∃ w x y z : ℕ, P 762 w x y z :=
  ⟨6, 19, 0, 1, by unfold P; norm_num⟩
private theorem exists_763 (he : Even 763) (h16 : ¬ (16 ∣ 763)) (hne : 763 ≠ 158) : ∃ w x y z : ℕ, P 763 w x y z :=
  absurd he (by decide)
private theorem exists_764 (he : Even 764) (h16 : ¬ (16 ∣ 764)) (hne : 764 ≠ 158) : ∃ w x y z : ℕ, P 764 w x y z :=
  ⟨27, 4, 1, 0, by unfold P; norm_num⟩
private theorem exists_765 (he : Even 765) (h16 : ¬ (16 ∣ 765)) (hne : 765 ≠ 158) : ∃ w x y z : ℕ, P 765 w x y z :=
  absurd he (by decide)
private theorem exists_766 (he : Even 766) (h16 : ¬ (16 ∣ 766)) (hne : 766 ≠ 158) : ∃ w x y z : ℕ, P 766 w x y z :=
  ⟨19, 9, 3, 0, by unfold P; norm_num⟩
private theorem exists_767 (he : Even 767) (h16 : ¬ (16 ∣ 767)) (hne : 767 ≠ 158) : ∃ w x y z : ℕ, P 767 w x y z :=
  absurd he (by decide)
private theorem exists_768 (he : Even 768) (h16 : ¬ (16 ∣ 768)) (hne : 768 ≠ 158) : ∃ w x y z : ℕ, P 768 w x y z :=
  absurd (by decide) h16
private theorem exists_769 (he : Even 769) (h16 : ¬ (16 ∣ 769)) (hne : 769 ≠ 158) : ∃ w x y z : ℕ, P 769 w x y z :=
  absurd he (by decide)
private theorem exists_770 (he : Even 770) (h16 : ¬ (16 ∣ 770)) (hne : 770 ≠ 158) : ∃ w x y z : ℕ, P 770 w x y z :=
  ⟨12, 17, 2, 0, by unfold P; norm_num⟩
private theorem exists_771 (he : Even 771) (h16 : ¬ (16 ∣ 771)) (hne : 771 ≠ 158) : ∃ w x y z : ℕ, P 771 w x y z :=
  absurd he (by decide)
private theorem exists_772 (he : Even 772) (h16 : ¬ (16 ∣ 772)) (hne : 772 ≠ 158) : ∃ w x y z : ℕ, P 772 w x y z :=
  ⟨22, 12, 0, 0, by unfold P; norm_num⟩
private theorem exists_773 (he : Even 773) (h16 : ¬ (16 ∣ 773)) (hne : 773 ≠ 158) : ∃ w x y z : ℕ, P 773 w x y z :=
  absurd he (by decide)
private theorem exists_774 (he : Even 774) (h16 : ¬ (16 ∣ 774)) (hne : 774 ≠ 158) : ∃ w x y z : ℕ, P 774 w x y z :=
  ⟨26, 7, 0, 0, by unfold P; norm_num⟩
private theorem exists_775 (he : Even 775) (h16 : ¬ (16 ∣ 775)) (hne : 775 ≠ 158) : ∃ w x y z : ℕ, P 775 w x y z :=
  absurd he (by decide)
private theorem exists_776 (he : Even 776) (h16 : ¬ (16 ∣ 776)) (hne : 776 ≠ 158) : ∃ w x y z : ℕ, P 776 w x y z :=
  ⟨24, 10, 0, 0, by unfold P; norm_num⟩
private theorem exists_777 (he : Even 777) (h16 : ¬ (16 ∣ 777)) (hne : 777 ≠ 158) : ∃ w x y z : ℕ, P 777 w x y z :=
  absurd he (by decide)
private theorem exists_778 (he : Even 778) (h16 : ¬ (16 ∣ 778)) (hne : 778 ≠ 158) : ∃ w x y z : ℕ, P 778 w x y z :=
  ⟨26, 7, 0, 1, by unfold P; norm_num⟩
private theorem exists_779 (he : Even 779) (h16 : ¬ (16 ∣ 779)) (hne : 779 ≠ 158) : ∃ w x y z : ℕ, P 779 w x y z :=
  absurd he (by decide)
private theorem exists_780 (he : Even 780) (h16 : ¬ (16 ∣ 780)) (hne : 780 ≠ 158) : ∃ w x y z : ℕ, P 780 w x y z :=
  ⟨23, 2, 3, 0, by unfold P; norm_num⟩
private theorem exists_781 (he : Even 781) (h16 : ¬ (16 ∣ 781)) (hne : 781 ≠ 158) : ∃ w x y z : ℕ, P 781 w x y z :=
  absurd he (by decide)
private theorem exists_782 (he : Even 782) (h16 : ¬ (16 ∣ 782)) (hne : 782 ≠ 158) : ∃ w x y z : ℕ, P 782 w x y z :=
  ⟨27, 5, 1, 0, by unfold P; norm_num⟩
private theorem exists_783 (he : Even 783) (h16 : ¬ (16 ∣ 783)) (hne : 783 ≠ 158) : ∃ w x y z : ℕ, P 783 w x y z :=
  absurd he (by decide)
private theorem exists_784 (he : Even 784) (h16 : ¬ (16 ∣ 784)) (hne : 784 ≠ 158) : ∃ w x y z : ℕ, P 784 w x y z :=
  absurd (by decide) h16
private theorem exists_785 (he : Even 785) (h16 : ¬ (16 ∣ 785)) (hne : 785 ≠ 158) : ∃ w x y z : ℕ, P 785 w x y z :=
  absurd he (by decide)
private theorem exists_786 (he : Even 786) (h16 : ¬ (16 ∣ 786)) (hne : 786 ≠ 158) : ∃ w x y z : ℕ, P 786 w x y z :=
  ⟨28, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_787 (he : Even 787) (h16 : ¬ (16 ∣ 787)) (hne : 787 ≠ 158) : ∃ w x y z : ℕ, P 787 w x y z :=
  absurd he (by decide)
private theorem exists_788 (he : Even 788) (h16 : ¬ (16 ∣ 788)) (hne : 788 ≠ 158) : ∃ w x y z : ℕ, P 788 w x y z :=
  ⟨28, 0, 0, 1, by unfold P; norm_num⟩
private theorem exists_789 (he : Even 789) (h16 : ¬ (16 ∣ 789)) (hne : 789 ≠ 158) : ∃ w x y z : ℕ, P 789 w x y z :=
  absurd he (by decide)
private theorem exists_790 (he : Even 790) (h16 : ¬ (16 ∣ 790)) (hne : 790 ≠ 158) : ∃ w x y z : ℕ, P 790 w x y z :=
  ⟨25, 9, 1, 0, by unfold P; norm_num⟩
private theorem exists_791 (he : Even 791) (h16 : ¬ (16 ∣ 791)) (hne : 791 ≠ 158) : ∃ w x y z : ℕ, P 791 w x y z :=
  absurd he (by decide)
private theorem exists_792 (he : Even 792) (h16 : ¬ (16 ∣ 792)) (hne : 792 ≠ 158) : ∃ w x y z : ℕ, P 792 w x y z :=
  ⟨28, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_793 (he : Even 793) (h16 : ¬ (16 ∣ 793)) (hne : 793 ≠ 158) : ∃ w x y z : ℕ, P 793 w x y z :=
  absurd he (by decide)
private theorem exists_794 (he : Even 794) (h16 : ¬ (16 ∣ 794)) (hne : 794 ≠ 158) : ∃ w x y z : ℕ, P 794 w x y z :=
  ⟨25, 9, 1, 1, by unfold P; norm_num⟩
private theorem exists_795 (he : Even 795) (h16 : ¬ (16 ∣ 795)) (hne : 795 ≠ 158) : ∃ w x y z : ℕ, P 795 w x y z :=
  absurd he (by decide)
private theorem exists_796 (he : Even 796) (h16 : ¬ (16 ∣ 796)) (hne : 796 ≠ 158) : ∃ w x y z : ℕ, P 796 w x y z :=
  ⟨26, 6, 2, 0, by unfold P; norm_num⟩
private theorem exists_797 (he : Even 797) (h16 : ¬ (16 ∣ 797)) (hne : 797 ≠ 158) : ∃ w x y z : ℕ, P 797 w x y z :=
  absurd he (by decide)
private theorem exists_798 (he : Even 798) (h16 : ¬ (16 ∣ 798)) (hne : 798 ≠ 158) : ∃ w x y z : ℕ, P 798 w x y z :=
  ⟨27, 1, 1, 2, by unfold P; norm_num⟩
private theorem exists_799 (he : Even 799) (h16 : ¬ (16 ∣ 799)) (hne : 799 ≠ 158) : ∃ w x y z : ℕ, P 799 w x y z :=
  absurd he (by decide)
private theorem exists_800 (he : Even 800) (h16 : ¬ (16 ∣ 800)) (hne : 800 ≠ 158) : ∃ w x y z : ℕ, P 800 w x y z :=
  absurd (by decide) h16
private theorem exists_801 (he : Even 801) (h16 : ¬ (16 ∣ 801)) (hne : 801 ≠ 158) : ∃ w x y z : ℕ, P 801 w x y z :=
  absurd he (by decide)
private theorem exists_802 (he : Even 802) (h16 : ¬ (16 ∣ 802)) (hne : 802 ≠ 158) : ∃ w x y z : ℕ, P 802 w x y z :=
  ⟨28, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_803 (he : Even 803) (h16 : ¬ (16 ∣ 803)) (hne : 803 ≠ 158) : ∃ w x y z : ℕ, P 803 w x y z :=
  absurd he (by decide)
private theorem exists_804 (he : Even 804) (h16 : ¬ (16 ∣ 804)) (hne : 804 ≠ 158) : ∃ w x y z : ℕ, P 804 w x y z :=
  ⟨26, 8, 0, 0, by unfold P; norm_num⟩
private theorem exists_805 (he : Even 805) (h16 : ¬ (16 ∣ 805)) (hne : 805 ≠ 158) : ∃ w x y z : ℕ, P 805 w x y z :=
  absurd he (by decide)
private theorem exists_806 (he : Even 806) (h16 : ¬ (16 ∣ 806)) (hne : 806 ≠ 158) : ∃ w x y z : ℕ, P 806 w x y z :=
  ⟨15, 17, 1, 0, by unfold P; norm_num⟩
private theorem exists_807 (he : Even 807) (h16 : ¬ (16 ∣ 807)) (hne : 807 ≠ 158) : ∃ w x y z : ℕ, P 807 w x y z :=
  absurd he (by decide)
private theorem exists_808 (he : Even 808) (h16 : ¬ (16 ∣ 808)) (hne : 808 ≠ 158) : ∃ w x y z : ℕ, P 808 w x y z :=
  ⟨26, 8, 0, 1, by unfold P; norm_num⟩
private theorem exists_809 (he : Even 809) (h16 : ¬ (16 ∣ 809)) (hne : 809 ≠ 158) : ∃ w x y z : ℕ, P 809 w x y z :=
  absurd he (by decide)
private theorem exists_810 (he : Even 810) (h16 : ¬ (16 ∣ 810)) (hne : 810 ≠ 158) : ∃ w x y z : ℕ, P 810 w x y z :=
  ⟨15, 17, 1, 1, by unfold P; norm_num⟩
private theorem exists_811 (he : Even 811) (h16 : ¬ (16 ∣ 811)) (hne : 811 ≠ 158) : ∃ w x y z : ℕ, P 811 w x y z :=
  absurd he (by decide)
private theorem exists_812 (he : Even 812) (h16 : ¬ (16 ∣ 812)) (hne : 812 ≠ 158) : ∃ w x y z : ℕ, P 812 w x y z :=
  ⟨3, 20, 1, 0, by unfold P; norm_num⟩
private theorem exists_813 (he : Even 813) (h16 : ¬ (16 ∣ 813)) (hne : 813 ≠ 158) : ∃ w x y z : ℕ, P 813 w x y z :=
  absurd he (by decide)
private theorem exists_814 (he : Even 814) (h16 : ¬ (16 ∣ 814)) (hne : 814 ≠ 158) : ∃ w x y z : ℕ, P 814 w x y z :=
  ⟨19, 15, 1, 0, by unfold P; norm_num⟩
private theorem exists_815 (he : Even 815) (h16 : ¬ (16 ∣ 815)) (hne : 815 ≠ 158) : ∃ w x y z : ℕ, P 815 w x y z :=
  absurd he (by decide)
private theorem exists_816 (he : Even 816) (h16 : ¬ (16 ∣ 816)) (hne : 816 ≠ 158) : ∃ w x y z : ℕ, P 816 w x y z :=
  absurd (by decide) h16
private theorem exists_817 (he : Even 817) (h16 : ¬ (16 ∣ 817)) (hne : 817 ≠ 158) : ∃ w x y z : ℕ, P 817 w x y z :=
  absurd he (by decide)
private theorem exists_818 (he : Even 818) (h16 : ¬ (16 ∣ 818)) (hne : 818 ≠ 158) : ∃ w x y z : ℕ, P 818 w x y z :=
  ⟨24, 11, 0, 0, by unfold P; norm_num⟩
private theorem exists_819 (he : Even 819) (h16 : ¬ (16 ∣ 819)) (hne : 819 ≠ 158) : ∃ w x y z : ℕ, P 819 w x y z :=
  absurd he (by decide)
private theorem exists_820 (he : Even 820) (h16 : ¬ (16 ∣ 820)) (hne : 820 ≠ 158) : ∃ w x y z : ℕ, P 820 w x y z :=
  ⟨23, 12, 1, 0, by unfold P; norm_num⟩
private theorem exists_821 (he : Even 821) (h16 : ¬ (16 ∣ 821)) (hne : 821 ≠ 158) : ∃ w x y z : ℕ, P 821 w x y z :=
  absurd he (by decide)
private theorem exists_822 (he : Even 822) (h16 : ¬ (16 ∣ 822)) (hne : 822 ≠ 158) : ∃ w x y z : ℕ, P 822 w x y z :=
  ⟨22, 13, 0, 0, by unfold P; norm_num⟩
private theorem exists_823 (he : Even 823) (h16 : ¬ (16 ∣ 823)) (hne : 823 ≠ 158) : ∃ w x y z : ℕ, P 823 w x y z :=
  absurd he (by decide)
private theorem exists_824 (he : Even 824) (h16 : ¬ (16 ∣ 824)) (hne : 824 ≠ 158) : ∃ w x y z : ℕ, P 824 w x y z :=
  ⟨24, 10, 2, 0, by unfold P; norm_num⟩
private theorem exists_825 (he : Even 825) (h16 : ¬ (16 ∣ 825)) (hne : 825 ≠ 158) : ∃ w x y z : ℕ, P 825 w x y z :=
  absurd he (by decide)
private theorem exists_826 (he : Even 826) (h16 : ¬ (16 ∣ 826)) (hne : 826 ≠ 158) : ∃ w x y z : ℕ, P 826 w x y z :=
  ⟨22, 13, 0, 1, by unfold P; norm_num⟩
private theorem exists_827 (he : Even 827) (h16 : ¬ (16 ∣ 827)) (hne : 827 ≠ 158) : ∃ w x y z : ℕ, P 827 w x y z :=
  absurd he (by decide)
private theorem exists_828 (he : Even 828) (h16 : ¬ (16 ∣ 828)) (hne : 828 ≠ 158) : ∃ w x y z : ℕ, P 828 w x y z :=
  ⟨25, 10, 1, 0, by unfold P; norm_num⟩
private theorem exists_829 (he : Even 829) (h16 : ¬ (16 ∣ 829)) (hne : 829 ≠ 158) : ∃ w x y z : ℕ, P 829 w x y z :=
  absurd he (by decide)
private theorem exists_830 (he : Even 830) (h16 : ¬ (16 ∣ 830)) (hne : 830 ≠ 158) : ∃ w x y z : ℕ, P 830 w x y z :=
  ⟨27, 7, 1, 0, by unfold P; norm_num⟩
private theorem exists_831 (he : Even 831) (h16 : ¬ (16 ∣ 831)) (hne : 831 ≠ 158) : ∃ w x y z : ℕ, P 831 w x y z :=
  absurd he (by decide)
private theorem exists_832 (he : Even 832) (h16 : ¬ (16 ∣ 832)) (hne : 832 ≠ 158) : ∃ w x y z : ℕ, P 832 w x y z :=
  absurd (by decide) h16
private theorem exists_833 (he : Even 833) (h16 : ¬ (16 ∣ 833)) (hne : 833 ≠ 158) : ∃ w x y z : ℕ, P 833 w x y z :=
  absurd he (by decide)
private theorem exists_834 (he : Even 834) (h16 : ¬ (16 ∣ 834)) (hne : 834 ≠ 158) : ∃ w x y z : ℕ, P 834 w x y z :=
  ⟨28, 5, 0, 0, by unfold P; norm_num⟩
private theorem exists_835 (he : Even 835) (h16 : ¬ (16 ∣ 835)) (hne : 835 ≠ 158) : ∃ w x y z : ℕ, P 835 w x y z :=
  absurd he (by decide)
private theorem exists_836 (he : Even 836) (h16 : ¬ (16 ∣ 836)) (hne : 836 ≠ 158) : ∃ w x y z : ℕ, P 836 w x y z :=
  ⟨18, 16, 0, 0, by unfold P; norm_num⟩
private theorem exists_837 (he : Even 837) (h16 : ¬ (16 ∣ 837)) (hne : 837 ≠ 158) : ∃ w x y z : ℕ, P 837 w x y z :=
  absurd he (by decide)
private theorem exists_838 (he : Even 838) (h16 : ¬ (16 ∣ 838)) (hne : 838 ≠ 158) : ∃ w x y z : ℕ, P 838 w x y z :=
  ⟨26, 9, 0, 0, by unfold P; norm_num⟩
private theorem exists_839 (he : Even 839) (h16 : ¬ (16 ∣ 839)) (hne : 839 ≠ 158) : ∃ w x y z : ℕ, P 839 w x y z :=
  absurd he (by decide)
private theorem exists_840 (he : Even 840) (h16 : ¬ (16 ∣ 840)) (hne : 840 ≠ 158) : ∃ w x y z : ℕ, P 840 w x y z :=
  ⟨28, 2, 2, 0, by unfold P; norm_num⟩
private theorem exists_841 (he : Even 841) (h16 : ¬ (16 ∣ 841)) (hne : 841 ≠ 158) : ∃ w x y z : ℕ, P 841 w x y z :=
  absurd he (by decide)
private theorem exists_842 (he : Even 842) (h16 : ¬ (16 ∣ 842)) (hne : 842 ≠ 158) : ∃ w x y z : ℕ, P 842 w x y z :=
  ⟨26, 9, 0, 1, by unfold P; norm_num⟩
private theorem exists_843 (he : Even 843) (h16 : ¬ (16 ∣ 843)) (hne : 843 ≠ 158) : ∃ w x y z : ℕ, P 843 w x y z :=
  absurd he (by decide)
private theorem exists_844 (he : Even 844) (h16 : ¬ (16 ∣ 844)) (hne : 844 ≠ 158) : ∃ w x y z : ℕ, P 844 w x y z :=
  ⟨14, 18, 0, 0, by unfold P; norm_num⟩
private theorem exists_845 (he : Even 845) (h16 : ¬ (16 ∣ 845)) (hne : 845 ≠ 158) : ∃ w x y z : ℕ, P 845 w x y z :=
  absurd he (by decide)
private theorem exists_846 (he : Even 846) (h16 : ¬ (16 ∣ 846)) (hne : 846 ≠ 158) : ∃ w x y z : ℕ, P 846 w x y z :=
  ⟨29, 1, 1, 0, by unfold P; norm_num⟩
private theorem exists_847 (he : Even 847) (h16 : ¬ (16 ∣ 847)) (hne : 847 ≠ 158) : ∃ w x y z : ℕ, P 847 w x y z :=
  absurd he (by decide)
private theorem exists_848 (he : Even 848) (h16 : ¬ (16 ∣ 848)) (hne : 848 ≠ 158) : ∃ w x y z : ℕ, P 848 w x y z :=
  absurd (by decide) h16
private theorem exists_849 (he : Even 849) (h16 : ¬ (16 ∣ 849)) (hne : 849 ≠ 158) : ∃ w x y z : ℕ, P 849 w x y z :=
  absurd he (by decide)
private theorem exists_850 (he : Even 850) (h16 : ¬ (16 ∣ 850)) (hne : 850 ≠ 158) : ∃ w x y z : ℕ, P 850 w x y z :=
  ⟨20, 15, 0, 0, by unfold P; norm_num⟩
private theorem exists_851 (he : Even 851) (h16 : ¬ (16 ∣ 851)) (hne : 851 ≠ 158) : ∃ w x y z : ℕ, P 851 w x y z :=
  absurd he (by decide)
private theorem exists_852 (he : Even 852) (h16 : ¬ (16 ∣ 852)) (hne : 852 ≠ 158) : ∃ w x y z : ℕ, P 852 w x y z :=
  ⟨29, 2, 1, 0, by unfold P; norm_num⟩
private theorem exists_853 (he : Even 853) (h16 : ¬ (16 ∣ 853)) (hne : 853 ≠ 158) : ∃ w x y z : ℕ, P 853 w x y z :=
  absurd he (by decide)
private theorem exists_854 (he : Even 854) (h16 : ¬ (16 ∣ 854)) (hne : 854 ≠ 158) : ∃ w x y z : ℕ, P 854 w x y z :=
  ⟨6, 5, 4, 0, by unfold P; norm_num⟩
private theorem exists_855 (he : Even 855) (h16 : ¬ (16 ∣ 855)) (hne : 855 ≠ 158) : ∃ w x y z : ℕ, P 855 w x y z :=
  absurd he (by decide)
private theorem exists_856 (he : Even 856) (h16 : ¬ (16 ∣ 856)) (hne : 856 ≠ 158) : ∃ w x y z : ℕ, P 856 w x y z :=
  ⟨28, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_857 (he : Even 857) (h16 : ¬ (16 ∣ 857)) (hne : 857 ≠ 158) : ∃ w x y z : ℕ, P 857 w x y z :=
  absurd he (by decide)
private theorem exists_858 (he : Even 858) (h16 : ¬ (16 ∣ 858)) (hne : 858 ≠ 158) : ∃ w x y z : ℕ, P 858 w x y z :=
  ⟨6, 5, 4, 1, by unfold P; norm_num⟩
private theorem exists_859 (he : Even 859) (h16 : ¬ (16 ∣ 859)) (hne : 859 ≠ 158) : ∃ w x y z : ℕ, P 859 w x y z :=
  absurd he (by decide)
private theorem exists_860 (he : Even 860) (h16 : ¬ (16 ∣ 860)) (hne : 860 ≠ 158) : ∃ w x y z : ℕ, P 860 w x y z :=
  ⟨27, 8, 1, 0, by unfold P; norm_num⟩
private theorem exists_861 (he : Even 861) (h16 : ¬ (16 ∣ 861)) (hne : 861 ≠ 158) : ∃ w x y z : ℕ, P 861 w x y z :=
  absurd he (by decide)
private theorem exists_862 (he : Even 862) (h16 : ¬ (16 ∣ 862)) (hne : 862 ≠ 158) : ∃ w x y z : ℕ, P 862 w x y z :=
  ⟨29, 3, 1, 0, by unfold P; norm_num⟩
private theorem exists_863 (he : Even 863) (h16 : ¬ (16 ∣ 863)) (hne : 863 ≠ 158) : ∃ w x y z : ℕ, P 863 w x y z :=
  absurd he (by decide)
private theorem exists_864 (he : Even 864) (h16 : ¬ (16 ∣ 864)) (hne : 864 ≠ 158) : ∃ w x y z : ℕ, P 864 w x y z :=
  absurd (by decide) h16
private theorem exists_865 (he : Even 865) (h16 : ¬ (16 ∣ 865)) (hne : 865 ≠ 158) : ∃ w x y z : ℕ, P 865 w x y z :=
  absurd he (by decide)
private theorem exists_866 (he : Even 866) (h16 : ¬ (16 ∣ 866)) (hne : 866 ≠ 158) : ∃ w x y z : ℕ, P 866 w x y z :=
  ⟨12, 19, 0, 0, by unfold P; norm_num⟩
private theorem exists_867 (he : Even 867) (h16 : ¬ (16 ∣ 867)) (hne : 867 ≠ 158) : ∃ w x y z : ℕ, P 867 w x y z :=
  absurd he (by decide)
private theorem exists_868 (he : Even 868) (h16 : ¬ (16 ∣ 868)) (hne : 868 ≠ 158) : ∃ w x y z : ℕ, P 868 w x y z :=
  ⟨25, 0, 3, 0, by unfold P; norm_num⟩
private theorem exists_869 (he : Even 869) (h16 : ¬ (16 ∣ 869)) (hne : 869 ≠ 158) : ∃ w x y z : ℕ, P 869 w x y z :=
  absurd he (by decide)
private theorem exists_870 (he : Even 870) (h16 : ¬ (16 ∣ 870)) (hne : 870 ≠ 158) : ∃ w x y z : ℕ, P 870 w x y z :=
  ⟨25, 11, 1, 0, by unfold P; norm_num⟩
private theorem exists_871 (he : Even 871) (h16 : ¬ (16 ∣ 871)) (hne : 871 ≠ 158) : ∃ w x y z : ℕ, P 871 w x y z :=
  absurd he (by decide)
private theorem exists_872 (he : Even 872) (h16 : ¬ (16 ∣ 872)) (hne : 872 ≠ 158) : ∃ w x y z : ℕ, P 872 w x y z :=
  ⟨25, 0, 3, 1, by unfold P; norm_num⟩
private theorem exists_873 (he : Even 873) (h16 : ¬ (16 ∣ 873)) (hne : 873 ≠ 158) : ∃ w x y z : ℕ, P 873 w x y z :=
  absurd he (by decide)
private theorem exists_874 (he : Even 874) (h16 : ¬ (16 ∣ 874)) (hne : 874 ≠ 158) : ∃ w x y z : ℕ, P 874 w x y z :=
  ⟨25, 11, 1, 1, by unfold P; norm_num⟩
private theorem exists_875 (he : Even 875) (h16 : ¬ (16 ∣ 875)) (hne : 875 ≠ 158) : ∃ w x y z : ℕ, P 875 w x y z :=
  absurd he (by decide)
private theorem exists_876 (he : Even 876) (h16 : ¬ (16 ∣ 876)) (hne : 876 ≠ 158) : ∃ w x y z : ℕ, P 876 w x y z :=
  ⟨26, 10, 0, 0, by unfold P; norm_num⟩
private theorem exists_877 (he : Even 877) (h16 : ¬ (16 ∣ 877)) (hne : 877 ≠ 158) : ∃ w x y z : ℕ, P 877 w x y z :=
  absurd he (by decide)
private theorem exists_878 (he : Even 878) (h16 : ¬ (16 ∣ 878)) (hne : 878 ≠ 158) : ∃ w x y z : ℕ, P 878 w x y z :=
  ⟨19, 15, 1, 2, by unfold P; norm_num⟩
private theorem exists_879 (he : Even 879) (h16 : ¬ (16 ∣ 879)) (hne : 879 ≠ 158) : ∃ w x y z : ℕ, P 879 w x y z :=
  absurd he (by decide)
private theorem exists_880 (he : Even 880) (h16 : ¬ (16 ∣ 880)) (hne : 880 ≠ 158) : ∃ w x y z : ℕ, P 880 w x y z :=
  absurd (by decide) h16
private theorem exists_881 (he : Even 881) (h16 : ¬ (16 ∣ 881)) (hne : 881 ≠ 158) : ∃ w x y z : ℕ, P 881 w x y z :=
  absurd he (by decide)
private theorem exists_882 (he : Even 882) (h16 : ¬ (16 ∣ 882)) (hne : 882 ≠ 158) : ∃ w x y z : ℕ, P 882 w x y z :=
  ⟨28, 7, 0, 0, by unfold P; norm_num⟩
private theorem exists_883 (he : Even 883) (h16 : ¬ (16 ∣ 883)) (hne : 883 ≠ 158) : ∃ w x y z : ℕ, P 883 w x y z :=
  absurd he (by decide)
private theorem exists_884 (he : Even 884) (h16 : ¬ (16 ∣ 884)) (hne : 884 ≠ 158) : ∃ w x y z : ℕ, P 884 w x y z :=
  ⟨9, 20, 1, 0, by unfold P; norm_num⟩
private theorem exists_885 (he : Even 885) (h16 : ¬ (16 ∣ 885)) (hne : 885 ≠ 158) : ∃ w x y z : ℕ, P 885 w x y z :=
  absurd he (by decide)
private theorem exists_886 (he : Even 886) (h16 : ¬ (16 ∣ 886)) (hne : 886 ≠ 158) : ∃ w x y z : ℕ, P 886 w x y z :=
  ⟨2, 21, 0, 0, by unfold P; norm_num⟩
private theorem exists_887 (he : Even 887) (h16 : ¬ (16 ∣ 887)) (hne : 887 ≠ 158) : ∃ w x y z : ℕ, P 887 w x y z :=
  absurd he (by decide)
private theorem exists_888 (he : Even 888) (h16 : ¬ (16 ∣ 888)) (hne : 888 ≠ 158) : ∃ w x y z : ℕ, P 888 w x y z :=
  ⟨9, 20, 1, 1, by unfold P; norm_num⟩
private theorem exists_889 (he : Even 889) (h16 : ¬ (16 ∣ 889)) (hne : 889 ≠ 158) : ∃ w x y z : ℕ, P 889 w x y z :=
  absurd he (by decide)
private theorem exists_890 (he : Even 890) (h16 : ¬ (16 ∣ 890)) (hne : 890 ≠ 158) : ∃ w x y z : ℕ, P 890 w x y z :=
  ⟨2, 21, 0, 1, by unfold P; norm_num⟩
private theorem exists_891 (he : Even 891) (h16 : ¬ (16 ∣ 891)) (hne : 891 ≠ 158) : ∃ w x y z : ℕ, P 891 w x y z :=
  absurd he (by decide)
private theorem exists_892 (he : Even 892) (h16 : ¬ (16 ∣ 892)) (hne : 892 ≠ 158) : ∃ w x y z : ℕ, P 892 w x y z :=
  ⟨14, 18, 2, 0, by unfold P; norm_num⟩
private theorem exists_893 (he : Even 893) (h16 : ¬ (16 ∣ 893)) (hne : 893 ≠ 158) : ∃ w x y z : ℕ, P 893 w x y z :=
  absurd he (by decide)
private theorem exists_894 (he : Even 894) (h16 : ¬ (16 ∣ 894)) (hne : 894 ≠ 158) : ∃ w x y z : ℕ, P 894 w x y z :=
  ⟨29, 5, 1, 0, by unfold P; norm_num⟩
private theorem exists_895 (he : Even 895) (h16 : ¬ (16 ∣ 895)) (hne : 895 ≠ 158) : ∃ w x y z : ℕ, P 895 w x y z :=
  absurd he (by decide)
private theorem exists_896 (he : Even 896) (h16 : ¬ (16 ∣ 896)) (hne : 896 ≠ 158) : ∃ w x y z : ℕ, P 896 w x y z :=
  absurd (by decide) h16
private theorem exists_897 (he : Even 897) (h16 : ¬ (16 ∣ 897)) (hne : 897 ≠ 158) : ∃ w x y z : ℕ, P 897 w x y z :=
  absurd he (by decide)
private theorem exists_898 (he : Even 898) (h16 : ¬ (16 ∣ 898)) (hne : 898 ≠ 158) : ∃ w x y z : ℕ, P 898 w x y z :=
  ⟨4, 21, 0, 0, by unfold P; norm_num⟩
private theorem exists_899 (he : Even 899) (h16 : ¬ (16 ∣ 899)) (hne : 899 ≠ 158) : ∃ w x y z : ℕ, P 899 w x y z :=
  absurd he (by decide)
private theorem exists_900 (he : Even 900) (h16 : ¬ (16 ∣ 900)) (hne : 900 ≠ 158) : ∃ w x y z : ℕ, P 900 w x y z :=
  ⟨30, 0, 0, 0, by unfold P; norm_num⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_751 h0 h1 h2
  · exact exists_752 h0 h1 h2
  · exact exists_753 h0 h1 h2
  · exact exists_754 h0 h1 h2
  · exact exists_755 h0 h1 h2
  · exact exists_756 h0 h1 h2
  · exact exists_757 h0 h1 h2
  · exact exists_758 h0 h1 h2
  · exact exists_759 h0 h1 h2
  · exact exists_760 h0 h1 h2
  · exact exists_761 h0 h1 h2
  · exact exists_762 h0 h1 h2
  · exact exists_763 h0 h1 h2
  · exact exists_764 h0 h1 h2
  · exact exists_765 h0 h1 h2
  · exact exists_766 h0 h1 h2
  · exact exists_767 h0 h1 h2
  · exact exists_768 h0 h1 h2
  · exact exists_769 h0 h1 h2
  · exact exists_770 h0 h1 h2
  · exact exists_771 h0 h1 h2
  · exact exists_772 h0 h1 h2
  · exact exists_773 h0 h1 h2
  · exact exists_774 h0 h1 h2
  · exact exists_775 h0 h1 h2
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_776 h0 h1 h2
  · exact exists_777 h0 h1 h2
  · exact exists_778 h0 h1 h2
  · exact exists_779 h0 h1 h2
  · exact exists_780 h0 h1 h2
  · exact exists_781 h0 h1 h2
  · exact exists_782 h0 h1 h2
  · exact exists_783 h0 h1 h2
  · exact exists_784 h0 h1 h2
  · exact exists_785 h0 h1 h2
  · exact exists_786 h0 h1 h2
  · exact exists_787 h0 h1 h2
  · exact exists_788 h0 h1 h2
  · exact exists_789 h0 h1 h2
  · exact exists_790 h0 h1 h2
  · exact exists_791 h0 h1 h2
  · exact exists_792 h0 h1 h2
  · exact exists_793 h0 h1 h2
  · exact exists_794 h0 h1 h2
  · exact exists_795 h0 h1 h2
  · exact exists_796 h0 h1 h2
  · exact exists_797 h0 h1 h2
  · exact exists_798 h0 h1 h2
  · exact exists_799 h0 h1 h2
  · exact exists_800 h0 h1 h2
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_801 h0 h1 h2
  · exact exists_802 h0 h1 h2
  · exact exists_803 h0 h1 h2
  · exact exists_804 h0 h1 h2
  · exact exists_805 h0 h1 h2
  · exact exists_806 h0 h1 h2
  · exact exists_807 h0 h1 h2
  · exact exists_808 h0 h1 h2
  · exact exists_809 h0 h1 h2
  · exact exists_810 h0 h1 h2
  · exact exists_811 h0 h1 h2
  · exact exists_812 h0 h1 h2
  · exact exists_813 h0 h1 h2
  · exact exists_814 h0 h1 h2
  · exact exists_815 h0 h1 h2
  · exact exists_816 h0 h1 h2
  · exact exists_817 h0 h1 h2
  · exact exists_818 h0 h1 h2
  · exact exists_819 h0 h1 h2
  · exact exists_820 h0 h1 h2
  · exact exists_821 h0 h1 h2
  · exact exists_822 h0 h1 h2
  · exact exists_823 h0 h1 h2
  · exact exists_824 h0 h1 h2
  · exact exists_825 h0 h1 h2
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_826 h0 h1 h2
  · exact exists_827 h0 h1 h2
  · exact exists_828 h0 h1 h2
  · exact exists_829 h0 h1 h2
  · exact exists_830 h0 h1 h2
  · exact exists_831 h0 h1 h2
  · exact exists_832 h0 h1 h2
  · exact exists_833 h0 h1 h2
  · exact exists_834 h0 h1 h2
  · exact exists_835 h0 h1 h2
  · exact exists_836 h0 h1 h2
  · exact exists_837 h0 h1 h2
  · exact exists_838 h0 h1 h2
  · exact exists_839 h0 h1 h2
  · exact exists_840 h0 h1 h2
  · exact exists_841 h0 h1 h2
  · exact exists_842 h0 h1 h2
  · exact exists_843 h0 h1 h2
  · exact exists_844 h0 h1 h2
  · exact exists_845 h0 h1 h2
  · exact exists_846 h0 h1 h2
  · exact exists_847 h0 h1 h2
  · exact exists_848 h0 h1 h2
  · exact exists_849 h0 h1 h2
  · exact exists_850 h0 h1 h2
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_851 h0 h1 h2
  · exact exists_852 h0 h1 h2
  · exact exists_853 h0 h1 h2
  · exact exists_854 h0 h1 h2
  · exact exists_855 h0 h1 h2
  · exact exists_856 h0 h1 h2
  · exact exists_857 h0 h1 h2
  · exact exists_858 h0 h1 h2
  · exact exists_859 h0 h1 h2
  · exact exists_860 h0 h1 h2
  · exact exists_861 h0 h1 h2
  · exact exists_862 h0 h1 h2
  · exact exists_863 h0 h1 h2
  · exact exists_864 h0 h1 h2
  · exact exists_865 h0 h1 h2
  · exact exists_866 h0 h1 h2
  · exact exists_867 h0 h1 h2
  · exact exists_868 h0 h1 h2
  · exact exists_869 h0 h1 h2
  · exact exists_870 h0 h1 h2
  · exact exists_871 h0 h1 h2
  · exact exists_872 h0 h1 h2
  · exact exists_873 h0 h1 h2
  · exact exists_874 h0 h1 h2
  · exact exists_875 h0 h1 h2
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_876 h0 h1 h2
  · exact exists_877 h0 h1 h2
  · exact exists_878 h0 h1 h2
  · exact exists_879 h0 h1 h2
  · exact exists_880 h0 h1 h2
  · exact exists_881 h0 h1 h2
  · exact exists_882 h0 h1 h2
  · exact exists_883 h0 h1 h2
  · exact exists_884 h0 h1 h2
  · exact exists_885 h0 h1 h2
  · exact exists_886 h0 h1 h2
  · exact exists_887 h0 h1 h2
  · exact exists_888 h0 h1 h2
  · exact exists_889 h0 h1 h2
  · exact exists_890 h0 h1 h2
  · exact exists_891 h0 h1 h2
  · exact exists_892 h0 h1 h2
  · exact exists_893 h0 h1 h2
  · exact exists_894 h0 h1 h2
  · exact exists_895 h0 h1 h2
  · exact exists_896 h0 h1 h2
  · exact exists_897 h0 h1 h2
  · exact exists_898 h0 h1 h2
  · exact exists_899 h0 h1 h2
  · exact exists_900 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0 h1 h2
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0 h1 h2
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0 h1 h2
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0 h1 h2
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0 h1 h2
  exact block_876_900 n h876 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop := ∀ n : ℕ, 900 < n → Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
