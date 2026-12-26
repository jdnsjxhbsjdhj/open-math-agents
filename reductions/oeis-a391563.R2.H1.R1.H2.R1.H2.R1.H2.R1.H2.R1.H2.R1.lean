import OMAReductions.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 920 (cases in [771, 920]). -/

namespace OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_771 (hc1 : Even 771) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 771 :=
  by exact absurd hc1 (by decide)
private theorem exists_772 (hc1 : Even 772) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 772 :=
  by exact ⟨769, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_773 (hc1 : Even 773) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 773 :=
  by exact absurd hc1 (by decide)
private theorem exists_774 (hc1 : Even 774) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 774 :=
  by exact ⟨769, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_775 (hc1 : Even 775) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 775 :=
  by exact absurd hc1 (by decide)
private theorem exists_776 (hc1 : Even 776) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 776 :=
  by exact ⟨773, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_777 (hc1 : Even 777) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 777 :=
  by exact absurd hc1 (by decide)
private theorem exists_778 (hc1 : Even 778) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 778 :=
  by exact ⟨773, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_779 (hc1 : Even 779) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 779 :=
  by exact absurd hc1 (by decide)
private theorem exists_780 (hc1 : Even 780) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 780 :=
  by exact ⟨773, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_781 (hc1 : Even 781) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 781 :=
  by exact absurd hc1 (by decide)
private theorem exists_782 (hc1 : Even 782) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 782 :=
  by exact ⟨751, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_783 (hc1 : Even 783) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 783 :=
  by exact absurd hc1 (by decide)
private theorem exists_784 (hc1 : Even 784) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 784 :=
  by exact ⟨773, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_785 (hc1 : Even 785) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 785 :=
  by exact absurd hc1 (by decide)
private theorem exists_786 (hc1 : Even 786) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 786 :=
  by exact ⟨773, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_787 (hc1 : Even 787) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 787 :=
  by exact absurd hc1 (by decide)
private theorem exists_788 (hc1 : Even 788) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 788 :=
  by exact ⟨757, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_789 (hc1 : Even 789) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 789 :=
  by exact absurd hc1 (by decide)
private theorem exists_790 (hc1 : Even 790) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 790 :=
  by exact ⟨787, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_791 (hc1 : Even 791) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 791 :=
  by exact absurd hc1 (by decide)
private theorem exists_792 (hc1 : Even 792) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 792 :=
  by exact ⟨787, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_793 (hc1 : Even 793) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 793 :=
  by exact absurd hc1 (by decide)
private theorem exists_794 (hc1 : Even 794) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 794 :=
  by exact ⟨787, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_795 (hc1 : Even 795) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 795 :=
  by exact absurd hc1 (by decide)
private theorem exists_796 (hc1 : Even 796) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 796 :=
  by exact ⟨761, 53, by norm_num, by norm_num, by decide⟩
private theorem exists_797 (hc1 : Even 797) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 797 :=
  by exact absurd hc1 (by decide)
private theorem exists_798 (hc1 : Even 798) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 798 :=
  by exact ⟨787, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_799 (hc1 : Even 799) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 799 :=
  by exact absurd hc1 (by decide)
private theorem exists_800 (hc1 : Even 800) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 800 :=
  by exact ⟨797, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_801 (hc1 : Even 801) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 801 :=
  by exact absurd hc1 (by decide)
private theorem exists_802 (hc1 : Even 802) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 802 :=
  by exact ⟨797, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_803 (hc1 : Even 803) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 803 :=
  by exact absurd hc1 (by decide)
private theorem exists_804 (hc1 : Even 804) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 804 :=
  by exact ⟨797, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_805 (hc1 : Even 805) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 805 :=
  by exact absurd hc1 (by decide)
private theorem exists_806 (hc1 : Even 806) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 806 :=
  by exact ⟨733, 37, by norm_num, by norm_num, by decide⟩
private theorem exists_807 (hc1 : Even 807) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 807 :=
  by exact absurd hc1 (by decide)
private theorem exists_808 (hc1 : Even 808) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 808 :=
  by exact ⟨797, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_809 (hc1 : Even 809) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 809 :=
  by exact absurd hc1 (by decide)
private theorem exists_810 (hc1 : Even 810) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 810 :=
  by exact ⟨739, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_811 (hc1 : Even 811) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 811 :=
  by exact absurd hc1 (by decide)
private theorem exists_812 (hc1 : Even 812) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 812 :=
  by exact ⟨809, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_813 (hc1 : Even 813) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 813 :=
  by exact absurd hc1 (by decide)
private theorem exists_814 (hc1 : Even 814) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 814 :=
  by exact ⟨811, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_815 (hc1 : Even 815) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 815 :=
  by exact absurd hc1 (by decide)
private theorem exists_816 (hc1 : Even 816) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 816 :=
  by exact ⟨811, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_817 (hc1 : Even 817) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 817 :=
  by exact absurd hc1 (by decide)
private theorem exists_818 (hc1 : Even 818) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 818 :=
  by exact ⟨811, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_819 (hc1 : Even 819) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 819 :=
  by exact absurd hc1 (by decide)
private theorem exists_820 (hc1 : Even 820) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 820 :=
  by exact ⟨809, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_821 (hc1 : Even 821) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 821 :=
  by exact absurd hc1 (by decide)
private theorem exists_822 (hc1 : Even 822) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 822 :=
  by exact ⟨811, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_823 (hc1 : Even 823) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 823 :=
  by exact absurd hc1 (by decide)
private theorem exists_824 (hc1 : Even 824) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 824 :=
  by exact ⟨821, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_825 (hc1 : Even 825) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 825 :=
  by exact absurd hc1 (by decide)
private theorem exists_826 (hc1 : Even 826) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 826 :=
  by exact ⟨823, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_827 (hc1 : Even 827) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 827 :=
  by exact absurd hc1 (by decide)
private theorem exists_828 (hc1 : Even 828) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 828 :=
  by exact ⟨823, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_829 (hc1 : Even 829) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 829 :=
  by exact absurd hc1 (by decide)
private theorem exists_830 (hc1 : Even 830) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 830 :=
  by exact ⟨827, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_831 (hc1 : Even 831) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 831 :=
  by exact absurd hc1 (by decide)
private theorem exists_832 (hc1 : Even 832) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 832 :=
  by exact ⟨829, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_833 (hc1 : Even 833) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 833 :=
  by exact absurd hc1 (by decide)
private theorem exists_834 (hc1 : Even 834) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 834 :=
  by exact ⟨829, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_835 (hc1 : Even 835) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 835 :=
  by exact absurd hc1 (by decide)
private theorem exists_836 (hc1 : Even 836) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 836 :=
  by exact ⟨829, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_837 (hc1 : Even 837) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 837 :=
  by exact absurd hc1 (by decide)
private theorem exists_838 (hc1 : Even 838) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 838 :=
  by exact ⟨827, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_839 (hc1 : Even 839) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 839 :=
  by exact absurd hc1 (by decide)
private theorem exists_840 (hc1 : Even 840) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 840 :=
  by exact ⟨829, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_841 (hc1 : Even 841) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 841 :=
  by exact absurd hc1 (by decide)
private theorem exists_842 (hc1 : Even 842) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 842 :=
  by exact ⟨839, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_843 (hc1 : Even 843) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 843 :=
  by exact absurd hc1 (by decide)
private theorem exists_844 (hc1 : Even 844) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 844 :=
  by exact ⟨839, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_845 (hc1 : Even 845) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 845 :=
  by exact absurd hc1 (by decide)
private theorem exists_846 (hc1 : Even 846) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 846 :=
  by exact ⟨839, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_847 (hc1 : Even 847) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 847 :=
  by exact absurd hc1 (by decide)
private theorem exists_848 (hc1 : Even 848) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 848 :=
  by exact ⟨757, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_849 (hc1 : Even 849) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 849 :=
  by exact absurd hc1 (by decide)
private theorem exists_850 (hc1 : Even 850) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 850 :=
  by exact ⟨839, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_851 (hc1 : Even 851) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 851 :=
  by exact absurd hc1 (by decide)
private theorem exists_852 (hc1 : Even 852) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 852 :=
  by exact ⟨821, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_853 (hc1 : Even 853) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 853 :=
  by exact absurd hc1 (by decide)
private theorem exists_854 (hc1 : Even 854) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 854 :=
  by exact ⟨823, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_855 (hc1 : Even 855) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 855 :=
  by exact absurd hc1 (by decide)
private theorem exists_856 (hc1 : Even 856) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 856 :=
  by exact ⟨853, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_857 (hc1 : Even 857) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 857 :=
  by exact absurd hc1 (by decide)
private theorem exists_858 (hc1 : Even 858) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 858 :=
  by exact ⟨853, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_859 (hc1 : Even 859) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 859 :=
  by exact absurd hc1 (by decide)
private theorem exists_860 (hc1 : Even 860) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 860 :=
  by exact ⟨857, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_861 (hc1 : Even 861) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 861 :=
  by exact absurd hc1 (by decide)
private theorem exists_862 (hc1 : Even 862) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 862 :=
  by exact ⟨859, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_863 (hc1 : Even 863) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 863 :=
  by exact absurd hc1 (by decide)
private theorem exists_864 (hc1 : Even 864) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 864 :=
  by exact ⟨859, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_865 (hc1 : Even 865) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 865 :=
  by exact absurd hc1 (by decide)
private theorem exists_866 (hc1 : Even 866) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 866 :=
  by exact ⟨863, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_867 (hc1 : Even 867) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 867 :=
  by exact absurd hc1 (by decide)
private theorem exists_868 (hc1 : Even 868) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 868 :=
  by exact ⟨863, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_869 (hc1 : Even 869) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 869 :=
  by exact absurd hc1 (by decide)
private theorem exists_870 (hc1 : Even 870) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 870 :=
  by exact ⟨863, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_871 (hc1 : Even 871) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 871 :=
  by exact absurd hc1 (by decide)
private theorem exists_872 (hc1 : Even 872) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 872 :=
  by exact ⟨859, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_873 (hc1 : Even 873) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 873 :=
  by exact absurd hc1 (by decide)
private theorem exists_874 (hc1 : Even 874) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 874 :=
  by exact ⟨863, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_875 (hc1 : Even 875) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 875 :=
  by exact absurd hc1 (by decide)
private theorem exists_876 (hc1 : Even 876) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 876 :=
  by exact ⟨863, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_877 (hc1 : Even 877) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 877 :=
  by exact absurd hc1 (by decide)
private theorem exists_878 (hc1 : Even 878) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 878 :=
  by exact ⟨787, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_879 (hc1 : Even 879) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 879 :=
  by exact absurd hc1 (by decide)
private theorem exists_880 (hc1 : Even 880) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 880 :=
  by exact ⟨877, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_881 (hc1 : Even 881) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 881 :=
  by exact absurd hc1 (by decide)
private theorem exists_882 (hc1 : Even 882) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 882 :=
  by exact ⟨877, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_883 (hc1 : Even 883) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 883 :=
  by exact absurd hc1 (by decide)
private theorem exists_884 (hc1 : Even 884) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 884 :=
  by exact ⟨881, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_885 (hc1 : Even 885) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 885 :=
  by exact absurd hc1 (by decide)
private theorem exists_886 (hc1 : Even 886) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 886 :=
  by exact ⟨883, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_887 (hc1 : Even 887) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 887 :=
  by exact absurd hc1 (by decide)
private theorem exists_888 (hc1 : Even 888) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 888 :=
  by exact ⟨883, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_889 (hc1 : Even 889) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 889 :=
  by exact absurd hc1 (by decide)
private theorem exists_890 (hc1 : Even 890) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 890 :=
  by exact ⟨887, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_891 (hc1 : Even 891) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 891 :=
  by exact absurd hc1 (by decide)
private theorem exists_892 (hc1 : Even 892) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 892 :=
  by exact ⟨887, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_893 (hc1 : Even 893) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 893 :=
  by exact absurd hc1 (by decide)
private theorem exists_894 (hc1 : Even 894) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 894 :=
  by exact ⟨887, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_895 (hc1 : Even 895) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 895 :=
  by exact absurd hc1 (by decide)
private theorem exists_896 (hc1 : Even 896) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 896 :=
  by exact ⟨883, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_897 (hc1 : Even 897) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 897 :=
  by exact absurd hc1 (by decide)
private theorem exists_898 (hc1 : Even 898) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 898 :=
  by exact ⟨887, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_899 (hc1 : Even 899) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 899 :=
  by exact absurd hc1 (by decide)
private theorem exists_900 (hc1 : Even 900) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 900 :=
  by exact ⟨829, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_901 (hc1 : Even 901) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 901 :=
  by exact absurd hc1 (by decide)
private theorem exists_902 (hc1 : Even 902) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 902 :=
  by exact ⟨811, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_903 (hc1 : Even 903) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 903 :=
  by exact absurd hc1 (by decide)
private theorem exists_904 (hc1 : Even 904) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 904 :=
  by exact ⟨809, 59, by norm_num, by norm_num, by decide⟩
private theorem exists_905 (hc1 : Even 905) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 905 :=
  by exact absurd hc1 (by decide)
private theorem exists_906 (hc1 : Even 906) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 906 :=
  by exact ⟨811, 59, by norm_num, by norm_num, by decide⟩
private theorem exists_907 (hc1 : Even 907) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 907 :=
  by exact absurd hc1 (by decide)
private theorem exists_908 (hc1 : Even 908) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 908 :=
  by exact ⟨877, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_909 (hc1 : Even 909) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 909 :=
  by exact absurd hc1 (by decide)
private theorem exists_910 (hc1 : Even 910) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 910 :=
  by exact ⟨907, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_911 (hc1 : Even 911) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 911 :=
  by exact absurd hc1 (by decide)
private theorem exists_912 (hc1 : Even 912) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 912 :=
  by exact ⟨907, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_913 (hc1 : Even 913) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 913 :=
  by exact absurd hc1 (by decide)
private theorem exists_914 (hc1 : Even 914) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 914 :=
  by exact ⟨911, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_915 (hc1 : Even 915) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 915 :=
  by exact absurd hc1 (by decide)
private theorem exists_916 (hc1 : Even 916) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 916 :=
  by exact ⟨911, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_917 (hc1 : Even 917) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 917 :=
  by exact absurd hc1 (by decide)
private theorem exists_918 (hc1 : Even 918) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 918 :=
  by exact ⟨911, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_919 (hc1 : Even 919) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 919 :=
  by exact absurd hc1 (by decide)
private theorem exists_920 (hc1 : Even 920) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 920 :=
  by exact ⟨829, 19, by norm_num, by norm_num, by decide⟩

private theorem block_771_795 (n : ℕ) (hlo : 771 ≤ n) (hhi : n ≤ 795) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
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
private theorem block_796_820 (n : ℕ) (hlo : 796 ≤ n) (hhi : n ≤ 820) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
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
private theorem block_821_845 (n : ℕ) (hlo : 821 ≤ n) (hhi : n ≤ 845) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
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
private theorem block_846_870 (n : ℕ) (hlo : 846 ≤ n) (hhi : n ≤ 870) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0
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
private theorem block_871_895 (n : ℕ) (hlo : 871 ≤ n) (hhi : n ≤ 895) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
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
private theorem block_896_920 (n : ℕ) (hlo : 896 ≤ n) (hhi : n ≤ 920) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0

private theorem of_range (n : ℕ) (hlo : 771 ≤ n) (hN : n ≤ 920) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 796 with h796 | h796
  · exact block_771_795 n hlo (Nat.lt_succ_iff.mp h796) h0
  rcases Nat.lt_or_ge n 821 with h821 | h821
  · exact block_796_820 n h796 (Nat.lt_succ_iff.mp h821) h0
  rcases Nat.lt_or_ge n 846 with h846 | h846
  · exact block_821_845 n h821 (Nat.lt_succ_iff.mp h846) h0
  rcases Nat.lt_or_ge n 871 with h871 | h871
  · exact block_846_870 n h846 (Nat.lt_succ_iff.mp h871) h0
  rcases Nat.lt_or_ge n 896 with h896 | h896
  · exact block_871_895 n h871 (Nat.lt_succ_iff.mp h896) h0
  exact block_896_920 n h896 hN h0

def H1 : Prop := ∀ n : ℕ, 770 < n → n ≤ 920 → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 920 < n → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 771 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 920
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
