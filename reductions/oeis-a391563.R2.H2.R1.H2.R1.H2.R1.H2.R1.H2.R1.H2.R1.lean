import OMAReductions.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 920 (cases in [771, 920]). -/

namespace OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_771 (hc1 : Odd 771) (hc2 : ¬ (771 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 771 :=
  by exact absurd (by norm_num) hc2
private theorem exists_772 (hc1 : Odd 772) (hc2 : ¬ (772 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 772 :=
  by exact absurd hc1 (by decide)
private theorem exists_773 (hc1 : Odd 773) (hc2 : ¬ (773 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 773 :=
  by exact ⟨739, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_774 (hc1 : Odd 774) (hc2 : ¬ (774 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 774 :=
  by exact absurd hc1 (by decide)
private theorem exists_775 (hc1 : Odd 775) (hc2 : ¬ (775 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 775 :=
  by exact absurd (by norm_num) hc2
private theorem exists_776 (hc1 : Odd 776) (hc2 : ¬ (776 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 776 :=
  by exact absurd hc1 (by decide)
private theorem exists_777 (hc1 : Odd 777) (hc2 : ¬ (777 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 777 :=
  by exact ⟨743, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_778 (hc1 : Odd 778) (hc2 : ¬ (778 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 778 :=
  by exact absurd hc1 (by decide)
private theorem exists_779 (hc1 : Odd 779) (hc2 : ¬ (779 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 779 :=
  by exact ⟨457, 223, by norm_num, by norm_num, by decide⟩
private theorem exists_780 (hc1 : Odd 780) (hc2 : ¬ (780 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 780 :=
  by exact absurd hc1 (by decide)
private theorem exists_781 (hc1 : Odd 781) (hc2 : ¬ (781 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 781 :=
  by exact ⟨743, 83, by norm_num, by norm_num, by decide⟩
private theorem exists_782 (hc1 : Odd 782) (hc2 : ¬ (782 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 782 :=
  by exact absurd hc1 (by decide)
private theorem exists_783 (hc1 : Odd 783) (hc2 : ¬ (783 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 783 :=
  by exact ⟨751, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_784 (hc1 : Odd 784) (hc2 : ¬ (784 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 784 :=
  by exact absurd hc1 (by decide)
private theorem exists_785 (hc1 : Odd 785) (hc2 : ¬ (785 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 785 :=
  by exact ⟨751, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_786 (hc1 : Odd 786) (hc2 : ¬ (786 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 786 :=
  by exact absurd hc1 (by decide)
private theorem exists_787 (hc1 : Odd 787) (hc2 : ¬ (787 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 787 :=
  by exact ⟨773, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_788 (hc1 : Odd 788) (hc2 : ¬ (788 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 788 :=
  by exact absurd hc1 (by decide)
private theorem exists_789 (hc1 : Odd 789) (hc2 : ¬ (789 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 789 :=
  by exact absurd (by norm_num) hc2
private theorem exists_790 (hc1 : Odd 790) (hc2 : ¬ (790 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 790 :=
  by exact absurd hc1 (by decide)
private theorem exists_791 (hc1 : Odd 791) (hc2 : ¬ (791 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 791 :=
  by exact ⟨757, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_792 (hc1 : Odd 792) (hc2 : ¬ (792 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 792 :=
  by exact absurd hc1 (by decide)
private theorem exists_793 (hc1 : Odd 793) (hc2 : ¬ (793 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 793 :=
  by exact ⟨761, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_794 (hc1 : Odd 794) (hc2 : ¬ (794 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 794 :=
  by exact absurd hc1 (by decide)
private theorem exists_795 (hc1 : Odd 795) (hc2 : ¬ (795 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 795 :=
  by exact ⟨761, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_796 (hc1 : Odd 796) (hc2 : ¬ (796 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 796 :=
  by exact absurd hc1 (by decide)
private theorem exists_797 (hc1 : Odd 797) (hc2 : ¬ (797 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 797 :=
  by exact ⟨673, 421, by norm_num, by norm_num, by decide⟩
private theorem exists_798 (hc1 : Odd 798) (hc2 : ¬ (798 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 798 :=
  by exact absurd hc1 (by decide)
private theorem exists_799 (hc1 : Odd 799) (hc2 : ¬ (799 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 799 :=
  by exact absurd (by norm_num) hc2
private theorem exists_800 (hc1 : Odd 800) (hc2 : ¬ (800 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 800 :=
  by exact absurd hc1 (by decide)
private theorem exists_801 (hc1 : Odd 801) (hc2 : ¬ (801 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 801 :=
  by exact ⟨769, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_802 (hc1 : Odd 802) (hc2 : ¬ (802 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 802 :=
  by exact absurd hc1 (by decide)
private theorem exists_803 (hc1 : Odd 803) (hc2 : ¬ (803 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 803 :=
  by exact ⟨769, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_804 (hc1 : Odd 804) (hc2 : ¬ (804 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 804 :=
  by exact absurd hc1 (by decide)
private theorem exists_805 (hc1 : Odd 805) (hc2 : ¬ (805 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 805 :=
  by exact ⟨773, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_806 (hc1 : Odd 806) (hc2 : ¬ (806 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 806 :=
  by exact absurd hc1 (by decide)
private theorem exists_807 (hc1 : Odd 807) (hc2 : ¬ (807 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 807 :=
  by exact ⟨773, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_808 (hc1 : Odd 808) (hc2 : ¬ (808 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 808 :=
  by exact absurd hc1 (by decide)
private theorem exists_809 (hc1 : Odd 809) (hc2 : ¬ (809 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 809 :=
  by exact ⟨733, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_810 (hc1 : Odd 810) (hc2 : ¬ (810 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 810 :=
  by exact absurd hc1 (by decide)
private theorem exists_811 (hc1 : Odd 811) (hc2 : ¬ (811 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 811 :=
  by exact absurd (by norm_num) hc2
private theorem exists_812 (hc1 : Odd 812) (hc2 : ¬ (812 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 812 :=
  by exact absurd hc1 (by decide)
private theorem exists_813 (hc1 : Odd 813) (hc2 : ¬ (813 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 813 :=
  by exact absurd (by norm_num) hc2
private theorem exists_814 (hc1 : Odd 814) (hc2 : ¬ (814 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 814 :=
  by exact absurd hc1 (by decide)
private theorem exists_815 (hc1 : Odd 815) (hc2 : ¬ (815 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 815 :=
  by exact ⟨739, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_816 (hc1 : Odd 816) (hc2 : ¬ (816 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 816 :=
  by exact absurd hc1 (by decide)
private theorem exists_817 (hc1 : Odd 817) (hc2 : ¬ (817 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 817 :=
  by exact ⟨743, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_818 (hc1 : Odd 818) (hc2 : ¬ (818 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 818 :=
  by exact absurd hc1 (by decide)
private theorem exists_819 (hc1 : Odd 819) (hc2 : ¬ (819 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 819 :=
  by exact ⟨787, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_820 (hc1 : Odd 820) (hc2 : ¬ (820 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 820 :=
  by exact absurd hc1 (by decide)
private theorem exists_821 (hc1 : Odd 821) (hc2 : ¬ (821 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 821 :=
  by exact ⟨787, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_822 (hc1 : Odd 822) (hc2 : ¬ (822 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 822 :=
  by exact absurd hc1 (by decide)
private theorem exists_823 (hc1 : Odd 823) (hc2 : ¬ (823 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 823 :=
  by exact absurd (by norm_num) hc2
private theorem exists_824 (hc1 : Odd 824) (hc2 : ¬ (824 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 824 :=
  by exact absurd hc1 (by decide)
private theorem exists_825 (hc1 : Odd 825) (hc2 : ¬ (825 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 825 :=
  by exact absurd (by norm_num) hc2
private theorem exists_826 (hc1 : Odd 826) (hc2 : ¬ (826 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 826 :=
  by exact absurd hc1 (by decide)
private theorem exists_827 (hc1 : Odd 827) (hc2 : ¬ (827 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 827 :=
  by exact ⟨811, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_828 (hc1 : Odd 828) (hc2 : ¬ (828 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 828 :=
  by exact absurd hc1 (by decide)
private theorem exists_829 (hc1 : Odd 829) (hc2 : ¬ (829 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 829 :=
  by exact absurd (by norm_num) hc2
private theorem exists_830 (hc1 : Odd 830) (hc2 : ¬ (830 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 830 :=
  by exact absurd hc1 (by decide)
private theorem exists_831 (hc1 : Odd 831) (hc2 : ¬ (831 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 831 :=
  by exact absurd (by norm_num) hc2
private theorem exists_832 (hc1 : Odd 832) (hc2 : ¬ (832 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 832 :=
  by exact absurd hc1 (by decide)
private theorem exists_833 (hc1 : Odd 833) (hc2 : ¬ (833 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 833 :=
  by exact ⟨757, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_834 (hc1 : Odd 834) (hc2 : ¬ (834 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 834 :=
  by exact absurd hc1 (by decide)
private theorem exists_835 (hc1 : Odd 835) (hc2 : ¬ (835 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 835 :=
  by exact ⟨743, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_836 (hc1 : Odd 836) (hc2 : ¬ (836 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 836 :=
  by exact absurd hc1 (by decide)
private theorem exists_837 (hc1 : Odd 837) (hc2 : ¬ (837 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 837 :=
  by exact ⟨823, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_838 (hc1 : Odd 838) (hc2 : ¬ (838 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 838 :=
  by exact absurd hc1 (by decide)
private theorem exists_839 (hc1 : Odd 839) (hc2 : ¬ (839 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 839 :=
  by exact ⟨823, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_840 (hc1 : Odd 840) (hc2 : ¬ (840 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 840 :=
  by exact absurd hc1 (by decide)
private theorem exists_841 (hc1 : Odd 841) (hc2 : ¬ (841 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 841 :=
  by exact absurd (by norm_num) hc2
private theorem exists_842 (hc1 : Odd 842) (hc2 : ¬ (842 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 842 :=
  by exact absurd hc1 (by decide)
private theorem exists_843 (hc1 : Odd 843) (hc2 : ¬ (843 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 843 :=
  by exact ⟨811, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_844 (hc1 : Odd 844) (hc2 : ¬ (844 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 844 :=
  by exact absurd hc1 (by decide)
private theorem exists_845 (hc1 : Odd 845) (hc2 : ¬ (845 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 845 :=
  by exact ⟨811, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_846 (hc1 : Odd 846) (hc2 : ¬ (846 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 846 :=
  by exact absurd hc1 (by decide)
private theorem exists_847 (hc1 : Odd 847) (hc2 : ¬ (847 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 847 :=
  by exact ⟨773, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_848 (hc1 : Odd 848) (hc2 : ¬ (848 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 848 :=
  by exact absurd hc1 (by decide)
private theorem exists_849 (hc1 : Odd 849) (hc2 : ¬ (849 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 849 :=
  by exact ⟨757, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_850 (hc1 : Odd 850) (hc2 : ¬ (850 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 850 :=
  by exact absurd hc1 (by decide)
private theorem exists_851 (hc1 : Odd 851) (hc2 : ¬ (851 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 851 :=
  by exact ⟨739, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_852 (hc1 : Odd 852) (hc2 : ¬ (852 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 852 :=
  by exact absurd hc1 (by decide)
private theorem exists_853 (hc1 : Odd 853) (hc2 : ¬ (853 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 853 :=
  by exact ⟨821, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_854 (hc1 : Odd 854) (hc2 : ¬ (854 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 854 :=
  by exact absurd hc1 (by decide)
private theorem exists_855 (hc1 : Odd 855) (hc2 : ¬ (855 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 855 :=
  by exact absurd (by norm_num) hc2
private theorem exists_856 (hc1 : Odd 856) (hc2 : ¬ (856 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 856 :=
  by exact absurd hc1 (by decide)
private theorem exists_857 (hc1 : Odd 857) (hc2 : ¬ (857 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 857 :=
  by exact ⟨823, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_858 (hc1 : Odd 858) (hc2 : ¬ (858 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 858 :=
  by exact absurd hc1 (by decide)
private theorem exists_859 (hc1 : Odd 859) (hc2 : ¬ (859 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 859 :=
  by exact absurd (by norm_num) hc2
private theorem exists_860 (hc1 : Odd 860) (hc2 : ¬ (860 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 860 :=
  by exact absurd hc1 (by decide)
private theorem exists_861 (hc1 : Odd 861) (hc2 : ¬ (861 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 861 :=
  by exact absurd (by norm_num) hc2
private theorem exists_862 (hc1 : Odd 862) (hc2 : ¬ (862 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 862 :=
  by exact absurd hc1 (by decide)
private theorem exists_863 (hc1 : Odd 863) (hc2 : ¬ (863 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 863 :=
  by exact ⟨829, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_864 (hc1 : Odd 864) (hc2 : ¬ (864 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 864 :=
  by exact absurd hc1 (by decide)
private theorem exists_865 (hc1 : Odd 865) (hc2 : ¬ (865 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 865 :=
  by exact absurd (by norm_num) hc2
private theorem exists_866 (hc1 : Odd 866) (hc2 : ¬ (866 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 866 :=
  by exact absurd hc1 (by decide)
private theorem exists_867 (hc1 : Odd 867) (hc2 : ¬ (867 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 867 :=
  by exact ⟨853, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_868 (hc1 : Odd 868) (hc2 : ¬ (868 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 868 :=
  by exact absurd hc1 (by decide)
private theorem exists_869 (hc1 : Odd 869) (hc2 : ¬ (869 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 869 :=
  by exact ⟨853, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_870 (hc1 : Odd 870) (hc2 : ¬ (870 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 870 :=
  by exact absurd hc1 (by decide)
private theorem exists_871 (hc1 : Odd 871) (hc2 : ¬ (871 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 871 :=
  by exact ⟨839, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_872 (hc1 : Odd 872) (hc2 : ¬ (872 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 872 :=
  by exact absurd hc1 (by decide)
private theorem exists_873 (hc1 : Odd 873) (hc2 : ¬ (873 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 873 :=
  by exact ⟨859, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_874 (hc1 : Odd 874) (hc2 : ¬ (874 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 874 :=
  by exact absurd hc1 (by decide)
private theorem exists_875 (hc1 : Odd 875) (hc2 : ¬ (875 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 875 :=
  by exact ⟨859, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_876 (hc1 : Odd 876) (hc2 : ¬ (876 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 876 :=
  by exact absurd hc1 (by decide)
private theorem exists_877 (hc1 : Odd 877) (hc2 : ¬ (877 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 877 :=
  by exact ⟨863, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_878 (hc1 : Odd 878) (hc2 : ¬ (878 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 878 :=
  by exact absurd hc1 (by decide)
private theorem exists_879 (hc1 : Odd 879) (hc2 : ¬ (879 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 879 :=
  by exact absurd (by norm_num) hc2
private theorem exists_880 (hc1 : Odd 880) (hc2 : ¬ (880 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 880 :=
  by exact absurd hc1 (by decide)
private theorem exists_881 (hc1 : Odd 881) (hc2 : ¬ (881 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 881 :=
  by exact ⟨769, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_882 (hc1 : Odd 882) (hc2 : ¬ (882 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 882 :=
  by exact absurd hc1 (by decide)
private theorem exists_883 (hc1 : Odd 883) (hc2 : ¬ (883 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 883 :=
  by exact absurd (by norm_num) hc2
private theorem exists_884 (hc1 : Odd 884) (hc2 : ¬ (884 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 884 :=
  by exact absurd hc1 (by decide)
private theorem exists_885 (hc1 : Odd 885) (hc2 : ¬ (885 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 885 :=
  by exact absurd (by norm_num) hc2
private theorem exists_886 (hc1 : Odd 886) (hc2 : ¬ (886 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 886 :=
  by exact absurd hc1 (by decide)
private theorem exists_887 (hc1 : Odd 887) (hc2 : ¬ (887 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 887 :=
  by exact ⟨853, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_888 (hc1 : Odd 888) (hc2 : ¬ (888 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 888 :=
  by exact absurd hc1 (by decide)
private theorem exists_889 (hc1 : Odd 889) (hc2 : ¬ (889 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 889 :=
  by exact absurd (by norm_num) hc2
private theorem exists_890 (hc1 : Odd 890) (hc2 : ¬ (890 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 890 :=
  by exact absurd hc1 (by decide)
private theorem exists_891 (hc1 : Odd 891) (hc2 : ¬ (891 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 891 :=
  by exact ⟨859, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_892 (hc1 : Odd 892) (hc2 : ¬ (892 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 892 :=
  by exact absurd hc1 (by decide)
private theorem exists_893 (hc1 : Odd 893) (hc2 : ¬ (893 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 893 :=
  by exact ⟨859, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_894 (hc1 : Odd 894) (hc2 : ¬ (894 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 894 :=
  by exact absurd hc1 (by decide)
private theorem exists_895 (hc1 : Odd 895) (hc2 : ¬ (895 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 895 :=
  by exact ⟨863, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_896 (hc1 : Odd 896) (hc2 : ¬ (896 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 896 :=
  by exact absurd hc1 (by decide)
private theorem exists_897 (hc1 : Odd 897) (hc2 : ¬ (897 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 897 :=
  by exact ⟨883, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_898 (hc1 : Odd 898) (hc2 : ¬ (898 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 898 :=
  by exact absurd hc1 (by decide)
private theorem exists_899 (hc1 : Odd 899) (hc2 : ¬ (899 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 899 :=
  by exact ⟨883, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_900 (hc1 : Odd 900) (hc2 : ¬ (900 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 900 :=
  by exact absurd hc1 (by decide)
private theorem exists_901 (hc1 : Odd 901) (hc2 : ¬ (901 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 901 :=
  by exact ⟨809, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_902 (hc1 : Odd 902) (hc2 : ¬ (902 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 902 :=
  by exact absurd hc1 (by decide)
private theorem exists_903 (hc1 : Odd 903) (hc2 : ¬ (903 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 903 :=
  by exact ⟨811, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_904 (hc1 : Odd 904) (hc2 : ¬ (904 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 904 :=
  by exact absurd hc1 (by decide)
private theorem exists_905 (hc1 : Odd 905) (hc2 : ¬ (905 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 905 :=
  by exact ⟨829, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_906 (hc1 : Odd 906) (hc2 : ¬ (906 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 906 :=
  by exact absurd hc1 (by decide)
private theorem exists_907 (hc1 : Odd 907) (hc2 : ¬ (907 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 907 :=
  by exact ⟨809, 89, by norm_num, by norm_num, by decide⟩
private theorem exists_908 (hc1 : Odd 908) (hc2 : ¬ (908 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 908 :=
  by exact absurd hc1 (by decide)
private theorem exists_909 (hc1 : Odd 909) (hc2 : ¬ (909 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 909 :=
  by exact absurd (by norm_num) hc2
private theorem exists_910 (hc1 : Odd 910) (hc2 : ¬ (910 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 910 :=
  by exact absurd hc1 (by decide)
private theorem exists_911 (hc1 : Odd 911) (hc2 : ¬ (911 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 911 :=
  by exact ⟨877, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_912 (hc1 : Odd 912) (hc2 : ¬ (912 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 912 :=
  by exact absurd hc1 (by decide)
private theorem exists_913 (hc1 : Odd 913) (hc2 : ¬ (913 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 913 :=
  by exact absurd (by norm_num) hc2
private theorem exists_914 (hc1 : Odd 914) (hc2 : ¬ (914 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 914 :=
  by exact absurd hc1 (by decide)
private theorem exists_915 (hc1 : Odd 915) (hc2 : ¬ (915 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 915 :=
  by exact ⟨883, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_916 (hc1 : Odd 916) (hc2 : ¬ (916 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 916 :=
  by exact absurd hc1 (by decide)
private theorem exists_917 (hc1 : Odd 917) (hc2 : ¬ (917 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 917 :=
  by exact ⟨883, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_918 (hc1 : Odd 918) (hc2 : ¬ (918 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 918 :=
  by exact absurd hc1 (by decide)
private theorem exists_919 (hc1 : Odd 919) (hc2 : ¬ (919 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 919 :=
  by exact ⟨887, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_920 (hc1 : Odd 920) (hc2 : ¬ (920 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 920 :=
  by exact absurd hc1 (by decide)

private theorem block_771_795 (n : ℕ) (hlo : 771 ≤ n) (hhi : n ≤ 795) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_796_820 (n : ℕ) (hlo : 796 ≤ n) (hhi : n ≤ 820) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_796 h0 h1
  · exact exists_797 h0 h1
  · exact exists_798 h0 h1
  · exact exists_799 h0 h1
  · exact exists_800 h0 h1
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
private theorem block_821_845 (n : ℕ) (hlo : 821 ≤ n) (hhi : n ≤ 845) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_821 h0 h1
  · exact exists_822 h0 h1
  · exact exists_823 h0 h1
  · exact exists_824 h0 h1
  · exact exists_825 h0 h1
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
private theorem block_846_870 (n : ℕ) (hlo : 846 ≤ n) (hhi : n ≤ 870) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_846 h0 h1
  · exact exists_847 h0 h1
  · exact exists_848 h0 h1
  · exact exists_849 h0 h1
  · exact exists_850 h0 h1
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
private theorem block_871_895 (n : ℕ) (hlo : 871 ≤ n) (hhi : n ≤ 895) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_871 h0 h1
  · exact exists_872 h0 h1
  · exact exists_873 h0 h1
  · exact exists_874 h0 h1
  · exact exists_875 h0 h1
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
private theorem block_896_920 (n : ℕ) (hlo : 896 ≤ n) (hhi : n ≤ 920) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_896 h0 h1
  · exact exists_897 h0 h1
  · exact exists_898 h0 h1
  · exact exists_899 h0 h1
  · exact exists_900 h0 h1
  · exact exists_901 h0 h1
  · exact exists_902 h0 h1
  · exact exists_903 h0 h1
  · exact exists_904 h0 h1
  · exact exists_905 h0 h1
  · exact exists_906 h0 h1
  · exact exists_907 h0 h1
  · exact exists_908 h0 h1
  · exact exists_909 h0 h1
  · exact exists_910 h0 h1
  · exact exists_911 h0 h1
  · exact exists_912 h0 h1
  · exact exists_913 h0 h1
  · exact exists_914 h0 h1
  · exact exists_915 h0 h1
  · exact exists_916 h0 h1
  · exact exists_917 h0 h1
  · exact exists_918 h0 h1
  · exact exists_919 h0 h1
  · exact exists_920 h0 h1

private theorem of_range (n : ℕ) (hlo : 771 ≤ n) (hN : n ≤ 920) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 796 with h796 | h796
  · exact block_771_795 n hlo (Nat.lt_succ_iff.mp h796) h0 h1
  rcases Nat.lt_or_ge n 821 with h821 | h821
  · exact block_796_820 n h796 (Nat.lt_succ_iff.mp h821) h0 h1
  rcases Nat.lt_or_ge n 846 with h846 | h846
  · exact block_821_845 n h821 (Nat.lt_succ_iff.mp h846) h0 h1
  rcases Nat.lt_or_ge n 871 with h871 | h871
  · exact block_846_870 n h846 (Nat.lt_succ_iff.mp h871) h0 h1
  rcases Nat.lt_or_ge n 896 with h896 | h896
  · exact block_871_895 n h871 (Nat.lt_succ_iff.mp h896) h0 h1
  exact block_896_920 n h896 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 770 < n → n ≤ 920 → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 920 < n → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 771 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 920
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
