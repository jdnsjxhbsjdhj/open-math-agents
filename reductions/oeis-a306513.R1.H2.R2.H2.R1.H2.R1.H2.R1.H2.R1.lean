import OMAReductions.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H2.R1.H2.R1.H2.R1 at n = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_801 (he : Even 801) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 801 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 801 + 2 ∧ (p ≠ q ∨ (801 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_802 (he : Even 802) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 802 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 802 + 2 ∧ (p ≠ q ∨ (802 + 1).Prime)) :=
  Or.inl ⟨5, 1601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (he : Even 803) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 803 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 803 + 2 ∧ (p ≠ q ∨ (803 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_804 (he : Even 804) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 804 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 804 + 2 ∧ (p ≠ q ∨ (804 + 1).Prime)) :=
  Or.inl ⟨3, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (he : Even 805) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 805 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 805 + 2 ∧ (p ≠ q ∨ (805 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_806 (he : Even 806) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 806 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 806 + 2 ∧ (p ≠ q ∨ (806 + 1).Prime)) :=
  Or.inl ⟨5, 1609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (he : Even 807) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 807 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 807 + 2 ∧ (p ≠ q ∨ (807 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_808 (he : Even 808) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 808 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 808 + 2 ∧ (p ≠ q ∨ (808 + 1).Prime)) :=
  Or.inl ⟨5, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (he : Even 809) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 809 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 809 + 2 ∧ (p ≠ q ∨ (809 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_810 (he : Even 810) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 810 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 810 + 2 ∧ (p ≠ q ∨ (810 + 1).Prime)) :=
  Or.inl ⟨3, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (he : Even 811) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 811 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 811 + 2 ∧ (p ≠ q ∨ (811 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_812 (he : Even 812) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 812 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 812 + 2 ∧ (p ≠ q ∨ (812 + 1).Prime)) :=
  Or.inl ⟨5, 1621, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (he : Even 813) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 813 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 813 + 2 ∧ (p ≠ q ∨ (813 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_814 (he : Even 814) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 814 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 814 + 2 ∧ (p ≠ q ∨ (814 + 1).Prime)) :=
  Or.inl ⟨3, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (he : Even 815) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 815 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 815 + 2 ∧ (p ≠ q ∨ (815 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_816 (he : Even 816) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 816 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 816 + 2 ∧ (p ≠ q ∨ (816 + 1).Prime)) :=
  Or.inl ⟨7, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (he : Even 817) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 817 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 817 + 2 ∧ (p ≠ q ∨ (817 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_818 (he : Even 818) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 818 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 818 + 2 ∧ (p ≠ q ∨ (818 + 1).Prime)) :=
  Or.inl ⟨11, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (he : Even 819) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 819 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 819 + 2 ∧ (p ≠ q ∨ (819 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_820 (he : Even 820) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 820 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 820 + 2 ∧ (p ≠ q ∨ (820 + 1).Prime)) :=
  Or.inl ⟨5, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (he : Even 821) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 821 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 821 + 2 ∧ (p ≠ q ∨ (821 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_822 (he : Even 822) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 822 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 822 + 2 ∧ (p ≠ q ∨ (822 + 1).Prime)) :=
  Or.inl ⟨19, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (he : Even 823) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 823 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 823 + 2 ∧ (p ≠ q ∨ (823 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_824 (he : Even 824) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 824 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 824 + 2 ∧ (p ≠ q ∨ (824 + 1).Prime)) :=
  Or.inl ⟨13, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (he : Even 825) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 825 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 825 + 2 ∧ (p ≠ q ∨ (825 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_826 (he : Even 826) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 826 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 826 + 2 ∧ (p ≠ q ∨ (826 + 1).Prime)) :=
  Or.inl ⟨17, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (he : Even 827) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 827 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 827 + 2 ∧ (p ≠ q ∨ (827 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_828 (he : Even 828) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 828 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 828 + 2 ∧ (p ≠ q ∨ (828 + 1).Prime)) :=
  Or.inl ⟨31, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (he : Even 829) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 829 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 829 + 2 ∧ (p ≠ q ∨ (829 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_830 (he : Even 830) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 830 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 830 + 2 ∧ (p ≠ q ∨ (830 + 1).Prime)) :=
  Or.inl ⟨5, 1657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (he : Even 831) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 831 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 831 + 2 ∧ (p ≠ q ∨ (831 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_832 (he : Even 832) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 832 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 832 + 2 ∧ (p ≠ q ∨ (832 + 1).Prime)) :=
  Or.inl ⟨3, 1663, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 (he : Even 833) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 833 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 833 + 2 ∧ (p ≠ q ∨ (833 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_834 (he : Even 834) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 834 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 834 + 2 ∧ (p ≠ q ∨ (834 + 1).Prime)) :=
  Or.inl ⟨3, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 (he : Even 835) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 835 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 835 + 2 ∧ (p ≠ q ∨ (835 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_836 (he : Even 836) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 836 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 836 + 2 ∧ (p ≠ q ∨ (836 + 1).Prime)) :=
  Or.inl ⟨5, 1669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (he : Even 837) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 837 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 837 + 2 ∧ (p ≠ q ∨ (837 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_838 (he : Even 838) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 838 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 838 + 2 ∧ (p ≠ q ∨ (838 + 1).Prime)) :=
  Or.inl ⟨11, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (he : Even 839) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 839 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 839 + 2 ∧ (p ≠ q ∨ (839 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_840 (he : Even 840) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 840 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 840 + 2 ∧ (p ≠ q ∨ (840 + 1).Prime)) :=
  Or.inl ⟨13, 1669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (he : Even 841) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 841 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 841 + 2 ∧ (p ≠ q ∨ (841 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_842 (he : Even 842) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 842 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 842 + 2 ∧ (p ≠ q ∨ (842 + 1).Prime)) :=
  Or.inl ⟨17, 1669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (he : Even 843) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 843 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 843 + 2 ∧ (p ≠ q ∨ (843 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_844 (he : Even 844) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 844 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 844 + 2 ∧ (p ≠ q ∨ (844 + 1).Prime)) :=
  Or.inl ⟨23, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (he : Even 845) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 845 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 845 + 2 ∧ (p ≠ q ∨ (845 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_846 (he : Even 846) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 846 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 846 + 2 ∧ (p ≠ q ∨ (846 + 1).Prime)) :=
  Or.inl ⟨31, 1663, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (he : Even 847) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 847 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 847 + 2 ∧ (p ≠ q ∨ (847 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_848 (he : Even 848) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 848 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 848 + 2 ∧ (p ≠ q ∨ (848 + 1).Prime)) :=
  Or.inl ⟨5, 1693, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (he : Even 849) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 849 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 849 + 2 ∧ (p ≠ q ∨ (849 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_850 (he : Even 850) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 850 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 850 + 2 ∧ (p ≠ q ∨ (850 + 1).Prime)) :=
  Or.inl ⟨3, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (he : Even 851) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 851 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 851 + 2 ∧ (p ≠ q ∨ (851 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_852 (he : Even 852) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 852 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 852 + 2 ∧ (p ≠ q ∨ (852 + 1).Prime)) :=
  Or.inl ⟨7, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (he : Even 853) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 853 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 853 + 2 ∧ (p ≠ q ∨ (853 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_854 (he : Even 854) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 854 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 854 + 2 ∧ (p ≠ q ∨ (854 + 1).Prime)) :=
  Or.inl ⟨11, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (he : Even 855) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 855 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 855 + 2 ∧ (p ≠ q ∨ (855 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_856 (he : Even 856) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 856 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 856 + 2 ∧ (p ≠ q ∨ (856 + 1).Prime)) :=
  Or.inl ⟨5, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (he : Even 857) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 857 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 857 + 2 ∧ (p ≠ q ∨ (857 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_858 (he : Even 858) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 858 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 858 + 2 ∧ (p ≠ q ∨ (858 + 1).Prime)) :=
  Or.inl ⟨19, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (he : Even 859) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 859 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 859 + 2 ∧ (p ≠ q ∨ (859 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_860 (he : Even 860) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 860 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 860 + 2 ∧ (p ≠ q ∨ (860 + 1).Prime)) :=
  Or.inl ⟨13, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (he : Even 861) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 861 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 861 + 2 ∧ (p ≠ q ∨ (861 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_862 (he : Even 862) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 862 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 862 + 2 ∧ (p ≠ q ∨ (862 + 1).Prime)) :=
  Or.inl ⟨3, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (he : Even 863) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 863 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 863 + 2 ∧ (p ≠ q ∨ (863 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_864 (he : Even 864) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 864 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 864 + 2 ∧ (p ≠ q ∨ (864 + 1).Prime)) :=
  Or.inl ⟨7, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (he : Even 865) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 865 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 865 + 2 ∧ (p ≠ q ∨ (865 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_866 (he : Even 866) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 866 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 866 + 2 ∧ (p ≠ q ∨ (866 + 1).Prime)) :=
  Or.inl ⟨11, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (he : Even 867) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 867 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 867 + 2 ∧ (p ≠ q ∨ (867 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_868 (he : Even 868) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 868 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 868 + 2 ∧ (p ≠ q ∨ (868 + 1).Prime)) :=
  Or.inl ⟨5, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (he : Even 869) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 869 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 869 + 2 ∧ (p ≠ q ∨ (869 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_870 (he : Even 870) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 870 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 870 + 2 ∧ (p ≠ q ∨ (870 + 1).Prime)) :=
  Or.inl ⟨19, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (he : Even 871) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 871 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 871 + 2 ∧ (p ≠ q ∨ (871 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_872 (he : Even 872) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 872 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 872 + 2 ∧ (p ≠ q ∨ (872 + 1).Prime)) :=
  Or.inl ⟨5, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (he : Even 873) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 873 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 873 + 2 ∧ (p ≠ q ∨ (873 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_874 (he : Even 874) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 874 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 874 + 2 ∧ (p ≠ q ∨ (874 + 1).Prime)) :=
  Or.inl ⟨3, 1747, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (he : Even 875) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 875 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 875 + 2 ∧ (p ≠ q ∨ (875 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_876 (he : Even 876) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 876 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 876 + 2 ∧ (p ≠ q ∨ (876 + 1).Prime)) :=
  Or.inl ⟨7, 1747, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (he : Even 877) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 877 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 877 + 2 ∧ (p ≠ q ∨ (877 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_878 (he : Even 878) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 878 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 878 + 2 ∧ (p ≠ q ∨ (878 + 1).Prime)) :=
  Or.inl ⟨5, 1753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (he : Even 879) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 879 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 879 + 2 ∧ (p ≠ q ∨ (879 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_880 (he : Even 880) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 880 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 880 + 2 ∧ (p ≠ q ∨ (880 + 1).Prime)) :=
  Or.inl ⟨3, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 (he : Even 881) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 881 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 881 + 2 ∧ (p ≠ q ∨ (881 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_882 (he : Even 882) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 882 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 882 + 2 ∧ (p ≠ q ∨ (882 + 1).Prime)) :=
  Or.inl ⟨7, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (he : Even 883) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 883 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 883 + 2 ∧ (p ≠ q ∨ (883 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_884 (he : Even 884) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 884 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 884 + 2 ∧ (p ≠ q ∨ (884 + 1).Prime)) :=
  Or.inl ⟨11, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (he : Even 885) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 885 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 885 + 2 ∧ (p ≠ q ∨ (885 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_886 (he : Even 886) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 886 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 886 + 2 ∧ (p ≠ q ∨ (886 + 1).Prime)) :=
  Or.inl ⟨41, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (he : Even 887) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 887 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 887 + 2 ∧ (p ≠ q ∨ (887 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_888 (he : Even 888) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 888 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 888 + 2 ∧ (p ≠ q ∨ (888 + 1).Prime)) :=
  Or.inl ⟨19, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (he : Even 889) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 889 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 889 + 2 ∧ (p ≠ q ∨ (889 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_890 (he : Even 890) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 890 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 890 + 2 ∧ (p ≠ q ∨ (890 + 1).Prime)) :=
  Or.inl ⟨5, 1777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (he : Even 891) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 891 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 891 + 2 ∧ (p ≠ q ∨ (891 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_892 (he : Even 892) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 892 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 892 + 2 ∧ (p ≠ q ∨ (892 + 1).Prime)) :=
  Or.inl ⟨3, 1783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (he : Even 893) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 893 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 893 + 2 ∧ (p ≠ q ∨ (893 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_894 (he : Even 894) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 894 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 894 + 2 ∧ (p ≠ q ∨ (894 + 1).Prime)) :=
  Or.inl ⟨3, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (he : Even 895) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 895 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 895 + 2 ∧ (p ≠ q ∨ (895 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_896 (he : Even 896) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 896 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 896 + 2 ∧ (p ≠ q ∨ (896 + 1).Prime)) :=
  Or.inl ⟨5, 1789, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (he : Even 897) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 897 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 897 + 2 ∧ (p ≠ q ∨ (897 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_898 (he : Even 898) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 898 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 898 + 2 ∧ (p ≠ q ∨ (898 + 1).Prime)) :=
  Or.inl ⟨11, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (he : Even 899) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 899 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 899 + 2 ∧ (p ≠ q ∨ (899 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_900 (he : Even 900) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 900 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 900 + 2 ∧ (p ≠ q ∨ (900 + 1).Prime)) :=
  Or.inl ⟨13, 1789, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 (he : Even 901) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 901 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 901 + 2 ∧ (p ≠ q ∨ (901 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_902 (he : Even 902) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 902 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 902 + 2 ∧ (p ≠ q ∨ (902 + 1).Prime)) :=
  Or.inl ⟨5, 1801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (he : Even 903) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 903 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 903 + 2 ∧ (p ≠ q ∨ (903 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_904 (he : Even 904) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 904 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 904 + 2 ∧ (p ≠ q ∨ (904 + 1).Prime)) :=
  Or.inl ⟨23, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (he : Even 905) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 905 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 905 + 2 ∧ (p ≠ q ∨ (905 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_906 (he : Even 906) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 906 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 906 + 2 ∧ (p ≠ q ∨ (906 + 1).Prime)) :=
  Or.inl ⟨3, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (he : Even 907) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 907 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 907 + 2 ∧ (p ≠ q ∨ (907 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_908 (he : Even 908) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 908 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 908 + 2 ∧ (p ≠ q ∨ (908 + 1).Prime)) :=
  Or.inl ⟨7, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (he : Even 909) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 909 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 909 + 2 ∧ (p ≠ q ∨ (909 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_910 (he : Even 910) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 910 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 910 + 2 ∧ (p ≠ q ∨ (910 + 1).Prime)) :=
  Or.inl ⟨11, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (he : Even 911) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 911 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 911 + 2 ∧ (p ≠ q ∨ (911 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_912 (he : Even 912) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 912 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 912 + 2 ∧ (p ≠ q ∨ (912 + 1).Prime)) :=
  Or.inl ⟨3, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 (he : Even 913) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 913 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 913 + 2 ∧ (p ≠ q ∨ (913 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_914 (he : Even 914) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 914 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 914 + 2 ∧ (p ≠ q ∨ (914 + 1).Prime)) :=
  Or.inl ⟨7, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (he : Even 915) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 915 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 915 + 2 ∧ (p ≠ q ∨ (915 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_916 (he : Even 916) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 916 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 916 + 2 ∧ (p ≠ q ∨ (916 + 1).Prime)) :=
  Or.inl ⟨3, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (he : Even 917) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 917 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 917 + 2 ∧ (p ≠ q ∨ (917 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_918 (he : Even 918) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 918 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 918 + 2 ∧ (p ≠ q ∨ (918 + 1).Prime)) :=
  Or.inl ⟨7, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (he : Even 919) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 919 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 919 + 2 ∧ (p ≠ q ∨ (919 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_920 (he : Even 920) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 920 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 920 + 2 ∧ (p ≠ q ∨ (920 + 1).Prime)) :=
  Or.inl ⟨11, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (he : Even 921) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 921 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 921 + 2 ∧ (p ≠ q ∨ (921 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_922 (he : Even 922) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 922 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 922 + 2 ∧ (p ≠ q ∨ (922 + 1).Prime)) :=
  Or.inl ⟨23, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (he : Even 923) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 923 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 923 + 2 ∧ (p ≠ q ∨ (923 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_924 (he : Even 924) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 924 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 924 + 2 ∧ (p ≠ q ∨ (924 + 1).Prime)) :=
  Or.inl ⟨3, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (he : Even 925) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 925 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 925 + 2 ∧ (p ≠ q ∨ (925 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_926 (he : Even 926) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 926 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 926 + 2 ∧ (p ≠ q ∨ (926 + 1).Prime)) :=
  Or.inl ⟨7, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (he : Even 927) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 927 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 927 + 2 ∧ (p ≠ q ∨ (927 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_928 (he : Even 928) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 928 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 928 + 2 ∧ (p ≠ q ∨ (928 + 1).Prime)) :=
  Or.inl ⟨11, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (he : Even 929) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 929 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 929 + 2 ∧ (p ≠ q ∨ (929 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_930 (he : Even 930) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 930 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 930 + 2 ∧ (p ≠ q ∨ (930 + 1).Prime)) :=
  Or.inl ⟨31, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (he : Even 931) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 931 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 931 + 2 ∧ (p ≠ q ∨ (931 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_932 (he : Even 932) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 932 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 932 + 2 ∧ (p ≠ q ∨ (932 + 1).Prime)) :=
  Or.inl ⟨5, 1861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (he : Even 933) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 933 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 933 + 2 ∧ (p ≠ q ∨ (933 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_934 (he : Even 934) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 934 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 934 + 2 ∧ (p ≠ q ∨ (934 + 1).Prime)) :=
  Or.inl ⟨3, 1867, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (he : Even 935) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 935 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 935 + 2 ∧ (p ≠ q ∨ (935 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_936 (he : Even 936) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 936 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 936 + 2 ∧ (p ≠ q ∨ (936 + 1).Prime)) :=
  Or.inl ⟨3, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (he : Even 937) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 937 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 937 + 2 ∧ (p ≠ q ∨ (937 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_938 (he : Even 938) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 938 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 938 + 2 ∧ (p ≠ q ∨ (938 + 1).Prime)) :=
  Or.inl ⟨5, 1873, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (he : Even 939) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 939 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 939 + 2 ∧ (p ≠ q ∨ (939 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_940 (he : Even 940) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 940 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 940 + 2 ∧ (p ≠ q ∨ (940 + 1).Prime)) :=
  Or.inl ⟨3, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (he : Even 941) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 941 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 941 + 2 ∧ (p ≠ q ∨ (941 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_942 (he : Even 942) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 942 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 942 + 2 ∧ (p ≠ q ∨ (942 + 1).Prime)) :=
  Or.inl ⟨7, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (he : Even 943) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 943 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 943 + 2 ∧ (p ≠ q ∨ (943 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_944 (he : Even 944) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 944 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 944 + 2 ∧ (p ≠ q ∨ (944 + 1).Prime)) :=
  Or.inl ⟨11, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (he : Even 945) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 945 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 945 + 2 ∧ (p ≠ q ∨ (945 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_946 (he : Even 946) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 946 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 946 + 2 ∧ (p ≠ q ∨ (946 + 1).Prime)) :=
  Or.inl ⟨5, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (he : Even 947) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 947 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 947 + 2 ∧ (p ≠ q ∨ (947 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_948 (he : Even 948) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 948 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 948 + 2 ∧ (p ≠ q ∨ (948 + 1).Prime)) :=
  Or.inl ⟨19, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (he : Even 949) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 949 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 949 + 2 ∧ (p ≠ q ∨ (949 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_950 (he : Even 950) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 950 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 950 + 2 ∧ (p ≠ q ∨ (950 + 1).Prime)) :=
  Or.inl ⟨13, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0

private theorem of_range (n : ℕ) (hlo : 801 ≤ n) (hN : n ≤ 950) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n hlo (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0
  exact block_926_950 n h926 hN h0

def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 950 → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

def H2 : Prop := ∀ n : ℕ, 950 < n → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 801 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 950
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
