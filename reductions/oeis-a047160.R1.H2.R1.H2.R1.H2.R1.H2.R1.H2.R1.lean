import OMAReductions.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a047160.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 3950 (cases in [3801, 3950]). -/

namespace OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3801 : ∃ m : ℕ, m ≤ 3801 ∧ (3801 - m).Prime ∧ (3801 + m).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3802 : ∃ m : ℕ, m ≤ 3802 ∧ (3802 - m).Prime ∧ (3802 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3803 : ∃ m : ℕ, m ≤ 3803 ∧ (3803 - m).Prime ∧ (3803 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3804 : ∃ m : ℕ, m ≤ 3804 ∧ (3804 - m).Prime ∧ (3804 + m).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3805 : ∃ m : ℕ, m ≤ 3805 ∧ (3805 - m).Prime ∧ (3805 + m).Prime :=
  ⟨72, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3806 : ∃ m : ℕ, m ≤ 3806 ∧ (3806 - m).Prime ∧ (3806 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3807 : ∃ m : ℕ, m ≤ 3807 ∧ (3807 - m).Prime ∧ (3807 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3808 : ∃ m : ℕ, m ≤ 3808 ∧ (3808 - m).Prime ∧ (3808 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3809 : ∃ m : ℕ, m ≤ 3809 ∧ (3809 - m).Prime ∧ (3809 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3810 : ∃ m : ℕ, m ≤ 3810 ∧ (3810 - m).Prime ∧ (3810 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3811 : ∃ m : ℕ, m ≤ 3811 ∧ (3811 - m).Prime ∧ (3811 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3812 : ∃ m : ℕ, m ≤ 3812 ∧ (3812 - m).Prime ∧ (3812 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3813 : ∃ m : ℕ, m ≤ 3813 ∧ (3813 - m).Prime ∧ (3813 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3814 : ∃ m : ℕ, m ≤ 3814 ∧ (3814 - m).Prime ∧ (3814 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3815 : ∃ m : ℕ, m ≤ 3815 ∧ (3815 - m).Prime ∧ (3815 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3816 : ∃ m : ℕ, m ≤ 3816 ∧ (3816 - m).Prime ∧ (3816 + m).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3817 : ∃ m : ℕ, m ≤ 3817 ∧ (3817 - m).Prime ∧ (3817 + m).Prime :=
  ⟨90, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3818 : ∃ m : ℕ, m ≤ 3818 ∧ (3818 - m).Prime ∧ (3818 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3819 : ∃ m : ℕ, m ≤ 3819 ∧ (3819 - m).Prime ∧ (3819 + m).Prime :=
  ⟨58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3820 : ∃ m : ℕ, m ≤ 3820 ∧ (3820 - m).Prime ∧ (3820 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3821 : ∃ m : ℕ, m ≤ 3821 ∧ (3821 - m).Prime ∧ (3821 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3822 : ∃ m : ℕ, m ≤ 3822 ∧ (3822 - m).Prime ∧ (3822 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3823 : ∃ m : ℕ, m ≤ 3823 ∧ (3823 - m).Prime ∧ (3823 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3824 : ∃ m : ℕ, m ≤ 3824 ∧ (3824 - m).Prime ∧ (3824 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3825 : ∃ m : ℕ, m ≤ 3825 ∧ (3825 - m).Prime ∧ (3825 + m).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3826 : ∃ m : ℕ, m ≤ 3826 ∧ (3826 - m).Prime ∧ (3826 + m).Prime :=
  ⟨93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3827 : ∃ m : ℕ, m ≤ 3827 ∧ (3827 - m).Prime ∧ (3827 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3828 : ∃ m : ℕ, m ≤ 3828 ∧ (3828 - m).Prime ∧ (3828 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3829 : ∃ m : ℕ, m ≤ 3829 ∧ (3829 - m).Prime ∧ (3829 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3830 : ∃ m : ℕ, m ≤ 3830 ∧ (3830 - m).Prime ∧ (3830 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3831 : ∃ m : ℕ, m ≤ 3831 ∧ (3831 - m).Prime ∧ (3831 + m).Prime :=
  ⟨92, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3832 : ∃ m : ℕ, m ≤ 3832 ∧ (3832 - m).Prime ∧ (3832 + m).Prime :=
  ⟨99, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3833 : ∃ m : ℕ, m ≤ 3833 ∧ (3833 - m).Prime ∧ (3833 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3834 : ∃ m : ℕ, m ≤ 3834 ∧ (3834 - m).Prime ∧ (3834 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3835 : ∃ m : ℕ, m ≤ 3835 ∧ (3835 - m).Prime ∧ (3835 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3836 : ∃ m : ℕ, m ≤ 3836 ∧ (3836 - m).Prime ∧ (3836 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3837 : ∃ m : ℕ, m ≤ 3837 ∧ (3837 - m).Prime ∧ (3837 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3838 : ∃ m : ℕ, m ≤ 3838 ∧ (3838 - m).Prime ∧ (3838 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3839 : ∃ m : ℕ, m ≤ 3839 ∧ (3839 - m).Prime ∧ (3839 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3840 : ∃ m : ℕ, m ≤ 3840 ∧ (3840 - m).Prime ∧ (3840 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3841 : ∃ m : ℕ, m ≤ 3841 ∧ (3841 - m).Prime ∧ (3841 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3842 : ∃ m : ℕ, m ≤ 3842 ∧ (3842 - m).Prime ∧ (3842 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3843 : ∃ m : ℕ, m ≤ 3843 ∧ (3843 - m).Prime ∧ (3843 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3844 : ∃ m : ℕ, m ≤ 3844 ∧ (3844 - m).Prime ∧ (3844 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3845 : ∃ m : ℕ, m ≤ 3845 ∧ (3845 - m).Prime ∧ (3845 + m).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3846 : ∃ m : ℕ, m ≤ 3846 ∧ (3846 - m).Prime ∧ (3846 + m).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3847 : ∃ m : ℕ, m ≤ 3847 ∧ (3847 - m).Prime ∧ (3847 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3848 : ∃ m : ℕ, m ≤ 3848 ∧ (3848 - m).Prime ∧ (3848 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3849 : ∃ m : ℕ, m ≤ 3849 ∧ (3849 - m).Prime ∧ (3849 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3850 : ∃ m : ℕ, m ≤ 3850 ∧ (3850 - m).Prime ∧ (3850 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3851 : ∃ m : ℕ, m ≤ 3851 ∧ (3851 - m).Prime ∧ (3851 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3852 : ∃ m : ℕ, m ≤ 3852 ∧ (3852 - m).Prime ∧ (3852 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3853 : ∃ m : ℕ, m ≤ 3853 ∧ (3853 - m).Prime ∧ (3853 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3854 : ∃ m : ℕ, m ≤ 3854 ∧ (3854 - m).Prime ∧ (3854 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3855 : ∃ m : ℕ, m ≤ 3855 ∧ (3855 - m).Prime ∧ (3855 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3856 : ∃ m : ℕ, m ≤ 3856 ∧ (3856 - m).Prime ∧ (3856 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3857 : ∃ m : ℕ, m ≤ 3857 ∧ (3857 - m).Prime ∧ (3857 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3858 : ∃ m : ℕ, m ≤ 3858 ∧ (3858 - m).Prime ∧ (3858 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3859 : ∃ m : ℕ, m ≤ 3859 ∧ (3859 - m).Prime ∧ (3859 + m).Prime :=
  ⟨162, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3860 : ∃ m : ℕ, m ≤ 3860 ∧ (3860 - m).Prime ∧ (3860 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3861 : ∃ m : ℕ, m ≤ 3861 ∧ (3861 - m).Prime ∧ (3861 + m).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3862 : ∃ m : ℕ, m ≤ 3862 ∧ (3862 - m).Prime ∧ (3862 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3863 : ∃ m : ℕ, m ≤ 3863 ∧ (3863 - m).Prime ∧ (3863 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3864 : ∃ m : ℕ, m ≤ 3864 ∧ (3864 - m).Prime ∧ (3864 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3865 : ∃ m : ℕ, m ≤ 3865 ∧ (3865 - m).Prime ∧ (3865 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3866 : ∃ m : ℕ, m ≤ 3866 ∧ (3866 - m).Prime ∧ (3866 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3867 : ∃ m : ℕ, m ≤ 3867 ∧ (3867 - m).Prime ∧ (3867 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3868 : ∃ m : ℕ, m ≤ 3868 ∧ (3868 - m).Prime ∧ (3868 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3869 : ∃ m : ℕ, m ≤ 3869 ∧ (3869 - m).Prime ∧ (3869 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3870 : ∃ m : ℕ, m ≤ 3870 ∧ (3870 - m).Prime ∧ (3870 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3871 : ∃ m : ℕ, m ≤ 3871 ∧ (3871 - m).Prime ∧ (3871 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3872 : ∃ m : ℕ, m ≤ 3872 ∧ (3872 - m).Prime ∧ (3872 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3873 : ∃ m : ℕ, m ≤ 3873 ∧ (3873 - m).Prime ∧ (3873 + m).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3874 : ∃ m : ℕ, m ≤ 3874 ∧ (3874 - m).Prime ∧ (3874 + m).Prime :=
  ⟨147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3875 : ∃ m : ℕ, m ≤ 3875 ∧ (3875 - m).Prime ∧ (3875 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3876 : ∃ m : ℕ, m ≤ 3876 ∧ (3876 - m).Prime ∧ (3876 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3877 : ∃ m : ℕ, m ≤ 3877 ∧ (3877 - m).Prime ∧ (3877 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3878 : ∃ m : ℕ, m ≤ 3878 ∧ (3878 - m).Prime ∧ (3878 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3879 : ∃ m : ℕ, m ≤ 3879 ∧ (3879 - m).Prime ∧ (3879 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3880 : ∃ m : ℕ, m ≤ 3880 ∧ (3880 - m).Prime ∧ (3880 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3881 : ∃ m : ℕ, m ≤ 3881 ∧ (3881 - m).Prime ∧ (3881 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3882 : ∃ m : ℕ, m ≤ 3882 ∧ (3882 - m).Prime ∧ (3882 + m).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3883 : ∃ m : ℕ, m ≤ 3883 ∧ (3883 - m).Prime ∧ (3883 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3884 : ∃ m : ℕ, m ≤ 3884 ∧ (3884 - m).Prime ∧ (3884 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3885 : ∃ m : ℕ, m ≤ 3885 ∧ (3885 - m).Prime ∧ (3885 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3886 : ∃ m : ℕ, m ≤ 3886 ∧ (3886 - m).Prime ∧ (3886 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3887 : ∃ m : ℕ, m ≤ 3887 ∧ (3887 - m).Prime ∧ (3887 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3888 : ∃ m : ℕ, m ≤ 3888 ∧ (3888 - m).Prime ∧ (3888 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3889 : ∃ m : ℕ, m ≤ 3889 ∧ (3889 - m).Prime ∧ (3889 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3890 : ∃ m : ℕ, m ≤ 3890 ∧ (3890 - m).Prime ∧ (3890 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3891 : ∃ m : ℕ, m ≤ 3891 ∧ (3891 - m).Prime ∧ (3891 + m).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3892 : ∃ m : ℕ, m ≤ 3892 ∧ (3892 - m).Prime ∧ (3892 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3893 : ∃ m : ℕ, m ≤ 3893 ∧ (3893 - m).Prime ∧ (3893 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3894 : ∃ m : ℕ, m ≤ 3894 ∧ (3894 - m).Prime ∧ (3894 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3895 : ∃ m : ℕ, m ≤ 3895 ∧ (3895 - m).Prime ∧ (3895 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3896 : ∃ m : ℕ, m ≤ 3896 ∧ (3896 - m).Prime ∧ (3896 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3897 : ∃ m : ℕ, m ≤ 3897 ∧ (3897 - m).Prime ∧ (3897 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3898 : ∃ m : ℕ, m ≤ 3898 ∧ (3898 - m).Prime ∧ (3898 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3899 : ∃ m : ℕ, m ≤ 3899 ∧ (3899 - m).Prime ∧ (3899 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3900 : ∃ m : ℕ, m ≤ 3900 ∧ (3900 - m).Prime ∧ (3900 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3901 : ∃ m : ℕ, m ≤ 3901 ∧ (3901 - m).Prime ∧ (3901 + m).Prime :=
  ⟨192, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3902 : ∃ m : ℕ, m ≤ 3902 ∧ (3902 - m).Prime ∧ (3902 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3903 : ∃ m : ℕ, m ≤ 3903 ∧ (3903 - m).Prime ∧ (3903 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3904 : ∃ m : ℕ, m ≤ 3904 ∧ (3904 - m).Prime ∧ (3904 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3905 : ∃ m : ℕ, m ≤ 3905 ∧ (3905 - m).Prime ∧ (3905 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3906 : ∃ m : ℕ, m ≤ 3906 ∧ (3906 - m).Prime ∧ (3906 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3907 : ∃ m : ℕ, m ≤ 3907 ∧ (3907 - m).Prime ∧ (3907 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3908 : ∃ m : ℕ, m ≤ 3908 ∧ (3908 - m).Prime ∧ (3908 + m).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3909 : ∃ m : ℕ, m ≤ 3909 ∧ (3909 - m).Prime ∧ (3909 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3910 : ∃ m : ℕ, m ≤ 3910 ∧ (3910 - m).Prime ∧ (3910 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3911 : ∃ m : ℕ, m ≤ 3911 ∧ (3911 - m).Prime ∧ (3911 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3912 : ∃ m : ℕ, m ≤ 3912 ∧ (3912 - m).Prime ∧ (3912 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3913 : ∃ m : ℕ, m ≤ 3913 ∧ (3913 - m).Prime ∧ (3913 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3914 : ∃ m : ℕ, m ≤ 3914 ∧ (3914 - m).Prime ∧ (3914 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3915 : ∃ m : ℕ, m ≤ 3915 ∧ (3915 - m).Prime ∧ (3915 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3916 : ∃ m : ℕ, m ≤ 3916 ∧ (3916 - m).Prime ∧ (3916 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3917 : ∃ m : ℕ, m ≤ 3917 ∧ (3917 - m).Prime ∧ (3917 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3918 : ∃ m : ℕ, m ≤ 3918 ∧ (3918 - m).Prime ∧ (3918 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3919 : ∃ m : ℕ, m ≤ 3919 ∧ (3919 - m).Prime ∧ (3919 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3920 : ∃ m : ℕ, m ≤ 3920 ∧ (3920 - m).Prime ∧ (3920 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3921 : ∃ m : ℕ, m ≤ 3921 ∧ (3921 - m).Prime ∧ (3921 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3922 : ∃ m : ℕ, m ≤ 3922 ∧ (3922 - m).Prime ∧ (3922 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3923 : ∃ m : ℕ, m ≤ 3923 ∧ (3923 - m).Prime ∧ (3923 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3924 : ∃ m : ℕ, m ≤ 3924 ∧ (3924 - m).Prime ∧ (3924 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3925 : ∃ m : ℕ, m ≤ 3925 ∧ (3925 - m).Prime ∧ (3925 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3926 : ∃ m : ℕ, m ≤ 3926 ∧ (3926 - m).Prime ∧ (3926 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3927 : ∃ m : ℕ, m ≤ 3927 ∧ (3927 - m).Prime ∧ (3927 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3928 : ∃ m : ℕ, m ≤ 3928 ∧ (3928 - m).Prime ∧ (3928 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3929 : ∃ m : ℕ, m ≤ 3929 ∧ (3929 - m).Prime ∧ (3929 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3930 : ∃ m : ℕ, m ≤ 3930 ∧ (3930 - m).Prime ∧ (3930 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3931 : ∃ m : ℕ, m ≤ 3931 ∧ (3931 - m).Prime ∧ (3931 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3932 : ∃ m : ℕ, m ≤ 3932 ∧ (3932 - m).Prime ∧ (3932 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3933 : ∃ m : ℕ, m ≤ 3933 ∧ (3933 - m).Prime ∧ (3933 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3934 : ∃ m : ℕ, m ≤ 3934 ∧ (3934 - m).Prime ∧ (3934 + m).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3935 : ∃ m : ℕ, m ≤ 3935 ∧ (3935 - m).Prime ∧ (3935 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3936 : ∃ m : ℕ, m ≤ 3936 ∧ (3936 - m).Prime ∧ (3936 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3937 : ∃ m : ℕ, m ≤ 3937 ∧ (3937 - m).Prime ∧ (3937 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3938 : ∃ m : ℕ, m ≤ 3938 ∧ (3938 - m).Prime ∧ (3938 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3939 : ∃ m : ℕ, m ≤ 3939 ∧ (3939 - m).Prime ∧ (3939 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3940 : ∃ m : ℕ, m ≤ 3940 ∧ (3940 - m).Prime ∧ (3940 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3941 : ∃ m : ℕ, m ≤ 3941 ∧ (3941 - m).Prime ∧ (3941 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3942 : ∃ m : ℕ, m ≤ 3942 ∧ (3942 - m).Prime ∧ (3942 + m).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3943 : ∃ m : ℕ, m ≤ 3943 ∧ (3943 - m).Prime ∧ (3943 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3944 : ∃ m : ℕ, m ≤ 3944 ∧ (3944 - m).Prime ∧ (3944 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3945 : ∃ m : ℕ, m ≤ 3945 ∧ (3945 - m).Prime ∧ (3945 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3946 : ∃ m : ℕ, m ≤ 3946 ∧ (3946 - m).Prime ∧ (3946 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3947 : ∃ m : ℕ, m ≤ 3947 ∧ (3947 - m).Prime ∧ (3947 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3948 : ∃ m : ℕ, m ≤ 3948 ∧ (3948 - m).Prime ∧ (3948 + m).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3949 : ∃ m : ℕ, m ≤ 3949 ∧ (3949 - m).Prime ∧ (3949 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3950 : ∃ m : ℕ, m ≤ 3950 ∧ (3950 - m).Prime ∧ (3950 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩

private theorem block_3801_3825 (n : ℕ) (hlo : 3801 ≤ n) (hhi : n ≤ 3825) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3801
  · exact exists_3802
  · exact exists_3803
  · exact exists_3804
  · exact exists_3805
  · exact exists_3806
  · exact exists_3807
  · exact exists_3808
  · exact exists_3809
  · exact exists_3810
  · exact exists_3811
  · exact exists_3812
  · exact exists_3813
  · exact exists_3814
  · exact exists_3815
  · exact exists_3816
  · exact exists_3817
  · exact exists_3818
  · exact exists_3819
  · exact exists_3820
  · exact exists_3821
  · exact exists_3822
  · exact exists_3823
  · exact exists_3824
  · exact exists_3825
private theorem block_3826_3850 (n : ℕ) (hlo : 3826 ≤ n) (hhi : n ≤ 3850) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3826
  · exact exists_3827
  · exact exists_3828
  · exact exists_3829
  · exact exists_3830
  · exact exists_3831
  · exact exists_3832
  · exact exists_3833
  · exact exists_3834
  · exact exists_3835
  · exact exists_3836
  · exact exists_3837
  · exact exists_3838
  · exact exists_3839
  · exact exists_3840
  · exact exists_3841
  · exact exists_3842
  · exact exists_3843
  · exact exists_3844
  · exact exists_3845
  · exact exists_3846
  · exact exists_3847
  · exact exists_3848
  · exact exists_3849
  · exact exists_3850
private theorem block_3851_3875 (n : ℕ) (hlo : 3851 ≤ n) (hhi : n ≤ 3875) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3851
  · exact exists_3852
  · exact exists_3853
  · exact exists_3854
  · exact exists_3855
  · exact exists_3856
  · exact exists_3857
  · exact exists_3858
  · exact exists_3859
  · exact exists_3860
  · exact exists_3861
  · exact exists_3862
  · exact exists_3863
  · exact exists_3864
  · exact exists_3865
  · exact exists_3866
  · exact exists_3867
  · exact exists_3868
  · exact exists_3869
  · exact exists_3870
  · exact exists_3871
  · exact exists_3872
  · exact exists_3873
  · exact exists_3874
  · exact exists_3875
private theorem block_3876_3900 (n : ℕ) (hlo : 3876 ≤ n) (hhi : n ≤ 3900) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3876
  · exact exists_3877
  · exact exists_3878
  · exact exists_3879
  · exact exists_3880
  · exact exists_3881
  · exact exists_3882
  · exact exists_3883
  · exact exists_3884
  · exact exists_3885
  · exact exists_3886
  · exact exists_3887
  · exact exists_3888
  · exact exists_3889
  · exact exists_3890
  · exact exists_3891
  · exact exists_3892
  · exact exists_3893
  · exact exists_3894
  · exact exists_3895
  · exact exists_3896
  · exact exists_3897
  · exact exists_3898
  · exact exists_3899
  · exact exists_3900
private theorem block_3901_3925 (n : ℕ) (hlo : 3901 ≤ n) (hhi : n ≤ 3925) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3901
  · exact exists_3902
  · exact exists_3903
  · exact exists_3904
  · exact exists_3905
  · exact exists_3906
  · exact exists_3907
  · exact exists_3908
  · exact exists_3909
  · exact exists_3910
  · exact exists_3911
  · exact exists_3912
  · exact exists_3913
  · exact exists_3914
  · exact exists_3915
  · exact exists_3916
  · exact exists_3917
  · exact exists_3918
  · exact exists_3919
  · exact exists_3920
  · exact exists_3921
  · exact exists_3922
  · exact exists_3923
  · exact exists_3924
  · exact exists_3925
private theorem block_3926_3950 (n : ℕ) (hlo : 3926 ≤ n) (hhi : n ≤ 3950) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3926
  · exact exists_3927
  · exact exists_3928
  · exact exists_3929
  · exact exists_3930
  · exact exists_3931
  · exact exists_3932
  · exact exists_3933
  · exact exists_3934
  · exact exists_3935
  · exact exists_3936
  · exact exists_3937
  · exact exists_3938
  · exact exists_3939
  · exact exists_3940
  · exact exists_3941
  · exact exists_3942
  · exact exists_3943
  · exact exists_3944
  · exact exists_3945
  · exact exists_3946
  · exact exists_3947
  · exact exists_3948
  · exact exists_3949
  · exact exists_3950

private theorem of_range (n : ℕ) (hlo : 3801 ≤ n) (hN : n ≤ 3950) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  rcases Nat.lt_or_ge n 3826 with h3826 | h3826
  · exact block_3801_3825 n hlo (Nat.lt_succ_iff.mp h3826)
  rcases Nat.lt_or_ge n 3851 with h3851 | h3851
  · exact block_3826_3850 n h3826 (Nat.lt_succ_iff.mp h3851)
  rcases Nat.lt_or_ge n 3876 with h3876 | h3876
  · exact block_3851_3875 n h3851 (Nat.lt_succ_iff.mp h3876)
  rcases Nat.lt_or_ge n 3901 with h3901 | h3901
  · exact block_3876_3900 n h3876 (Nat.lt_succ_iff.mp h3901)
  rcases Nat.lt_or_ge n 3926 with h3926 | h3926
  · exact block_3901_3925 n h3901 (Nat.lt_succ_iff.mp h3926)
  exact block_3926_3950 n h3926 hN

def H1 : Prop := ∀ n : ℕ, 3800 < n → n ≤ 3950 → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

def H2 : Prop := ∀ n : ℕ, 3950 < n → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3801 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3950
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
