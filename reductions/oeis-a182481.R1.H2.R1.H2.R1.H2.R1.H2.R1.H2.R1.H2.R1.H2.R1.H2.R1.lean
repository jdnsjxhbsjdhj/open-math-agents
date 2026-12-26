import OMAReductions.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a182481.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 3900 (cases in [3751, 3900]). -/

namespace OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3751 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3751 - 1) ∧ Nat.Prime (6 * k * 3751 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3752 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3752 - 1) ∧ Nat.Prime (6 * k * 3752 + 1) :=
  ⟨54, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3753 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3753 - 1) ∧ Nat.Prime (6 * k * 3753 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3754 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3754 - 1) ∧ Nat.Prime (6 * k * 3754 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3755 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3755 - 1) ∧ Nat.Prime (6 * k * 3755 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3756 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3756 - 1) ∧ Nat.Prime (6 * k * 3756 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3757 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3757 - 1) ∧ Nat.Prime (6 * k * 3757 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3758 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3758 - 1) ∧ Nat.Prime (6 * k * 3758 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3759 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3759 - 1) ∧ Nat.Prime (6 * k * 3759 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3760 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3760 - 1) ∧ Nat.Prime (6 * k * 3760 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3761 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3761 - 1) ∧ Nat.Prime (6 * k * 3761 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3762 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3762 - 1) ∧ Nat.Prime (6 * k * 3762 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3763 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3763 - 1) ∧ Nat.Prime (6 * k * 3763 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3764 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3764 - 1) ∧ Nat.Prime (6 * k * 3764 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3765 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3765 - 1) ∧ Nat.Prime (6 * k * 3765 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3766 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3766 - 1) ∧ Nat.Prime (6 * k * 3766 + 1) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3767 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3767 - 1) ∧ Nat.Prime (6 * k * 3767 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3768 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3768 - 1) ∧ Nat.Prime (6 * k * 3768 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3769 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3769 - 1) ∧ Nat.Prime (6 * k * 3769 + 1) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3770 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3770 - 1) ∧ Nat.Prime (6 * k * 3770 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3771 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3771 - 1) ∧ Nat.Prime (6 * k * 3771 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3772 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3772 - 1) ∧ Nat.Prime (6 * k * 3772 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3773 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3773 - 1) ∧ Nat.Prime (6 * k * 3773 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3774 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3774 - 1) ∧ Nat.Prime (6 * k * 3774 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3775 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3775 - 1) ∧ Nat.Prime (6 * k * 3775 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3776 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3776 - 1) ∧ Nat.Prime (6 * k * 3776 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3777 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3777 - 1) ∧ Nat.Prime (6 * k * 3777 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3778 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3778 - 1) ∧ Nat.Prime (6 * k * 3778 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3779 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3779 - 1) ∧ Nat.Prime (6 * k * 3779 + 1) :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3780 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3780 - 1) ∧ Nat.Prime (6 * k * 3780 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3781 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3781 - 1) ∧ Nat.Prime (6 * k * 3781 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3782 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3782 - 1) ∧ Nat.Prime (6 * k * 3782 + 1) :=
  ⟨55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3783 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3783 - 1) ∧ Nat.Prime (6 * k * 3783 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3784 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3784 - 1) ∧ Nat.Prime (6 * k * 3784 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3785 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3785 - 1) ∧ Nat.Prime (6 * k * 3785 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3786 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3786 - 1) ∧ Nat.Prime (6 * k * 3786 + 1) :=
  ⟨80, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3787 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3787 - 1) ∧ Nat.Prime (6 * k * 3787 + 1) :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3788 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3788 - 1) ∧ Nat.Prime (6 * k * 3788 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3789 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3789 - 1) ∧ Nat.Prime (6 * k * 3789 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3790 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3790 - 1) ∧ Nat.Prime (6 * k * 3790 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3791 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3791 - 1) ∧ Nat.Prime (6 * k * 3791 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3792 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3792 - 1) ∧ Nat.Prime (6 * k * 3792 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3793 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3793 - 1) ∧ Nat.Prime (6 * k * 3793 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3794 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3794 - 1) ∧ Nat.Prime (6 * k * 3794 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3795 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3795 - 1) ∧ Nat.Prime (6 * k * 3795 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3796 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3796 - 1) ∧ Nat.Prime (6 * k * 3796 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3797 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3797 - 1) ∧ Nat.Prime (6 * k * 3797 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3798 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3798 - 1) ∧ Nat.Prime (6 * k * 3798 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3799 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3799 - 1) ∧ Nat.Prime (6 * k * 3799 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3800 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3800 - 1) ∧ Nat.Prime (6 * k * 3800 + 1) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3801 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3801 - 1) ∧ Nat.Prime (6 * k * 3801 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3802 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3802 - 1) ∧ Nat.Prime (6 * k * 3802 + 1) :=
  ⟨114, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3803 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3803 - 1) ∧ Nat.Prime (6 * k * 3803 + 1) :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3804 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3804 - 1) ∧ Nat.Prime (6 * k * 3804 + 1) :=
  ⟨77, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3805 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3805 - 1) ∧ Nat.Prime (6 * k * 3805 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3806 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3806 - 1) ∧ Nat.Prime (6 * k * 3806 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3807 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3807 - 1) ∧ Nat.Prime (6 * k * 3807 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3808 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3808 - 1) ∧ Nat.Prime (6 * k * 3808 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3809 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3809 - 1) ∧ Nat.Prime (6 * k * 3809 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3810 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3810 - 1) ∧ Nat.Prime (6 * k * 3810 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3811 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3811 - 1) ∧ Nat.Prime (6 * k * 3811 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3812 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3812 - 1) ∧ Nat.Prime (6 * k * 3812 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3813 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3813 - 1) ∧ Nat.Prime (6 * k * 3813 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3814 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3814 - 1) ∧ Nat.Prime (6 * k * 3814 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3815 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3815 - 1) ∧ Nat.Prime (6 * k * 3815 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3816 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3816 - 1) ∧ Nat.Prime (6 * k * 3816 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3817 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3817 - 1) ∧ Nat.Prime (6 * k * 3817 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3818 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3818 - 1) ∧ Nat.Prime (6 * k * 3818 + 1) :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3819 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3819 - 1) ∧ Nat.Prime (6 * k * 3819 + 1) :=
  ⟨92, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3820 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3820 - 1) ∧ Nat.Prime (6 * k * 3820 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3821 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3821 - 1) ∧ Nat.Prime (6 * k * 3821 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3822 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3822 - 1) ∧ Nat.Prime (6 * k * 3822 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3823 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3823 - 1) ∧ Nat.Prime (6 * k * 3823 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3824 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3824 - 1) ∧ Nat.Prime (6 * k * 3824 + 1) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3825 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3825 - 1) ∧ Nat.Prime (6 * k * 3825 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3826 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3826 - 1) ∧ Nat.Prime (6 * k * 3826 + 1) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3827 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3827 - 1) ∧ Nat.Prime (6 * k * 3827 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3828 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3828 - 1) ∧ Nat.Prime (6 * k * 3828 + 1) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3829 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3829 - 1) ∧ Nat.Prime (6 * k * 3829 + 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3830 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3830 - 1) ∧ Nat.Prime (6 * k * 3830 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3831 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3831 - 1) ∧ Nat.Prime (6 * k * 3831 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3832 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3832 - 1) ∧ Nat.Prime (6 * k * 3832 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3833 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3833 - 1) ∧ Nat.Prime (6 * k * 3833 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3834 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3834 - 1) ∧ Nat.Prime (6 * k * 3834 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3835 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3835 - 1) ∧ Nat.Prime (6 * k * 3835 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3836 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3836 - 1) ∧ Nat.Prime (6 * k * 3836 + 1) :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3837 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3837 - 1) ∧ Nat.Prime (6 * k * 3837 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3838 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3838 - 1) ∧ Nat.Prime (6 * k * 3838 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3839 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3839 - 1) ∧ Nat.Prime (6 * k * 3839 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3840 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3840 - 1) ∧ Nat.Prime (6 * k * 3840 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3841 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3841 - 1) ∧ Nat.Prime (6 * k * 3841 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3842 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3842 - 1) ∧ Nat.Prime (6 * k * 3842 + 1) :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3843 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3843 - 1) ∧ Nat.Prime (6 * k * 3843 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3844 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3844 - 1) ∧ Nat.Prime (6 * k * 3844 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3845 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3845 - 1) ∧ Nat.Prime (6 * k * 3845 + 1) :=
  ⟨49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3846 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3846 - 1) ∧ Nat.Prime (6 * k * 3846 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3847 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3847 - 1) ∧ Nat.Prime (6 * k * 3847 + 1) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3848 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3848 - 1) ∧ Nat.Prime (6 * k * 3848 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3849 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3849 - 1) ∧ Nat.Prime (6 * k * 3849 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3850 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3850 - 1) ∧ Nat.Prime (6 * k * 3850 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3851 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3851 - 1) ∧ Nat.Prime (6 * k * 3851 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3852 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3852 - 1) ∧ Nat.Prime (6 * k * 3852 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3853 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3853 - 1) ∧ Nat.Prime (6 * k * 3853 + 1) :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3854 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3854 - 1) ∧ Nat.Prime (6 * k * 3854 + 1) :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3855 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3855 - 1) ∧ Nat.Prime (6 * k * 3855 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3856 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3856 - 1) ∧ Nat.Prime (6 * k * 3856 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3857 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3857 - 1) ∧ Nat.Prime (6 * k * 3857 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3858 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3858 - 1) ∧ Nat.Prime (6 * k * 3858 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3859 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3859 - 1) ∧ Nat.Prime (6 * k * 3859 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3860 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3860 - 1) ∧ Nat.Prime (6 * k * 3860 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3861 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3861 - 1) ∧ Nat.Prime (6 * k * 3861 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3862 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3862 - 1) ∧ Nat.Prime (6 * k * 3862 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3863 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3863 - 1) ∧ Nat.Prime (6 * k * 3863 + 1) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3864 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3864 - 1) ∧ Nat.Prime (6 * k * 3864 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3865 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3865 - 1) ∧ Nat.Prime (6 * k * 3865 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3866 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3866 - 1) ∧ Nat.Prime (6 * k * 3866 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3867 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3867 - 1) ∧ Nat.Prime (6 * k * 3867 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3868 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3868 - 1) ∧ Nat.Prime (6 * k * 3868 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3869 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3869 - 1) ∧ Nat.Prime (6 * k * 3869 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3870 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3870 - 1) ∧ Nat.Prime (6 * k * 3870 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3871 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3871 - 1) ∧ Nat.Prime (6 * k * 3871 + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3872 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3872 - 1) ∧ Nat.Prime (6 * k * 3872 + 1) :=
  ⟨49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3873 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3873 - 1) ∧ Nat.Prime (6 * k * 3873 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3874 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3874 - 1) ∧ Nat.Prime (6 * k * 3874 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3875 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3875 - 1) ∧ Nat.Prime (6 * k * 3875 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3876 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3876 - 1) ∧ Nat.Prime (6 * k * 3876 + 1) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3877 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3877 - 1) ∧ Nat.Prime (6 * k * 3877 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3878 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3878 - 1) ∧ Nat.Prime (6 * k * 3878 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3879 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3879 - 1) ∧ Nat.Prime (6 * k * 3879 + 1) :=
  ⟨100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3880 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3880 - 1) ∧ Nat.Prime (6 * k * 3880 + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3881 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3881 - 1) ∧ Nat.Prime (6 * k * 3881 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3882 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3882 - 1) ∧ Nat.Prime (6 * k * 3882 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3883 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3883 - 1) ∧ Nat.Prime (6 * k * 3883 + 1) :=
  ⟨44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3884 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3884 - 1) ∧ Nat.Prime (6 * k * 3884 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3885 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3885 - 1) ∧ Nat.Prime (6 * k * 3885 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3886 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3886 - 1) ∧ Nat.Prime (6 * k * 3886 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3887 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3887 - 1) ∧ Nat.Prime (6 * k * 3887 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3888 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3888 - 1) ∧ Nat.Prime (6 * k * 3888 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3889 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3889 - 1) ∧ Nat.Prime (6 * k * 3889 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3890 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3890 - 1) ∧ Nat.Prime (6 * k * 3890 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3891 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3891 - 1) ∧ Nat.Prime (6 * k * 3891 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3892 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3892 - 1) ∧ Nat.Prime (6 * k * 3892 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3893 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3893 - 1) ∧ Nat.Prime (6 * k * 3893 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3894 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3894 - 1) ∧ Nat.Prime (6 * k * 3894 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3895 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3895 - 1) ∧ Nat.Prime (6 * k * 3895 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3896 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3896 - 1) ∧ Nat.Prime (6 * k * 3896 + 1) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3897 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3897 - 1) ∧ Nat.Prime (6 * k * 3897 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3898 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3898 - 1) ∧ Nat.Prime (6 * k * 3898 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3899 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3899 - 1) ∧ Nat.Prime (6 * k * 3899 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3900 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3900 - 1) ∧ Nat.Prime (6 * k * 3900 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩

private theorem block_3751_3775 (n : ℕ) (hlo : 3751 ≤ n) (hhi : n ≤ 3775) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3751
  · exact exists_3752
  · exact exists_3753
  · exact exists_3754
  · exact exists_3755
  · exact exists_3756
  · exact exists_3757
  · exact exists_3758
  · exact exists_3759
  · exact exists_3760
  · exact exists_3761
  · exact exists_3762
  · exact exists_3763
  · exact exists_3764
  · exact exists_3765
  · exact exists_3766
  · exact exists_3767
  · exact exists_3768
  · exact exists_3769
  · exact exists_3770
  · exact exists_3771
  · exact exists_3772
  · exact exists_3773
  · exact exists_3774
  · exact exists_3775
private theorem block_3776_3800 (n : ℕ) (hlo : 3776 ≤ n) (hhi : n ≤ 3800) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3776
  · exact exists_3777
  · exact exists_3778
  · exact exists_3779
  · exact exists_3780
  · exact exists_3781
  · exact exists_3782
  · exact exists_3783
  · exact exists_3784
  · exact exists_3785
  · exact exists_3786
  · exact exists_3787
  · exact exists_3788
  · exact exists_3789
  · exact exists_3790
  · exact exists_3791
  · exact exists_3792
  · exact exists_3793
  · exact exists_3794
  · exact exists_3795
  · exact exists_3796
  · exact exists_3797
  · exact exists_3798
  · exact exists_3799
  · exact exists_3800
private theorem block_3801_3825 (n : ℕ) (hlo : 3801 ≤ n) (hhi : n ≤ 3825) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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

private theorem of_range (n : ℕ) (hlo : 3751 ≤ n) (hN : n ≤ 3900) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  rcases Nat.lt_or_ge n 3776 with h3776 | h3776
  · exact block_3751_3775 n hlo (Nat.lt_succ_iff.mp h3776)
  rcases Nat.lt_or_ge n 3801 with h3801 | h3801
  · exact block_3776_3800 n h3776 (Nat.lt_succ_iff.mp h3801)
  rcases Nat.lt_or_ge n 3826 with h3826 | h3826
  · exact block_3801_3825 n h3801 (Nat.lt_succ_iff.mp h3826)
  rcases Nat.lt_or_ge n 3851 with h3851 | h3851
  · exact block_3826_3850 n h3826 (Nat.lt_succ_iff.mp h3851)
  rcases Nat.lt_or_ge n 3876 with h3876 | h3876
  · exact block_3851_3875 n h3851 (Nat.lt_succ_iff.mp h3876)
  exact block_3876_3900 n h3876 hN

def H1 : Prop := ∀ n : ℕ, 3750 < n → n ≤ 3900 → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

def H2 : Prop := ∀ n : ℕ, 3900 < n → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3751 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3900
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
