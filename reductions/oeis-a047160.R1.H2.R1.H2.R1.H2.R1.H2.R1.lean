import OMAReductions.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a047160.R1.H2.R1.H2.R1.H2.R1 at n = 3800 (cases in [3651, 3800]). -/

namespace OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3651 : ∃ m : ℕ, m ≤ 3651 ∧ (3651 - m).Prime ∧ (3651 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3652 : ∃ m : ℕ, m ≤ 3652 ∧ (3652 - m).Prime ∧ (3652 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3653 : ∃ m : ℕ, m ≤ 3653 ∧ (3653 - m).Prime ∧ (3653 + m).Prime :=
  ⟨114, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3654 : ∃ m : ℕ, m ≤ 3654 ∧ (3654 - m).Prime ∧ (3654 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3655 : ∃ m : ℕ, m ≤ 3655 ∧ (3655 - m).Prime ∧ (3655 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3656 : ∃ m : ℕ, m ≤ 3656 ∧ (3656 - m).Prime ∧ (3656 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3657 : ∃ m : ℕ, m ≤ 3657 ∧ (3657 - m).Prime ∧ (3657 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3658 : ∃ m : ℕ, m ≤ 3658 ∧ (3658 - m).Prime ∧ (3658 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3659 : ∃ m : ℕ, m ≤ 3659 ∧ (3659 - m).Prime ∧ (3659 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3660 : ∃ m : ℕ, m ≤ 3660 ∧ (3660 - m).Prime ∧ (3660 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3661 : ∃ m : ℕ, m ≤ 3661 ∧ (3661 - m).Prime ∧ (3661 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3662 : ∃ m : ℕ, m ≤ 3662 ∧ (3662 - m).Prime ∧ (3662 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3663 : ∃ m : ℕ, m ≤ 3663 ∧ (3663 - m).Prime ∧ (3663 + m).Prime :=
  ⟨46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3664 : ∃ m : ℕ, m ≤ 3664 ∧ (3664 - m).Prime ∧ (3664 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3665 : ∃ m : ℕ, m ≤ 3665 ∧ (3665 - m).Prime ∧ (3665 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3666 : ∃ m : ℕ, m ≤ 3666 ∧ (3666 - m).Prime ∧ (3666 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3667 : ∃ m : ℕ, m ≤ 3667 ∧ (3667 - m).Prime ∧ (3667 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3668 : ∃ m : ℕ, m ≤ 3668 ∧ (3668 - m).Prime ∧ (3668 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3669 : ∃ m : ℕ, m ≤ 3669 ∧ (3669 - m).Prime ∧ (3669 + m).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3670 : ∃ m : ℕ, m ≤ 3670 ∧ (3670 - m).Prime ∧ (3670 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3671 : ∃ m : ℕ, m ≤ 3671 ∧ (3671 - m).Prime ∧ (3671 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3672 : ∃ m : ℕ, m ≤ 3672 ∧ (3672 - m).Prime ∧ (3672 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3673 : ∃ m : ℕ, m ≤ 3673 ∧ (3673 - m).Prime ∧ (3673 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3674 : ∃ m : ℕ, m ≤ 3674 ∧ (3674 - m).Prime ∧ (3674 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3675 : ∃ m : ℕ, m ≤ 3675 ∧ (3675 - m).Prime ∧ (3675 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3676 : ∃ m : ℕ, m ≤ 3676 ∧ (3676 - m).Prime ∧ (3676 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3677 : ∃ m : ℕ, m ≤ 3677 ∧ (3677 - m).Prime ∧ (3677 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3678 : ∃ m : ℕ, m ≤ 3678 ∧ (3678 - m).Prime ∧ (3678 + m).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3679 : ∃ m : ℕ, m ≤ 3679 ∧ (3679 - m).Prime ∧ (3679 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3680 : ∃ m : ℕ, m ≤ 3680 ∧ (3680 - m).Prime ∧ (3680 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3681 : ∃ m : ℕ, m ≤ 3681 ∧ (3681 - m).Prime ∧ (3681 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3682 : ∃ m : ℕ, m ≤ 3682 ∧ (3682 - m).Prime ∧ (3682 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3683 : ∃ m : ℕ, m ≤ 3683 ∧ (3683 - m).Prime ∧ (3683 + m).Prime :=
  ⟨150, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3684 : ∃ m : ℕ, m ≤ 3684 ∧ (3684 - m).Prime ∧ (3684 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3685 : ∃ m : ℕ, m ≤ 3685 ∧ (3685 - m).Prime ∧ (3685 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3686 : ∃ m : ℕ, m ≤ 3686 ∧ (3686 - m).Prime ∧ (3686 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3687 : ∃ m : ℕ, m ≤ 3687 ∧ (3687 - m).Prime ∧ (3687 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3688 : ∃ m : ℕ, m ≤ 3688 ∧ (3688 - m).Prime ∧ (3688 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3689 : ∃ m : ℕ, m ≤ 3689 ∧ (3689 - m).Prime ∧ (3689 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3690 : ∃ m : ℕ, m ≤ 3690 ∧ (3690 - m).Prime ∧ (3690 + m).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3691 : ∃ m : ℕ, m ≤ 3691 ∧ (3691 - m).Prime ∧ (3691 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3692 : ∃ m : ℕ, m ≤ 3692 ∧ (3692 - m).Prime ∧ (3692 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3693 : ∃ m : ℕ, m ≤ 3693 ∧ (3693 - m).Prime ∧ (3693 + m).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3694 : ∃ m : ℕ, m ≤ 3694 ∧ (3694 - m).Prime ∧ (3694 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3695 : ∃ m : ℕ, m ≤ 3695 ∧ (3695 - m).Prime ∧ (3695 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3696 : ∃ m : ℕ, m ≤ 3696 ∧ (3696 - m).Prime ∧ (3696 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3697 : ∃ m : ℕ, m ≤ 3697 ∧ (3697 - m).Prime ∧ (3697 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3698 : ∃ m : ℕ, m ≤ 3698 ∧ (3698 - m).Prime ∧ (3698 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3699 : ∃ m : ℕ, m ≤ 3699 ∧ (3699 - m).Prime ∧ (3699 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3700 : ∃ m : ℕ, m ≤ 3700 ∧ (3700 - m).Prime ∧ (3700 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3701 : ∃ m : ℕ, m ≤ 3701 ∧ (3701 - m).Prime ∧ (3701 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3702 : ∃ m : ℕ, m ≤ 3702 ∧ (3702 - m).Prime ∧ (3702 + m).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3703 : ∃ m : ℕ, m ≤ 3703 ∧ (3703 - m).Prime ∧ (3703 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3704 : ∃ m : ℕ, m ≤ 3704 ∧ (3704 - m).Prime ∧ (3704 + m).Prime :=
  ⟨147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3705 : ∃ m : ℕ, m ≤ 3705 ∧ (3705 - m).Prime ∧ (3705 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3706 : ∃ m : ℕ, m ≤ 3706 ∧ (3706 - m).Prime ∧ (3706 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3707 : ∃ m : ℕ, m ≤ 3707 ∧ (3707 - m).Prime ∧ (3707 + m).Prime :=
  ⟨90, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3708 : ∃ m : ℕ, m ≤ 3708 ∧ (3708 - m).Prime ∧ (3708 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3709 : ∃ m : ℕ, m ≤ 3709 ∧ (3709 - m).Prime ∧ (3709 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3710 : ∃ m : ℕ, m ≤ 3710 ∧ (3710 - m).Prime ∧ (3710 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3711 : ∃ m : ℕ, m ≤ 3711 ∧ (3711 - m).Prime ∧ (3711 + m).Prime :=
  ⟨68, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3712 : ∃ m : ℕ, m ≤ 3712 ∧ (3712 - m).Prime ∧ (3712 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3713 : ∃ m : ℕ, m ≤ 3713 ∧ (3713 - m).Prime ∧ (3713 + m).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3714 : ∃ m : ℕ, m ≤ 3714 ∧ (3714 - m).Prime ∧ (3714 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3715 : ∃ m : ℕ, m ≤ 3715 ∧ (3715 - m).Prime ∧ (3715 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3716 : ∃ m : ℕ, m ≤ 3716 ∧ (3716 - m).Prime ∧ (3716 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3717 : ∃ m : ℕ, m ≤ 3717 ∧ (3717 - m).Prime ∧ (3717 + m).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3718 : ∃ m : ℕ, m ≤ 3718 ∧ (3718 - m).Prime ∧ (3718 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3719 : ∃ m : ℕ, m ≤ 3719 ∧ (3719 - m).Prime ∧ (3719 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3720 : ∃ m : ℕ, m ≤ 3720 ∧ (3720 - m).Prime ∧ (3720 + m).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3721 : ∃ m : ℕ, m ≤ 3721 ∧ (3721 - m).Prime ∧ (3721 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3722 : ∃ m : ℕ, m ≤ 3722 ∧ (3722 - m).Prime ∧ (3722 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3723 : ∃ m : ℕ, m ≤ 3723 ∧ (3723 - m).Prime ∧ (3723 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3724 : ∃ m : ℕ, m ≤ 3724 ∧ (3724 - m).Prime ∧ (3724 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3725 : ∃ m : ℕ, m ≤ 3725 ∧ (3725 - m).Prime ∧ (3725 + m).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3726 : ∃ m : ℕ, m ≤ 3726 ∧ (3726 - m).Prime ∧ (3726 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3727 : ∃ m : ℕ, m ≤ 3727 ∧ (3727 - m).Prime ∧ (3727 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3728 : ∃ m : ℕ, m ≤ 3728 ∧ (3728 - m).Prime ∧ (3728 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3729 : ∃ m : ℕ, m ≤ 3729 ∧ (3729 - m).Prime ∧ (3729 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3730 : ∃ m : ℕ, m ≤ 3730 ∧ (3730 - m).Prime ∧ (3730 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3731 : ∃ m : ℕ, m ≤ 3731 ∧ (3731 - m).Prime ∧ (3731 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3732 : ∃ m : ℕ, m ≤ 3732 ∧ (3732 - m).Prime ∧ (3732 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3733 : ∃ m : ℕ, m ≤ 3733 ∧ (3733 - m).Prime ∧ (3733 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3734 : ∃ m : ℕ, m ≤ 3734 ∧ (3734 - m).Prime ∧ (3734 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3735 : ∃ m : ℕ, m ≤ 3735 ∧ (3735 - m).Prime ∧ (3735 + m).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3736 : ∃ m : ℕ, m ≤ 3736 ∧ (3736 - m).Prime ∧ (3736 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3737 : ∃ m : ℕ, m ≤ 3737 ∧ (3737 - m).Prime ∧ (3737 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3738 : ∃ m : ℕ, m ≤ 3738 ∧ (3738 - m).Prime ∧ (3738 + m).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3739 : ∃ m : ℕ, m ≤ 3739 ∧ (3739 - m).Prime ∧ (3739 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3740 : ∃ m : ℕ, m ≤ 3740 ∧ (3740 - m).Prime ∧ (3740 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3741 : ∃ m : ℕ, m ≤ 3741 ∧ (3741 - m).Prime ∧ (3741 + m).Prime :=
  ⟨82, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3742 : ∃ m : ℕ, m ≤ 3742 ∧ (3742 - m).Prime ∧ (3742 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3743 : ∃ m : ℕ, m ≤ 3743 ∧ (3743 - m).Prime ∧ (3743 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3744 : ∃ m : ℕ, m ≤ 3744 ∧ (3744 - m).Prime ∧ (3744 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3745 : ∃ m : ℕ, m ≤ 3745 ∧ (3745 - m).Prime ∧ (3745 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3746 : ∃ m : ℕ, m ≤ 3746 ∧ (3746 - m).Prime ∧ (3746 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3747 : ∃ m : ℕ, m ≤ 3747 ∧ (3747 - m).Prime ∧ (3747 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3748 : ∃ m : ℕ, m ≤ 3748 ∧ (3748 - m).Prime ∧ (3748 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3749 : ∃ m : ℕ, m ≤ 3749 ∧ (3749 - m).Prime ∧ (3749 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3750 : ∃ m : ℕ, m ≤ 3750 ∧ (3750 - m).Prime ∧ (3750 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3751 : ∃ m : ℕ, m ≤ 3751 ∧ (3751 - m).Prime ∧ (3751 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3752 : ∃ m : ℕ, m ≤ 3752 ∧ (3752 - m).Prime ∧ (3752 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3753 : ∃ m : ℕ, m ≤ 3753 ∧ (3753 - m).Prime ∧ (3753 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3754 : ∃ m : ℕ, m ≤ 3754 ∧ (3754 - m).Prime ∧ (3754 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3755 : ∃ m : ℕ, m ≤ 3755 ∧ (3755 - m).Prime ∧ (3755 + m).Prime :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3756 : ∃ m : ℕ, m ≤ 3756 ∧ (3756 - m).Prime ∧ (3756 + m).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3757 : ∃ m : ℕ, m ≤ 3757 ∧ (3757 - m).Prime ∧ (3757 + m).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3758 : ∃ m : ℕ, m ≤ 3758 ∧ (3758 - m).Prime ∧ (3758 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3759 : ∃ m : ℕ, m ≤ 3759 ∧ (3759 - m).Prime ∧ (3759 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3760 : ∃ m : ℕ, m ≤ 3760 ∧ (3760 - m).Prime ∧ (3760 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3761 : ∃ m : ℕ, m ≤ 3761 ∧ (3761 - m).Prime ∧ (3761 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3762 : ∃ m : ℕ, m ≤ 3762 ∧ (3762 - m).Prime ∧ (3762 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3763 : ∃ m : ℕ, m ≤ 3763 ∧ (3763 - m).Prime ∧ (3763 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3764 : ∃ m : ℕ, m ≤ 3764 ∧ (3764 - m).Prime ∧ (3764 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3765 : ∃ m : ℕ, m ≤ 3765 ∧ (3765 - m).Prime ∧ (3765 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3766 : ∃ m : ℕ, m ≤ 3766 ∧ (3766 - m).Prime ∧ (3766 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3767 : ∃ m : ℕ, m ≤ 3767 ∧ (3767 - m).Prime ∧ (3767 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3768 : ∃ m : ℕ, m ≤ 3768 ∧ (3768 - m).Prime ∧ (3768 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3769 : ∃ m : ℕ, m ≤ 3769 ∧ (3769 - m).Prime ∧ (3769 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3770 : ∃ m : ℕ, m ≤ 3770 ∧ (3770 - m).Prime ∧ (3770 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3771 : ∃ m : ℕ, m ≤ 3771 ∧ (3771 - m).Prime ∧ (3771 + m).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3772 : ∃ m : ℕ, m ≤ 3772 ∧ (3772 - m).Prime ∧ (3772 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3773 : ∃ m : ℕ, m ≤ 3773 ∧ (3773 - m).Prime ∧ (3773 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3774 : ∃ m : ℕ, m ≤ 3774 ∧ (3774 - m).Prime ∧ (3774 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3775 : ∃ m : ℕ, m ≤ 3775 ∧ (3775 - m).Prime ∧ (3775 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3776 : ∃ m : ℕ, m ≤ 3776 ∧ (3776 - m).Prime ∧ (3776 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3777 : ∃ m : ℕ, m ≤ 3777 ∧ (3777 - m).Prime ∧ (3777 + m).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3778 : ∃ m : ℕ, m ≤ 3778 ∧ (3778 - m).Prime ∧ (3778 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3779 : ∃ m : ℕ, m ≤ 3779 ∧ (3779 - m).Prime ∧ (3779 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3780 : ∃ m : ℕ, m ≤ 3780 ∧ (3780 - m).Prime ∧ (3780 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3781 : ∃ m : ℕ, m ≤ 3781 ∧ (3781 - m).Prime ∧ (3781 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3782 : ∃ m : ℕ, m ≤ 3782 ∧ (3782 - m).Prime ∧ (3782 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3783 : ∃ m : ℕ, m ≤ 3783 ∧ (3783 - m).Prime ∧ (3783 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3784 : ∃ m : ℕ, m ≤ 3784 ∧ (3784 - m).Prime ∧ (3784 + m).Prime :=
  ⟨93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3785 : ∃ m : ℕ, m ≤ 3785 ∧ (3785 - m).Prime ∧ (3785 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3786 : ∃ m : ℕ, m ≤ 3786 ∧ (3786 - m).Prime ∧ (3786 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3787 : ∃ m : ℕ, m ≤ 3787 ∧ (3787 - m).Prime ∧ (3787 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3788 : ∃ m : ℕ, m ≤ 3788 ∧ (3788 - m).Prime ∧ (3788 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3789 : ∃ m : ℕ, m ≤ 3789 ∧ (3789 - m).Prime ∧ (3789 + m).Prime :=
  ⟨62, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3790 : ∃ m : ℕ, m ≤ 3790 ∧ (3790 - m).Prime ∧ (3790 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3791 : ∃ m : ℕ, m ≤ 3791 ∧ (3791 - m).Prime ∧ (3791 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3792 : ∃ m : ℕ, m ≤ 3792 ∧ (3792 - m).Prime ∧ (3792 + m).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3793 : ∃ m : ℕ, m ≤ 3793 ∧ (3793 - m).Prime ∧ (3793 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3794 : ∃ m : ℕ, m ≤ 3794 ∧ (3794 - m).Prime ∧ (3794 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3795 : ∃ m : ℕ, m ≤ 3795 ∧ (3795 - m).Prime ∧ (3795 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3796 : ∃ m : ℕ, m ≤ 3796 ∧ (3796 - m).Prime ∧ (3796 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3797 : ∃ m : ℕ, m ≤ 3797 ∧ (3797 - m).Prime ∧ (3797 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3798 : ∃ m : ℕ, m ≤ 3798 ∧ (3798 - m).Prime ∧ (3798 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3799 : ∃ m : ℕ, m ≤ 3799 ∧ (3799 - m).Prime ∧ (3799 + m).Prime :=
  ⟨90, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3800 : ∃ m : ℕ, m ≤ 3800 ∧ (3800 - m).Prime ∧ (3800 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩

private theorem block_3651_3675 (n : ℕ) (hlo : 3651 ≤ n) (hhi : n ≤ 3675) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3651
  · exact exists_3652
  · exact exists_3653
  · exact exists_3654
  · exact exists_3655
  · exact exists_3656
  · exact exists_3657
  · exact exists_3658
  · exact exists_3659
  · exact exists_3660
  · exact exists_3661
  · exact exists_3662
  · exact exists_3663
  · exact exists_3664
  · exact exists_3665
  · exact exists_3666
  · exact exists_3667
  · exact exists_3668
  · exact exists_3669
  · exact exists_3670
  · exact exists_3671
  · exact exists_3672
  · exact exists_3673
  · exact exists_3674
  · exact exists_3675
private theorem block_3676_3700 (n : ℕ) (hlo : 3676 ≤ n) (hhi : n ≤ 3700) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3676
  · exact exists_3677
  · exact exists_3678
  · exact exists_3679
  · exact exists_3680
  · exact exists_3681
  · exact exists_3682
  · exact exists_3683
  · exact exists_3684
  · exact exists_3685
  · exact exists_3686
  · exact exists_3687
  · exact exists_3688
  · exact exists_3689
  · exact exists_3690
  · exact exists_3691
  · exact exists_3692
  · exact exists_3693
  · exact exists_3694
  · exact exists_3695
  · exact exists_3696
  · exact exists_3697
  · exact exists_3698
  · exact exists_3699
  · exact exists_3700
private theorem block_3701_3725 (n : ℕ) (hlo : 3701 ≤ n) (hhi : n ≤ 3725) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3701
  · exact exists_3702
  · exact exists_3703
  · exact exists_3704
  · exact exists_3705
  · exact exists_3706
  · exact exists_3707
  · exact exists_3708
  · exact exists_3709
  · exact exists_3710
  · exact exists_3711
  · exact exists_3712
  · exact exists_3713
  · exact exists_3714
  · exact exists_3715
  · exact exists_3716
  · exact exists_3717
  · exact exists_3718
  · exact exists_3719
  · exact exists_3720
  · exact exists_3721
  · exact exists_3722
  · exact exists_3723
  · exact exists_3724
  · exact exists_3725
private theorem block_3726_3750 (n : ℕ) (hlo : 3726 ≤ n) (hhi : n ≤ 3750) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3726
  · exact exists_3727
  · exact exists_3728
  · exact exists_3729
  · exact exists_3730
  · exact exists_3731
  · exact exists_3732
  · exact exists_3733
  · exact exists_3734
  · exact exists_3735
  · exact exists_3736
  · exact exists_3737
  · exact exists_3738
  · exact exists_3739
  · exact exists_3740
  · exact exists_3741
  · exact exists_3742
  · exact exists_3743
  · exact exists_3744
  · exact exists_3745
  · exact exists_3746
  · exact exists_3747
  · exact exists_3748
  · exact exists_3749
  · exact exists_3750
private theorem block_3751_3775 (n : ℕ) (hlo : 3751 ≤ n) (hhi : n ≤ 3775) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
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
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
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

private theorem of_range (n : ℕ) (hlo : 3651 ≤ n) (hN : n ≤ 3800) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  rcases Nat.lt_or_ge n 3676 with h3676 | h3676
  · exact block_3651_3675 n hlo (Nat.lt_succ_iff.mp h3676)
  rcases Nat.lt_or_ge n 3701 with h3701 | h3701
  · exact block_3676_3700 n h3676 (Nat.lt_succ_iff.mp h3701)
  rcases Nat.lt_or_ge n 3726 with h3726 | h3726
  · exact block_3701_3725 n h3701 (Nat.lt_succ_iff.mp h3726)
  rcases Nat.lt_or_ge n 3751 with h3751 | h3751
  · exact block_3726_3750 n h3726 (Nat.lt_succ_iff.mp h3751)
  rcases Nat.lt_or_ge n 3776 with h3776 | h3776
  · exact block_3751_3775 n h3751 (Nat.lt_succ_iff.mp h3776)
  exact block_3776_3800 n h3776 hN

def H1 : Prop := ∀ n : ℕ, 3650 < n → n ≤ 3800 → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

def H2 : Prop := ∀ n : ℕ, 3800 < n → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3651 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3800
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1
