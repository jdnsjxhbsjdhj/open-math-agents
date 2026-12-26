import OMAReductions.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a182481.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 3750 (cases in [3601, 3750]). -/

namespace OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3601 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3601 - 1) ∧ Nat.Prime (6 * k * 3601 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3602 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3602 - 1) ∧ Nat.Prime (6 * k * 3602 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3603 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3603 - 1) ∧ Nat.Prime (6 * k * 3603 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3604 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3604 - 1) ∧ Nat.Prime (6 * k * 3604 + 1) :=
  ⟨107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3605 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3605 - 1) ∧ Nat.Prime (6 * k * 3605 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3606 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3606 - 1) ∧ Nat.Prime (6 * k * 3606 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3607 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3607 - 1) ∧ Nat.Prime (6 * k * 3607 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3608 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3608 - 1) ∧ Nat.Prime (6 * k * 3608 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3609 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3609 - 1) ∧ Nat.Prime (6 * k * 3609 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3610 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3610 - 1) ∧ Nat.Prime (6 * k * 3610 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3611 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3611 - 1) ∧ Nat.Prime (6 * k * 3611 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3612 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3612 - 1) ∧ Nat.Prime (6 * k * 3612 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3613 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3613 - 1) ∧ Nat.Prime (6 * k * 3613 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3614 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3614 - 1) ∧ Nat.Prime (6 * k * 3614 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3615 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3615 - 1) ∧ Nat.Prime (6 * k * 3615 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3616 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3616 - 1) ∧ Nat.Prime (6 * k * 3616 + 1) :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3617 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3617 - 1) ∧ Nat.Prime (6 * k * 3617 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3618 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3618 - 1) ∧ Nat.Prime (6 * k * 3618 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3619 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3619 - 1) ∧ Nat.Prime (6 * k * 3619 + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3620 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3620 - 1) ∧ Nat.Prime (6 * k * 3620 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3621 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3621 - 1) ∧ Nat.Prime (6 * k * 3621 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3622 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3622 - 1) ∧ Nat.Prime (6 * k * 3622 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3623 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3623 - 1) ∧ Nat.Prime (6 * k * 3623 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3624 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3624 - 1) ∧ Nat.Prime (6 * k * 3624 + 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3625 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3625 - 1) ∧ Nat.Prime (6 * k * 3625 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3626 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3626 - 1) ∧ Nat.Prime (6 * k * 3626 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3627 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3627 - 1) ∧ Nat.Prime (6 * k * 3627 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3628 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3628 - 1) ∧ Nat.Prime (6 * k * 3628 + 1) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3629 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3629 - 1) ∧ Nat.Prime (6 * k * 3629 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3630 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3630 - 1) ∧ Nat.Prime (6 * k * 3630 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3631 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3631 - 1) ∧ Nat.Prime (6 * k * 3631 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3632 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3632 - 1) ∧ Nat.Prime (6 * k * 3632 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3633 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3633 - 1) ∧ Nat.Prime (6 * k * 3633 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3634 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3634 - 1) ∧ Nat.Prime (6 * k * 3634 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3635 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3635 - 1) ∧ Nat.Prime (6 * k * 3635 + 1) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3636 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3636 - 1) ∧ Nat.Prime (6 * k * 3636 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3637 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3637 - 1) ∧ Nat.Prime (6 * k * 3637 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3638 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3638 - 1) ∧ Nat.Prime (6 * k * 3638 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3639 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3639 - 1) ∧ Nat.Prime (6 * k * 3639 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3640 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3640 - 1) ∧ Nat.Prime (6 * k * 3640 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3641 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3641 - 1) ∧ Nat.Prime (6 * k * 3641 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3642 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3642 - 1) ∧ Nat.Prime (6 * k * 3642 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3643 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3643 - 1) ∧ Nat.Prime (6 * k * 3643 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3644 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3644 - 1) ∧ Nat.Prime (6 * k * 3644 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3645 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3645 - 1) ∧ Nat.Prime (6 * k * 3645 + 1) :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3646 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3646 - 1) ∧ Nat.Prime (6 * k * 3646 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3647 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3647 - 1) ∧ Nat.Prime (6 * k * 3647 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3648 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3648 - 1) ∧ Nat.Prime (6 * k * 3648 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3649 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3649 - 1) ∧ Nat.Prime (6 * k * 3649 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3650 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3650 - 1) ∧ Nat.Prime (6 * k * 3650 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3651 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3651 - 1) ∧ Nat.Prime (6 * k * 3651 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3652 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3652 - 1) ∧ Nat.Prime (6 * k * 3652 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3653 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3653 - 1) ∧ Nat.Prime (6 * k * 3653 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3654 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3654 - 1) ∧ Nat.Prime (6 * k * 3654 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3655 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3655 - 1) ∧ Nat.Prime (6 * k * 3655 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3656 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3656 - 1) ∧ Nat.Prime (6 * k * 3656 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3657 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3657 - 1) ∧ Nat.Prime (6 * k * 3657 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3658 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3658 - 1) ∧ Nat.Prime (6 * k * 3658 + 1) :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3659 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3659 - 1) ∧ Nat.Prime (6 * k * 3659 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3660 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3660 - 1) ∧ Nat.Prime (6 * k * 3660 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3661 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3661 - 1) ∧ Nat.Prime (6 * k * 3661 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3662 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3662 - 1) ∧ Nat.Prime (6 * k * 3662 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3663 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3663 - 1) ∧ Nat.Prime (6 * k * 3663 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3664 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3664 - 1) ∧ Nat.Prime (6 * k * 3664 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3665 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3665 - 1) ∧ Nat.Prime (6 * k * 3665 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3666 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3666 - 1) ∧ Nat.Prime (6 * k * 3666 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3667 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3667 - 1) ∧ Nat.Prime (6 * k * 3667 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3668 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3668 - 1) ∧ Nat.Prime (6 * k * 3668 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3669 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3669 - 1) ∧ Nat.Prime (6 * k * 3669 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3670 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3670 - 1) ∧ Nat.Prime (6 * k * 3670 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3671 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3671 - 1) ∧ Nat.Prime (6 * k * 3671 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3672 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3672 - 1) ∧ Nat.Prime (6 * k * 3672 + 1) :=
  ⟨84, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3673 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3673 - 1) ∧ Nat.Prime (6 * k * 3673 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3674 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3674 - 1) ∧ Nat.Prime (6 * k * 3674 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3675 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3675 - 1) ∧ Nat.Prime (6 * k * 3675 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3676 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3676 - 1) ∧ Nat.Prime (6 * k * 3676 + 1) :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3677 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3677 - 1) ∧ Nat.Prime (6 * k * 3677 + 1) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3678 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3678 - 1) ∧ Nat.Prime (6 * k * 3678 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3679 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3679 - 1) ∧ Nat.Prime (6 * k * 3679 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3680 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3680 - 1) ∧ Nat.Prime (6 * k * 3680 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3681 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3681 - 1) ∧ Nat.Prime (6 * k * 3681 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3682 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3682 - 1) ∧ Nat.Prime (6 * k * 3682 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3683 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3683 - 1) ∧ Nat.Prime (6 * k * 3683 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3684 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3684 - 1) ∧ Nat.Prime (6 * k * 3684 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3685 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3685 - 1) ∧ Nat.Prime (6 * k * 3685 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3686 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3686 - 1) ∧ Nat.Prime (6 * k * 3686 + 1) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3687 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3687 - 1) ∧ Nat.Prime (6 * k * 3687 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3688 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3688 - 1) ∧ Nat.Prime (6 * k * 3688 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3689 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3689 - 1) ∧ Nat.Prime (6 * k * 3689 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3690 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3690 - 1) ∧ Nat.Prime (6 * k * 3690 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3691 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3691 - 1) ∧ Nat.Prime (6 * k * 3691 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3692 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3692 - 1) ∧ Nat.Prime (6 * k * 3692 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3693 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3693 - 1) ∧ Nat.Prime (6 * k * 3693 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3694 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3694 - 1) ∧ Nat.Prime (6 * k * 3694 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3695 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3695 - 1) ∧ Nat.Prime (6 * k * 3695 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3696 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3696 - 1) ∧ Nat.Prime (6 * k * 3696 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3697 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3697 - 1) ∧ Nat.Prime (6 * k * 3697 + 1) :=
  ⟨54, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3698 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3698 - 1) ∧ Nat.Prime (6 * k * 3698 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3699 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3699 - 1) ∧ Nat.Prime (6 * k * 3699 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3700 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3700 - 1) ∧ Nat.Prime (6 * k * 3700 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3701 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3701 - 1) ∧ Nat.Prime (6 * k * 3701 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3702 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3702 - 1) ∧ Nat.Prime (6 * k * 3702 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3703 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3703 - 1) ∧ Nat.Prime (6 * k * 3703 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3704 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3704 - 1) ∧ Nat.Prime (6 * k * 3704 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3705 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3705 - 1) ∧ Nat.Prime (6 * k * 3705 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3706 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3706 - 1) ∧ Nat.Prime (6 * k * 3706 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3707 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3707 - 1) ∧ Nat.Prime (6 * k * 3707 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3708 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3708 - 1) ∧ Nat.Prime (6 * k * 3708 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3709 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3709 - 1) ∧ Nat.Prime (6 * k * 3709 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3710 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3710 - 1) ∧ Nat.Prime (6 * k * 3710 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3711 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3711 - 1) ∧ Nat.Prime (6 * k * 3711 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3712 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3712 - 1) ∧ Nat.Prime (6 * k * 3712 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3713 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3713 - 1) ∧ Nat.Prime (6 * k * 3713 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3714 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3714 - 1) ∧ Nat.Prime (6 * k * 3714 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3715 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3715 - 1) ∧ Nat.Prime (6 * k * 3715 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3716 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3716 - 1) ∧ Nat.Prime (6 * k * 3716 + 1) :=
  ⟨68, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3717 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3717 - 1) ∧ Nat.Prime (6 * k * 3717 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3718 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3718 - 1) ∧ Nat.Prime (6 * k * 3718 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3719 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3719 - 1) ∧ Nat.Prime (6 * k * 3719 + 1) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3720 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3720 - 1) ∧ Nat.Prime (6 * k * 3720 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3721 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3721 - 1) ∧ Nat.Prime (6 * k * 3721 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3722 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3722 - 1) ∧ Nat.Prime (6 * k * 3722 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3723 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3723 - 1) ∧ Nat.Prime (6 * k * 3723 + 1) :=
  ⟨46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3724 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3724 - 1) ∧ Nat.Prime (6 * k * 3724 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3725 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3725 - 1) ∧ Nat.Prime (6 * k * 3725 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3726 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3726 - 1) ∧ Nat.Prime (6 * k * 3726 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3727 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3727 - 1) ∧ Nat.Prime (6 * k * 3727 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3728 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3728 - 1) ∧ Nat.Prime (6 * k * 3728 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3729 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3729 - 1) ∧ Nat.Prime (6 * k * 3729 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3730 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3730 - 1) ∧ Nat.Prime (6 * k * 3730 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3731 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3731 - 1) ∧ Nat.Prime (6 * k * 3731 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3732 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3732 - 1) ∧ Nat.Prime (6 * k * 3732 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3733 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3733 - 1) ∧ Nat.Prime (6 * k * 3733 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3734 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3734 - 1) ∧ Nat.Prime (6 * k * 3734 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3735 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3735 - 1) ∧ Nat.Prime (6 * k * 3735 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3736 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3736 - 1) ∧ Nat.Prime (6 * k * 3736 + 1) :=
  ⟨58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3737 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3737 - 1) ∧ Nat.Prime (6 * k * 3737 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3738 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3738 - 1) ∧ Nat.Prime (6 * k * 3738 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3739 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3739 - 1) ∧ Nat.Prime (6 * k * 3739 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3740 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3740 - 1) ∧ Nat.Prime (6 * k * 3740 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3741 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3741 - 1) ∧ Nat.Prime (6 * k * 3741 + 1) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3742 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3742 - 1) ∧ Nat.Prime (6 * k * 3742 + 1) :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3743 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3743 - 1) ∧ Nat.Prime (6 * k * 3743 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3744 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3744 - 1) ∧ Nat.Prime (6 * k * 3744 + 1) :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3745 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3745 - 1) ∧ Nat.Prime (6 * k * 3745 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3746 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3746 - 1) ∧ Nat.Prime (6 * k * 3746 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3747 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3747 - 1) ∧ Nat.Prime (6 * k * 3747 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3748 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3748 - 1) ∧ Nat.Prime (6 * k * 3748 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3749 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3749 - 1) ∧ Nat.Prime (6 * k * 3749 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3750 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3750 - 1) ∧ Nat.Prime (6 * k * 3750 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩

private theorem block_3601_3625 (n : ℕ) (hlo : 3601 ≤ n) (hhi : n ≤ 3625) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3601
  · exact exists_3602
  · exact exists_3603
  · exact exists_3604
  · exact exists_3605
  · exact exists_3606
  · exact exists_3607
  · exact exists_3608
  · exact exists_3609
  · exact exists_3610
  · exact exists_3611
  · exact exists_3612
  · exact exists_3613
  · exact exists_3614
  · exact exists_3615
  · exact exists_3616
  · exact exists_3617
  · exact exists_3618
  · exact exists_3619
  · exact exists_3620
  · exact exists_3621
  · exact exists_3622
  · exact exists_3623
  · exact exists_3624
  · exact exists_3625
private theorem block_3626_3650 (n : ℕ) (hlo : 3626 ≤ n) (hhi : n ≤ 3650) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3626
  · exact exists_3627
  · exact exists_3628
  · exact exists_3629
  · exact exists_3630
  · exact exists_3631
  · exact exists_3632
  · exact exists_3633
  · exact exists_3634
  · exact exists_3635
  · exact exists_3636
  · exact exists_3637
  · exact exists_3638
  · exact exists_3639
  · exact exists_3640
  · exact exists_3641
  · exact exists_3642
  · exact exists_3643
  · exact exists_3644
  · exact exists_3645
  · exact exists_3646
  · exact exists_3647
  · exact exists_3648
  · exact exists_3649
  · exact exists_3650
private theorem block_3651_3675 (n : ℕ) (hlo : 3651 ≤ n) (hhi : n ≤ 3675) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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

private theorem of_range (n : ℕ) (hlo : 3601 ≤ n) (hN : n ≤ 3750) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  rcases Nat.lt_or_ge n 3626 with h3626 | h3626
  · exact block_3601_3625 n hlo (Nat.lt_succ_iff.mp h3626)
  rcases Nat.lt_or_ge n 3651 with h3651 | h3651
  · exact block_3626_3650 n h3626 (Nat.lt_succ_iff.mp h3651)
  rcases Nat.lt_or_ge n 3676 with h3676 | h3676
  · exact block_3651_3675 n h3651 (Nat.lt_succ_iff.mp h3676)
  rcases Nat.lt_or_ge n 3701 with h3701 | h3701
  · exact block_3676_3700 n h3676 (Nat.lt_succ_iff.mp h3701)
  rcases Nat.lt_or_ge n 3726 with h3726 | h3726
  · exact block_3701_3725 n h3701 (Nat.lt_succ_iff.mp h3726)
  exact block_3726_3750 n h3726 hN

def H1 : Prop := ∀ n : ℕ, 3600 < n → n ≤ 3750 → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

def H2 : Prop := ∀ n : ℕ, 3750 < n → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
