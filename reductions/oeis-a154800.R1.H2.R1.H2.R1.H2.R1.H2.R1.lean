import OMAReductions.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154800.R1.H2.R1.H2.R1.H2.R1 at k = 784 (cases in [635, 784]). -/

namespace OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_635 (hp : ¬ (3809).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 635 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 632, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (hp : ¬ (3815).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 636 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨13, 623, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (hp : ¬ (3821).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 637 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 3821) hp
private theorem exists_638 (hp : ¬ (3827).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 638 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (hp : ¬ (3833).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 639 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 3833) hp
private theorem exists_640 (hp : ¬ (3839).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 640 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (hp : ¬ (3845).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 641 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨13, 628, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hp : ¬ (3851).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 642 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 3851) hp
private theorem exists_643 (hp : ¬ (3857).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 643 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 642, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hp : ¬ (3863).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 644 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 3863) hp
private theorem exists_645 (hp : ¬ (3869).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 645 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 642, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (hp : ¬ (3875).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 646 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 641, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (hp : ¬ (3881).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 647 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 3881) hp
private theorem exists_648 (hp : ¬ (3887).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 648 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 646, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (hp : ¬ (3893).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 649 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 648, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (hp : ¬ (3899).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 650 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 648, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (hp : ¬ (3905).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 651 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 648, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (hp : ¬ (3911).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 652 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 3911) hp
private theorem exists_653 (hp : ¬ (3917).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 653 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 3917) hp
private theorem exists_654 (hp : ¬ (3923).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 654 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 3923) hp
private theorem exists_655 (hp : ¬ (3929).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 655 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 3929) hp
private theorem exists_656 (hp : ¬ (3935).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 656 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 655, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (hp : ¬ (3941).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 657 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 655, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (hp : ¬ (3947).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 658 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 3947) hp
private theorem exists_659 (hp : ¬ (3953).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 659 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hp : ¬ (3959).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 660 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (hp : ¬ (3965).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 661 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 655, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (hp : ¬ (3971).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 662 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 661, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (hp : ¬ (3977).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 663 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 661, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (hp : ¬ (3983).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 664 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 661, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (hp : ¬ (3989).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 665 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 3989) hp
private theorem exists_666 (hp : ¬ (3995).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 666 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 661, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (hp : ¬ (4001).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 667 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4001) hp
private theorem exists_668 (hp : ¬ (4007).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 668 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4007) hp
private theorem exists_669 (hp : ¬ (4013).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 669 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4013) hp
private theorem exists_670 (hp : ¬ (4019).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 670 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4019) hp
private theorem exists_671 (hp : ¬ (4025).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 671 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 670, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (hp : ¬ (4031).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 672 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 671, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (hp : ¬ (4037).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 673 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 671, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hp : ¬ (4043).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 674 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 671, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (hp : ¬ (4049).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 675 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4049) hp
private theorem exists_676 (hp : ¬ (4055).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 676 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 675, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (hp : ¬ (4061).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 677 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 676, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hp : ¬ (4067).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 678 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 676, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (hp : ¬ (4073).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 679 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4073) hp
private theorem exists_680 (hp : ¬ (4079).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 680 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4079) hp
private theorem exists_681 (hp : ¬ (4085).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 681 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 676, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (hp : ¬ (4091).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 682 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4091) hp
private theorem exists_683 (hp : ¬ (4097).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 683 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 682, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hp : ¬ (4103).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 684 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 683, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (hp : ¬ (4109).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 685 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 683, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (hp : ¬ (4115).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 686 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 685, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (hp : ¬ (4121).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 687 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 685, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (hp : ¬ (4127).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 688 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4127) hp
private theorem exists_689 (hp : ¬ (4133).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 689 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4133) hp
private theorem exists_690 (hp : ¬ (4139).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 690 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4139) hp
private theorem exists_691 (hp : ¬ (4145).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 691 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 688, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (hp : ¬ (4151).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 692 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 685, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (hp : ¬ (4157).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 693 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4157) hp
private theorem exists_694 (hp : ¬ (4163).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 694 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 693, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (hp : ¬ (4169).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 695 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 693, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (hp : ¬ (4175).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 696 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 693, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (hp : ¬ (4181).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 697 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 696, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (hp : ¬ (4187).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 698 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 696, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (hp : ¬ (4193).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 699 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 696, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (hp : ¬ (4199).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 700 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 693, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (hp : ¬ (4205).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 701 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 700, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hp : ¬ (4211).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 702 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4211) hp
private theorem exists_703 (hp : ¬ (4217).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 703 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4217) hp
private theorem exists_704 (hp : ¬ (4223).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 704 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 703, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (hp : ¬ (4229).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 705 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4229) hp
private theorem exists_706 (hp : ¬ (4235).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 706 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 705, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (hp : ¬ (4241).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 707 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4241) hp
private theorem exists_708 (hp : ¬ (4247).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 708 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 707, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (hp : ¬ (4253).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 709 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4253) hp
private theorem exists_710 (hp : ¬ (4259).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 710 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4259) hp
private theorem exists_711 (hp : ¬ (4265).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 711 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 710, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (hp : ¬ (4271).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 712 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4271) hp
private theorem exists_713 (hp : ¬ (4277).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 713 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 712, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (hp : ¬ (4283).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 714 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4283) hp
private theorem exists_715 (hp : ¬ (4289).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 715 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4289) hp
private theorem exists_716 (hp : ¬ (4295).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 716 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 710, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (hp : ¬ (4301).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 717 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 716, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (hp : ¬ (4307).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 718 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 716, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (hp : ¬ (4313).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 719 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 716, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hp : ¬ (4319).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 720 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 710, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 (hp : ¬ (4325).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 721 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 716, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (hp : ¬ (4331).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 722 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 721, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (hp : ¬ (4337).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 723 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4337) hp
private theorem exists_724 (hp : ¬ (4343).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 724 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (hp : ¬ (4349).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 725 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4349) hp
private theorem exists_726 (hp : ¬ (4355).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 726 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (hp : ¬ (4361).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 727 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 726, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (hp : ¬ (4367).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 728 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 727, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (hp : ¬ (4373).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 729 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4373) hp
private theorem exists_730 (hp : ¬ (4379).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 730 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 727, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (hp : ¬ (4385).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 731 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 726, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (hp : ¬ (4391).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 732 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4391) hp
private theorem exists_733 (hp : ¬ (4397).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 733 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4397) hp
private theorem exists_734 (hp : ¬ (4403).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 734 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 727, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (hp : ¬ (4409).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 735 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4409) hp
private theorem exists_736 (hp : ¬ (4415).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 736 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 726, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (hp : ¬ (4421).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 737 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4421) hp
private theorem exists_738 (hp : ¬ (4427).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 738 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 737, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (hp : ¬ (4433).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 739 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 737, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (hp : ¬ (4439).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 740 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 737, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (hp : ¬ (4445).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 741 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 740, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (hp : ¬ (4451).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 742 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4451) hp
private theorem exists_743 (hp : ¬ (4457).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 743 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4457) hp
private theorem exists_744 (hp : ¬ (4463).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 744 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4463) hp
private theorem exists_745 (hp : ¬ (4469).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 745 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 740, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (hp : ¬ (4475).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 746 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (hp : ¬ (4481).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 747 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4481) hp
private theorem exists_748 (hp : ¬ (4487).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 748 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 747, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (hp : ¬ (4493).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 749 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4493) hp
private theorem exists_750 (hp : ¬ (4499).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 750 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 747, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 (hp : ¬ (4505).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 751 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (hp : ¬ (4511).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 752 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 751, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 (hp : ¬ (4517).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 753 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4517) hp
private theorem exists_754 (hp : ¬ (4523).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 754 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4523) hp
private theorem exists_755 (hp : ¬ (4529).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 755 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (hp : ¬ (4535).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 756 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (hp : ¬ (4541).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 757 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 752, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (hp : ¬ (4547).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 758 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4547) hp
private theorem exists_759 (hp : ¬ (4553).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 759 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 758, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (hp : ¬ (4559).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 760 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 758, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (hp : ¬ (4565).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 761 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 760, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hp : ¬ (4571).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 762 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 761, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (hp : ¬ (4577).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 763 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 761, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (hp : ¬ (4583).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 764 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4583) hp
private theorem exists_765 (hp : ¬ (4589).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 765 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 760, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (hp : ¬ (4595).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 766 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 765, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (hp : ¬ (4601).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 767 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 766, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (hp : ¬ (4607).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 768 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 767, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (hp : ¬ (4613).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 769 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 767, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (hp : ¬ (4619).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 770 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 767, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (hp : ¬ (4625).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 771 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 770, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (hp : ¬ (4631).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 772 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 770, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (hp : ¬ (4637).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 773 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4637) hp
private theorem exists_774 (hp : ¬ (4643).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 774 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4643) hp
private theorem exists_775 (hp : ¬ (4649).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 775 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4649) hp
private theorem exists_776 (hp : ¬ (4655).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 776 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 775, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (hp : ¬ (4661).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 777 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 776, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (hp : ¬ (4667).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 778 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (hp : ¬ (4673).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 779 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4673) hp
private theorem exists_780 (hp : ¬ (4679).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 780 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4679) hp
private theorem exists_781 (hp : ¬ (4685).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 781 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 776, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (hp : ¬ (4691).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 782 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4691) hp
private theorem exists_783 (hp : ¬ (4697).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 783 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 (hp : ¬ (4703).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 784 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4703) hp

private theorem block_635_659 (k : ℕ) (hlo : 635 ≤ k) (hhi : k ≤ 659) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
private theorem block_660_684 (k : ℕ) (hlo : 660 ≤ k) (hhi : k ≤ 684) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
private theorem block_685_709 (k : ℕ) (hlo : 685 ≤ k) (hhi : k ≤ 709) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
private theorem block_710_734 (k : ℕ) (hlo : 710 ≤ k) (hhi : k ≤ 734) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
private theorem block_735_759 (k : ℕ) (hlo : 735 ≤ k) (hhi : k ≤ 759) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
  · exact exists_759 h0
private theorem block_760_784 (k : ℕ) (hlo : 760 ≤ k) (hhi : k ≤ 784) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0
  · exact exists_763 h0
  · exact exists_764 h0
  · exact exists_765 h0
  · exact exists_766 h0
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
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

private theorem of_range (k : ℕ) (hlo : 635 ≤ k) (hN : k ≤ 784) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  rcases Nat.lt_or_ge k 660 with h660 | h660
  · exact block_635_659 k hlo (Nat.lt_succ_iff.mp h660) h0
  rcases Nat.lt_or_ge k 685 with h685 | h685
  · exact block_660_684 k h660 (Nat.lt_succ_iff.mp h685) h0
  rcases Nat.lt_or_ge k 710 with h710 | h710
  · exact block_685_709 k h685 (Nat.lt_succ_iff.mp h710) h0
  rcases Nat.lt_or_ge k 735 with h735 | h735
  · exact block_710_734 k h710 (Nat.lt_succ_iff.mp h735) h0
  rcases Nat.lt_or_ge k 760 with h760 | h760
  · exact block_735_759 k h735 (Nat.lt_succ_iff.mp h760) h0
  exact block_760_784 k h760 hN h0

def H1 : Prop := ∀ k : ℕ, 634 < k → k ≤ 784 → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

def H2 : Prop := ∀ k : ℕ, 784 < k → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 635 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 784
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1
