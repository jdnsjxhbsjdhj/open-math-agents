import OMAReductions.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281659.R1.H1.R1.H2.R1.H2.R1.H2.R1 at core = 835 (cases in [686, 835]). -/

namespace OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281659

private theorem exists_686 (hp1 : Odd 686) (hp2 : Squarefree 686) (hp3 : (∀ first second : ℕ, 686 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 686) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_687 (hp1 : Odd 687) (hp2 : Squarefree 687) (hp3 : (∀ first second : ℕ, 687 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 687) x y z w :=
  by exact ⟨3, 7, 49, 17, ⟨269, by decide⟩, by decide⟩
private theorem exists_688 (hp1 : Odd 688) (hp2 : Squarefree 688) (hp3 : (∀ first second : ℕ, 688 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 688) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_689 (hp1 : Odd 689) (hp2 : Squarefree 689) (hp3 : (∀ first second : ℕ, 689 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 689) x y z w :=
  by exact ⟨0, 30, 16, 40, ⟨312, by decide⟩, by decide⟩
private theorem exists_690 (hp1 : Odd 690) (hp2 : Squarefree 690) (hp3 : (∀ first second : ℕ, 690 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 690) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_691 (hp1 : Odd 691) (hp2 : Squarefree 691) (hp3 : (∀ first second : ℕ, 691 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 691) x y z w :=
  by exact ⟨10, 0, 42, 30, ⟨294, by decide⟩, by decide⟩
private theorem exists_692 (hp1 : Odd 692) (hp2 : Squarefree 692) (hp3 : (∀ first second : ℕ, 692 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 692) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_693 (hp1 : Odd 693) (hp2 : Squarefree 693) (hp3 : (∀ first second : ℕ, 693 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 693) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_694 (hp1 : Odd 694) (hp2 : Squarefree 694) (hp3 : (∀ first second : ℕ, 694 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 694) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_695 (hp1 : Odd 695) (hp2 : Squarefree 695) (hp3 : (∀ first second : ℕ, 695 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 695) x y z w :=
  by exact ⟨6, 2, 6, 52, ⟨362, by decide⟩, by decide⟩
private theorem exists_696 (hp1 : Odd 696) (hp2 : Squarefree 696) (hp3 : (∀ first second : ℕ, 696 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 696) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_697 (hp1 : Odd 697) (hp2 : Squarefree 697) (hp3 : (∀ first second : ℕ, 697 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 697) x y z w :=
  by exact ⟨0, 22, 0, 48, ⟨344, by decide⟩, by decide⟩
private theorem exists_698 (hp1 : Odd 698) (hp2 : Squarefree 698) (hp3 : (∀ first second : ℕ, 698 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 698) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_699 (hp1 : Odd 699) (hp2 : Squarefree 699) (hp3 : (∀ first second : ℕ, 699 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 699) x y z w :=
  by exact ⟨1, 5, 41, 33, ⟨305, by decide⟩, by decide⟩
private theorem exists_700 (hp1 : Odd 700) (hp2 : Squarefree 700) (hp3 : (∀ first second : ℕ, 700 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 700) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_701 (hp1 : Odd 701) (hp2 : Squarefree 701) (hp3 : (∀ first second : ℕ, 701 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 701) x y z w :=
  by exact ⟨0, 0, 52, 10, ⟨264, by decide⟩, by decide⟩
private theorem exists_702 (hp1 : Odd 702) (hp2 : Squarefree 702) (hp3 : (∀ first second : ℕ, 702 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 702) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_703 (hp1 : Odd 703) (hp2 : Squarefree 703) (hp3 : (∀ first second : ℕ, 703 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 703) x y z w :=
  by exact ⟨1, 11, 49, 17, ⟨271, by decide⟩, by decide⟩
private theorem exists_704 (hp1 : Odd 704) (hp2 : Squarefree 704) (hp3 : (∀ first second : ℕ, 704 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 704) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_705 (hp1 : Odd 705) (hp2 : Squarefree 705) (hp3 : (∀ first second : ℕ, 705 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 705) x y z w :=
  by exact ⟨0, 50, 8, 16, ⟨232, by decide⟩, by decide⟩
private theorem exists_706 (hp1 : Odd 706) (hp2 : Squarefree 706) (hp3 : (∀ first second : ℕ, 706 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 706) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_707 (hp1 : Odd 707) (hp2 : Squarefree 707) (hp3 : (∀ first second : ℕ, 707 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 707) x y z w :=
  by exact ⟨1, 19, 21, 45, ⟨337, by decide⟩, by decide⟩
private theorem exists_708 (hp1 : Odd 708) (hp2 : Squarefree 708) (hp3 : (∀ first second : ℕ, 708 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 708) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_709 (hp1 : Odd 709) (hp2 : Squarefree 709) (hp3 : (∀ first second : ℕ, 709 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 709) x y z w :=
  by exact ⟨1, 5, 31, 43, ⟨335, by decide⟩, by decide⟩
private theorem exists_710 (hp1 : Odd 710) (hp2 : Squarefree 710) (hp3 : (∀ first second : ℕ, 710 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 710) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_711 (hp1 : Odd 711) (hp2 : Squarefree 711) (hp3 : (∀ first second : ℕ, 711 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 711) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_712 (hp1 : Odd 712) (hp2 : Squarefree 712) (hp3 : (∀ first second : ℕ, 712 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 712) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_713 (hp1 : Odd 713) (hp2 : Squarefree 713) (hp3 : (∀ first second : ℕ, 713 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 713) x y z w :=
  by exact ⟨2, 20, 48, 12, ⟨262, by decide⟩, by decide⟩
private theorem exists_714 (hp1 : Odd 714) (hp2 : Squarefree 714) (hp3 : (∀ first second : ℕ, 714 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 714) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_715 (hp1 : Odd 715) (hp2 : Squarefree 715) (hp3 : (∀ first second : ℕ, 715 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 715) x y z w :=
  by exact ⟨5, 25, 1, 47, ⟨341, by decide⟩, by decide⟩
private theorem exists_716 (hp1 : Odd 716) (hp2 : Squarefree 716) (hp3 : (∀ first second : ℕ, 716 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 716) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_717 (hp1 : Odd 717) (hp2 : Squarefree 717) (hp3 : (∀ first second : ℕ, 717 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 717) x y z w :=
  by exact ⟨1, 3, 7, 53, ⟨369, by decide⟩, by decide⟩
private theorem exists_718 (hp1 : Odd 718) (hp2 : Squarefree 718) (hp3 : (∀ first second : ℕ, 718 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 718) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_719 (hp1 : Odd 719) (hp2 : Squarefree 719) (hp3 : (∀ first second : ℕ, 719 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 719) x y z w :=
  by exact ⟨2, 44, 6, 30, ⟨274, by decide⟩, by decide⟩
private theorem exists_720 (hp1 : Odd 720) (hp2 : Squarefree 720) (hp3 : (∀ first second : ℕ, 720 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 720) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_721 (hp1 : Odd 721) (hp2 : Squarefree 721) (hp3 : (∀ first second : ℕ, 721 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 721) x y z w :=
  by exact ⟨2, 40, 32, 16, ⟨250, by decide⟩, by decide⟩
private theorem exists_722 (hp1 : Odd 722) (hp2 : Squarefree 722) (hp3 : (∀ first second : ℕ, 722 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 722) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_723 (hp1 : Odd 723) (hp2 : Squarefree 723) (hp3 : (∀ first second : ℕ, 723 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 723) x y z w :=
  by exact ⟨1, 9, 1, 53, ⟨369, by decide⟩, by decide⟩
private theorem exists_724 (hp1 : Odd 724) (hp2 : Squarefree 724) (hp3 : (∀ first second : ℕ, 724 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 724) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_725 (hp1 : Odd 725) (hp2 : Squarefree 725) (hp3 : (∀ first second : ℕ, 725 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 725) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_726 (hp1 : Odd 726) (hp2 : Squarefree 726) (hp3 : (∀ first second : ℕ, 726 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 726) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_727 (hp1 : Odd 727) (hp2 : Squarefree 727) (hp3 : (∀ first second : ℕ, 727 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 727) x y z w :=
  by exact ⟨1, 9, 51, 15, ⟨273, by decide⟩, by decide⟩
private theorem exists_728 (hp1 : Odd 728) (hp2 : Squarefree 728) (hp3 : (∀ first second : ℕ, 728 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 728) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_729 (hp1 : Odd 729) (hp2 : Squarefree 729) (hp3 : (∀ first second : ℕ, 729 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 729) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_730 (hp1 : Odd 730) (hp2 : Squarefree 730) (hp3 : (∀ first second : ℕ, 730 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 730) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_731 (hp1 : Odd 731) (hp2 : Squarefree 731) (hp3 : (∀ first second : ℕ, 731 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 731) x y z w :=
  by exact ⟨3, 21, 25, 43, ⟨333, by decide⟩, by decide⟩
private theorem exists_732 (hp1 : Odd 732) (hp2 : Squarefree 732) (hp3 : (∀ first second : ℕ, 732 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 732) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_733 (hp1 : Odd 733) (hp2 : Squarefree 733) (hp3 : (∀ first second : ℕ, 733 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 733) x y z w :=
  by exact ⟨5, 9, 15, 51, ⟨363, by decide⟩, by decide⟩
private theorem exists_734 (hp1 : Odd 734) (hp2 : Squarefree 734) (hp3 : (∀ first second : ℕ, 734 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 734) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_735 (hp1 : Odd 735) (hp2 : Squarefree 735) (hp3 : (∀ first second : ℕ, 735 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 735) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 7 (by decide))
private theorem exists_736 (hp1 : Odd 736) (hp2 : Squarefree 736) (hp3 : (∀ first second : ℕ, 736 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 736) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_737 (hp1 : Odd 737) (hp2 : Squarefree 737) (hp3 : (∀ first second : ℕ, 737 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 737) x y z w :=
  by exact ⟨3, 7, 9, 53, ⟨371, by decide⟩, by decide⟩
private theorem exists_738 (hp1 : Odd 738) (hp2 : Squarefree 738) (hp3 : (∀ first second : ℕ, 738 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 738) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_739 (hp1 : Odd 739) (hp2 : Squarefree 739) (hp3 : (∀ first second : ℕ, 739 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 739) x y z w :=
  by exact ⟨5, 49, 13, 19, ⟨245, by decide⟩, by decide⟩
private theorem exists_740 (hp1 : Odd 740) (hp2 : Squarefree 740) (hp3 : (∀ first second : ℕ, 740 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 740) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_741 (hp1 : Odd 741) (hp2 : Squarefree 741) (hp3 : (∀ first second : ℕ, 741 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 741) x y z w :=
  by exact ⟨1, 37, 15, 37, ⟨305, by decide⟩, by decide⟩
private theorem exists_742 (hp1 : Odd 742) (hp2 : Squarefree 742) (hp3 : (∀ first second : ℕ, 742 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 742) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_743 (hp1 : Odd 743) (hp2 : Squarefree 743) (hp3 : (∀ first second : ℕ, 743 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 743) x y z w :=
  by exact ⟨3, 23, 47, 15, ⟨269, by decide⟩, by decide⟩
private theorem exists_744 (hp1 : Odd 744) (hp2 : Squarefree 744) (hp3 : (∀ first second : ℕ, 744 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 744) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_745 (hp1 : Odd 745) (hp2 : Squarefree 745) (hp3 : (∀ first second : ℕ, 745 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 745) x y z w :=
  by exact ⟨1, 17, 29, 43, ⟨337, by decide⟩, by decide⟩
private theorem exists_746 (hp1 : Odd 746) (hp2 : Squarefree 746) (hp3 : (∀ first second : ℕ, 746 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 746) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_747 (hp1 : Odd 747) (hp2 : Squarefree 747) (hp3 : (∀ first second : ℕ, 747 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 747) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_748 (hp1 : Odd 748) (hp2 : Squarefree 748) (hp3 : (∀ first second : ℕ, 748 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 748) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_749 (hp1 : Odd 749) (hp2 : Squarefree 749) (hp3 : (∀ first second : ℕ, 749 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 749) x y z w :=
  by exact ⟨0, 8, 4, 54, ⟨376, by decide⟩, by decide⟩
private theorem exists_750 (hp1 : Odd 750) (hp2 : Squarefree 750) (hp3 : (∀ first second : ℕ, 750 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 750) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_751 (hp1 : Odd 751) (hp2 : Squarefree 751) (hp3 : (∀ first second : ℕ, 751 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 751) x y z w :=
  by exact ⟨1, 23, 25, 43, ⟨335, by decide⟩, by decide⟩
private theorem exists_752 (hp1 : Odd 752) (hp2 : Squarefree 752) (hp3 : (∀ first second : ℕ, 752 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 752) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_753 (hp1 : Odd 753) (hp2 : Squarefree 753) (hp3 : (∀ first second : ℕ, 753 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 753) x y z w :=
  by exact ⟨1, 9, 53, 11, ⟨273, by decide⟩, by decide⟩
private theorem exists_754 (hp1 : Odd 754) (hp2 : Squarefree 754) (hp3 : (∀ first second : ℕ, 754 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 754) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_755 (hp1 : Odd 755) (hp2 : Squarefree 755) (hp3 : (∀ first second : ℕ, 755 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 755) x y z w :=
  by exact ⟨6, 40, 30, 22, ⟨266, by decide⟩, by decide⟩
private theorem exists_756 (hp1 : Odd 756) (hp2 : Squarefree 756) (hp3 : (∀ first second : ℕ, 756 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 756) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_757 (hp1 : Odd 757) (hp2 : Squarefree 757) (hp3 : (∀ first second : ℕ, 757 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 757) x y z w :=
  by exact ⟨3, 47, 9, 27, ⟨269, by decide⟩, by decide⟩
private theorem exists_758 (hp1 : Odd 758) (hp2 : Squarefree 758) (hp3 : (∀ first second : ℕ, 758 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 758) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_759 (hp1 : Odd 759) (hp2 : Squarefree 759) (hp3 : (∀ first second : ℕ, 759 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 759) x y z w :=
  by exact ⟨2, 4, 54, 10, ⟨274, by decide⟩, by decide⟩
private theorem exists_760 (hp1 : Odd 760) (hp2 : Squarefree 760) (hp3 : (∀ first second : ℕ, 760 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 760) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_761 (hp1 : Odd 761) (hp2 : Squarefree 761) (hp3 : (∀ first second : ℕ, 761 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 761) x y z w :=
  by exact ⟨0, 38, 40, 0, ⟨248, by decide⟩, by decide⟩
private theorem exists_762 (hp1 : Odd 762) (hp2 : Squarefree 762) (hp3 : (∀ first second : ℕ, 762 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 762) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_763 (hp1 : Odd 763) (hp2 : Squarefree 763) (hp3 : (∀ first second : ℕ, 763 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 763) x y z w :=
  by exact ⟨1, 1, 37, 41, ⟨337, by decide⟩, by decide⟩
private theorem exists_764 (hp1 : Odd 764) (hp2 : Squarefree 764) (hp3 : (∀ first second : ℕ, 764 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 764) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_765 (hp1 : Odd 765) (hp2 : Squarefree 765) (hp3 : (∀ first second : ℕ, 765 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 765) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_766 (hp1 : Odd 766) (hp2 : Squarefree 766) (hp3 : (∀ first second : ℕ, 766 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 766) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_767 (hp1 : Odd 767) (hp2 : Squarefree 767) (hp3 : (∀ first second : ℕ, 767 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 767) x y z w :=
  by exact ⟨6, 22, 28, 42, ⟨334, by decide⟩, by decide⟩
private theorem exists_768 (hp1 : Odd 768) (hp2 : Squarefree 768) (hp3 : (∀ first second : ℕ, 768 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 768) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_769 (hp1 : Odd 769) (hp2 : Squarefree 769) (hp3 : (∀ first second : ℕ, 769 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 769) x y z w :=
  by exact ⟨0, 50, 24, 0, ⟨232, by decide⟩, by decide⟩
private theorem exists_770 (hp1 : Odd 770) (hp2 : Squarefree 770) (hp3 : (∀ first second : ℕ, 770 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 770) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_771 (hp1 : Odd 771) (hp2 : Squarefree 771) (hp3 : (∀ first second : ℕ, 771 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 771) x y z w :=
  by exact ⟨2, 46, 30, 8, ⟨242, by decide⟩, by decide⟩
private theorem exists_772 (hp1 : Odd 772) (hp2 : Squarefree 772) (hp3 : (∀ first second : ℕ, 772 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 772) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_773 (hp1 : Odd 773) (hp2 : Squarefree 773) (hp3 : (∀ first second : ℕ, 773 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 773) x y z w :=
  by exact ⟨0, 24, 4, 50, ⟨360, by decide⟩, by decide⟩
private theorem exists_774 (hp1 : Odd 774) (hp2 : Squarefree 774) (hp3 : (∀ first second : ℕ, 774 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 774) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_775 (hp1 : Odd 775) (hp2 : Squarefree 775) (hp3 : (∀ first second : ℕ, 775 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 775) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_776 (hp1 : Odd 776) (hp2 : Squarefree 776) (hp3 : (∀ first second : ℕ, 776 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 776) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_777 (hp1 : Odd 777) (hp2 : Squarefree 777) (hp3 : (∀ first second : ℕ, 777 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 777) x y z w :=
  by exact ⟨1, 35, 39, 19, ⟨271, by decide⟩, by decide⟩
private theorem exists_778 (hp1 : Odd 778) (hp2 : Squarefree 778) (hp3 : (∀ first second : ℕ, 778 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 778) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_779 (hp1 : Odd 779) (hp2 : Squarefree 779) (hp3 : (∀ first second : ℕ, 779 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 779) x y z w :=
  by exact ⟨5, 29, 15, 45, ⟨341, by decide⟩, by decide⟩
private theorem exists_780 (hp1 : Odd 780) (hp2 : Squarefree 780) (hp3 : (∀ first second : ℕ, 780 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 780) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_781 (hp1 : Odd 781) (hp2 : Squarefree 781) (hp3 : (∀ first second : ℕ, 781 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 781) x y z w :=
  by exact ⟨10, 32, 20, 40, ⟨322, by decide⟩, by decide⟩
private theorem exists_782 (hp1 : Odd 782) (hp2 : Squarefree 782) (hp3 : (∀ first second : ℕ, 782 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 782) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_783 (hp1 : Odd 783) (hp2 : Squarefree 783) (hp3 : (∀ first second : ℕ, 783 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 783) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_784 (hp1 : Odd 784) (hp2 : Squarefree 784) (hp3 : (∀ first second : ℕ, 784 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 784) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_785 (hp1 : Odd 785) (hp2 : Squarefree 785) (hp3 : (∀ first second : ℕ, 785 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 785) x y z w :=
  by exact ⟨3, 1, 23, 51, ⟨371, by decide⟩, by decide⟩
private theorem exists_786 (hp1 : Odd 786) (hp2 : Squarefree 786) (hp3 : (∀ first second : ℕ, 786 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 786) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_787 (hp1 : Odd 787) (hp2 : Squarefree 787) (hp3 : (∀ first second : ℕ, 787 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 787) x y z w :=
  by exact ⟨1, 25, 49, 11, ⟨271, by decide⟩, by decide⟩
private theorem exists_788 (hp1 : Odd 788) (hp2 : Squarefree 788) (hp3 : (∀ first second : ℕ, 788 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 788) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_789 (hp1 : Odd 789) (hp2 : Squarefree 789) (hp3 : (∀ first second : ℕ, 789 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 789) x y z w :=
  by exact ⟨0, 16, 52, 14, ⟨280, by decide⟩, by decide⟩
private theorem exists_790 (hp1 : Odd 790) (hp2 : Squarefree 790) (hp3 : (∀ first second : ℕ, 790 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 790) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_791 (hp1 : Odd 791) (hp2 : Squarefree 791) (hp3 : (∀ first second : ℕ, 791 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 791) x y z w :=
  by exact ⟨3, 5, 27, 49, ⟨365, by decide⟩, by decide⟩
private theorem exists_792 (hp1 : Odd 792) (hp2 : Squarefree 792) (hp3 : (∀ first second : ℕ, 792 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 792) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_793 (hp1 : Odd 793) (hp2 : Squarefree 793) (hp3 : (∀ first second : ℕ, 793 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 793) x y z w :=
  by exact ⟨1, 23, 31, 41, ⟨335, by decide⟩, by decide⟩
private theorem exists_794 (hp1 : Odd 794) (hp2 : Squarefree 794) (hp3 : (∀ first second : ℕ, 794 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 794) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_795 (hp1 : Odd 795) (hp2 : Squarefree 795) (hp3 : (∀ first second : ℕ, 795 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 795) x y z w :=
  by exact ⟨3, 29, 47, 11, ⟨269, by decide⟩, by decide⟩
private theorem exists_796 (hp1 : Odd 796) (hp2 : Squarefree 796) (hp3 : (∀ first second : ℕ, 796 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 796) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_797 (hp1 : Odd 797) (hp2 : Squarefree 797) (hp3 : (∀ first second : ℕ, 797 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 797) x y z w :=
  by exact ⟨0, 48, 20, 22, ⟨264, by decide⟩, by decide⟩
private theorem exists_798 (hp1 : Odd 798) (hp2 : Squarefree 798) (hp3 : (∀ first second : ℕ, 798 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 798) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_799 (hp1 : Odd 799) (hp2 : Squarefree 799) (hp3 : (∀ first second : ℕ, 799 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 799) x y z w :=
  by exact ⟨10, 28, 14, 46, ⟨346, by decide⟩, by decide⟩
private theorem exists_800 (hp1 : Odd 800) (hp2 : Squarefree 800) (hp3 : (∀ first second : ℕ, 800 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 800) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_801 (hp1 : Odd 801) (hp2 : Squarefree 801) (hp3 : (∀ first second : ℕ, 801 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 801) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_802 (hp1 : Odd 802) (hp2 : Squarefree 802) (hp3 : (∀ first second : ℕ, 802 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 802) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_803 (hp1 : Odd 803) (hp2 : Squarefree 803) (hp3 : (∀ first second : ℕ, 803 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 803) x y z w :=
  by exact ⟨1, 13, 39, 39, ⟨335, by decide⟩, by decide⟩
private theorem exists_804 (hp1 : Odd 804) (hp2 : Squarefree 804) (hp3 : (∀ first second : ℕ, 804 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 804) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_805 (hp1 : Odd 805) (hp2 : Squarefree 805) (hp3 : (∀ first second : ℕ, 805 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 805) x y z w :=
  by exact ⟨1, 55, 5, 13, ⟨239, by decide⟩, by decide⟩
private theorem exists_806 (hp1 : Odd 806) (hp2 : Squarefree 806) (hp3 : (∀ first second : ℕ, 806 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 806) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_807 (hp1 : Odd 807) (hp2 : Squarefree 807) (hp3 : (∀ first second : ℕ, 807 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 807) x y z w :=
  by exact ⟨2, 18, 46, 28, ⟨306, by decide⟩, by decide⟩
private theorem exists_808 (hp1 : Odd 808) (hp2 : Squarefree 808) (hp3 : (∀ first second : ℕ, 808 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 808) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_809 (hp1 : Odd 809) (hp2 : Squarefree 809) (hp3 : (∀ first second : ℕ, 809 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 809) x y z w :=
  by exact ⟨0, 26, 48, 16, ⟨280, by decide⟩, by decide⟩
private theorem exists_810 (hp1 : Odd 810) (hp2 : Squarefree 810) (hp3 : (∀ first second : ℕ, 810 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 810) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_811 (hp1 : Odd 811) (hp2 : Squarefree 811) (hp3 : (∀ first second : ℕ, 811 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 811) x y z w :=
  by exact ⟨5, 13, 55, 5, ⟨277, by decide⟩, by decide⟩
private theorem exists_812 (hp1 : Odd 812) (hp2 : Squarefree 812) (hp3 : (∀ first second : ℕ, 812 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 812) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_813 (hp1 : Odd 813) (hp2 : Squarefree 813) (hp3 : (∀ first second : ℕ, 813 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 813) x y z w :=
  by exact ⟨1, 11, 27, 49, ⟨367, by decide⟩, by decide⟩
private theorem exists_814 (hp1 : Odd 814) (hp2 : Squarefree 814) (hp3 : (∀ first second : ℕ, 814 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 814) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_815 (hp1 : Odd 815) (hp2 : Squarefree 815) (hp3 : (∀ first second : ℕ, 815 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 815) x y z w :=
  by exact ⟨3, 19, 17, 51, ⟨371, by decide⟩, by decide⟩
private theorem exists_816 (hp1 : Odd 816) (hp2 : Squarefree 816) (hp3 : (∀ first second : ℕ, 816 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 816) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_817 (hp1 : Odd 817) (hp2 : Squarefree 817) (hp3 : (∀ first second : ℕ, 817 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 817) x y z w :=
  by exact ⟨1, 47, 23, 23, ⟨271, by decide⟩, by decide⟩
private theorem exists_818 (hp1 : Odd 818) (hp2 : Squarefree 818) (hp3 : (∀ first second : ℕ, 818 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 818) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_819 (hp1 : Odd 819) (hp2 : Squarefree 819) (hp3 : (∀ first second : ℕ, 819 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 819) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_820 (hp1 : Odd 820) (hp2 : Squarefree 820) (hp3 : (∀ first second : ℕ, 820 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 820) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_821 (hp1 : Odd 821) (hp2 : Squarefree 821) (hp3 : (∀ first second : ℕ, 821 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 821) x y z w :=
  by exact ⟨0, 32, 44, 18, ⟨280, by decide⟩, by decide⟩
private theorem exists_822 (hp1 : Odd 822) (hp2 : Squarefree 822) (hp3 : (∀ first second : ℕ, 822 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 822) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_823 (hp1 : Odd 823) (hp2 : Squarefree 823) (hp3 : (∀ first second : ℕ, 823 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 823) x y z w :=
  by exact ⟨1, 29, 49, 7, ⟨271, by decide⟩, by decide⟩
private theorem exists_824 (hp1 : Odd 824) (hp2 : Squarefree 824) (hp3 : (∀ first second : ℕ, 824 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 824) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_825 (hp1 : Odd 825) (hp2 : Squarefree 825) (hp3 : (∀ first second : ℕ, 825 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 825) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_826 (hp1 : Odd 826) (hp2 : Squarefree 826) (hp3 : (∀ first second : ℕ, 826 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 826) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_827 (hp1 : Odd 827) (hp2 : Squarefree 827) (hp3 : (∀ first second : ℕ, 827 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 827) x y z w :=
  by exact ⟨3, 13, 51, 23, ⟨301, by decide⟩, by decide⟩
private theorem exists_828 (hp1 : Odd 828) (hp2 : Squarefree 828) (hp3 : (∀ first second : ℕ, 828 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 828) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_829 (hp1 : Odd 829) (hp2 : Squarefree 829) (hp3 : (∀ first second : ℕ, 829 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 829) x y z w :=
  by exact ⟨10, 16, 32, 44, ⟨350, by decide⟩, by decide⟩
private theorem exists_830 (hp1 : Odd 830) (hp2 : Squarefree 830) (hp3 : (∀ first second : ℕ, 830 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 830) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_831 (hp1 : Odd 831) (hp2 : Squarefree 831) (hp3 : (∀ first second : ℕ, 831 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 831) x y z w :=
  by exact ⟨5, 51, 13, 23, ⟨267, by decide⟩, by decide⟩
private theorem exists_832 (hp1 : Odd 832) (hp2 : Squarefree 832) (hp3 : (∀ first second : ℕ, 832 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 832) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_833 (hp1 : Odd 833) (hp2 : Squarefree 833) (hp3 : (∀ first second : ℕ, 833 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 833) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 7 (by decide))
private theorem exists_834 (hp1 : Odd 834) (hp2 : Squarefree 834) (hp3 : (∀ first second : ℕ, 834 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 834) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_835 (hp1 : Odd 835) (hp2 : Squarefree 835) (hp3 : (∀ first second : ℕ, 835 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 835) x y z w :=
  by exact ⟨1, 27, 51, 3, ⟨273, by decide⟩, by decide⟩

private theorem block_686_710 (core : ℕ) (hlo : 686 ≤ core) (hhi : core ≤ 710) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_686 h0 h1 h2
  · exact exists_687 h0 h1 h2
  · exact exists_688 h0 h1 h2
  · exact exists_689 h0 h1 h2
  · exact exists_690 h0 h1 h2
  · exact exists_691 h0 h1 h2
  · exact exists_692 h0 h1 h2
  · exact exists_693 h0 h1 h2
  · exact exists_694 h0 h1 h2
  · exact exists_695 h0 h1 h2
  · exact exists_696 h0 h1 h2
  · exact exists_697 h0 h1 h2
  · exact exists_698 h0 h1 h2
  · exact exists_699 h0 h1 h2
  · exact exists_700 h0 h1 h2
  · exact exists_701 h0 h1 h2
  · exact exists_702 h0 h1 h2
  · exact exists_703 h0 h1 h2
  · exact exists_704 h0 h1 h2
  · exact exists_705 h0 h1 h2
  · exact exists_706 h0 h1 h2
  · exact exists_707 h0 h1 h2
  · exact exists_708 h0 h1 h2
  · exact exists_709 h0 h1 h2
  · exact exists_710 h0 h1 h2
private theorem block_711_735 (core : ℕ) (hlo : 711 ≤ core) (hhi : core ≤ 735) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_711 h0 h1 h2
  · exact exists_712 h0 h1 h2
  · exact exists_713 h0 h1 h2
  · exact exists_714 h0 h1 h2
  · exact exists_715 h0 h1 h2
  · exact exists_716 h0 h1 h2
  · exact exists_717 h0 h1 h2
  · exact exists_718 h0 h1 h2
  · exact exists_719 h0 h1 h2
  · exact exists_720 h0 h1 h2
  · exact exists_721 h0 h1 h2
  · exact exists_722 h0 h1 h2
  · exact exists_723 h0 h1 h2
  · exact exists_724 h0 h1 h2
  · exact exists_725 h0 h1 h2
  · exact exists_726 h0 h1 h2
  · exact exists_727 h0 h1 h2
  · exact exists_728 h0 h1 h2
  · exact exists_729 h0 h1 h2
  · exact exists_730 h0 h1 h2
  · exact exists_731 h0 h1 h2
  · exact exists_732 h0 h1 h2
  · exact exists_733 h0 h1 h2
  · exact exists_734 h0 h1 h2
  · exact exists_735 h0 h1 h2
private theorem block_736_760 (core : ℕ) (hlo : 736 ≤ core) (hhi : core ≤ 760) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_736 h0 h1 h2
  · exact exists_737 h0 h1 h2
  · exact exists_738 h0 h1 h2
  · exact exists_739 h0 h1 h2
  · exact exists_740 h0 h1 h2
  · exact exists_741 h0 h1 h2
  · exact exists_742 h0 h1 h2
  · exact exists_743 h0 h1 h2
  · exact exists_744 h0 h1 h2
  · exact exists_745 h0 h1 h2
  · exact exists_746 h0 h1 h2
  · exact exists_747 h0 h1 h2
  · exact exists_748 h0 h1 h2
  · exact exists_749 h0 h1 h2
  · exact exists_750 h0 h1 h2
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
private theorem block_761_785 (core : ℕ) (hlo : 761 ≤ core) (hhi : core ≤ 785) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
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
private theorem block_786_810 (core : ℕ) (hlo : 786 ≤ core) (hhi : core ≤ 810) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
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
private theorem block_811_835 (core : ℕ) (hlo : 811 ≤ core) (hhi : core ≤ 835) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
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

private theorem of_range (core : ℕ) (hlo : 686 ≤ core) (hN : core ≤ 835) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  rcases Nat.lt_or_ge core 711 with h711 | h711
  · exact block_686_710 core hlo (Nat.lt_succ_iff.mp h711) h0 h1 h2
  rcases Nat.lt_or_ge core 736 with h736 | h736
  · exact block_711_735 core h711 (Nat.lt_succ_iff.mp h736) h0 h1 h2
  rcases Nat.lt_or_ge core 761 with h761 | h761
  · exact block_736_760 core h736 (Nat.lt_succ_iff.mp h761) h0 h1 h2
  rcases Nat.lt_or_ge core 786 with h786 | h786
  · exact block_761_785 core h761 (Nat.lt_succ_iff.mp h786) h0 h1 h2
  rcases Nat.lt_or_ge core 811 with h811 | h811
  · exact block_786_810 core h786 (Nat.lt_succ_iff.mp h811) h0 h1 h2
  exact block_811_835 core h811 hN h0 h1 h2

def H1 : Prop := ∀ core : ℕ, 685 < core → core ≤ 835 → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

def H2 : Prop := ∀ core : ℕ, 835 < core → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

theorem H1_holds : H1 := by
  intro core hlo hhi h0 h1 h2
  have hl : 686 ≤ core := by omega
  exact of_range core hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 core hlo a0 a1 a2
  by_cases hle : core ≤ 835
  · exact h1 core hlo hle a0 a1 a2
  · exact h2 core (by omega) a0 a1 a2

end OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
