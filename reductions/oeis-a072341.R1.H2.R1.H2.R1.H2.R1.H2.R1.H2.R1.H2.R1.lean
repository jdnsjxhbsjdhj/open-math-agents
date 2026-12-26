import OMAReductions.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a072341.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 830 (cases in [681, 830]). -/

namespace OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a072341

private theorem exists_681 (_h1 : 1 ≤ 681) :
    ∃ k : ℕ, k ≤ 681 ∧ Nat.Prime (k * sigma 681 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 681 = 912  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_682 (_h1 : 1 ≤ 682) :
    ∃ k : ℕ, k ≤ 682 ∧ Nat.Prime (k * sigma 682 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 682 = 1152  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_683 (_h1 : 1 ≤ 683) :
    ∃ k : ℕ, k ≤ 683 ∧ Nat.Prime (k * sigma 683 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 683 = 684  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_684 (_h1 : 1 ≤ 684) :
    ∃ k : ℕ, k ≤ 684 ∧ Nat.Prime (k * sigma 684 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have hs : sigma 684 = 1820  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_685 (_h1 : 1 ≤ 685) :
    ∃ k : ℕ, k ≤ 685 ∧ Nat.Prime (k * sigma 685 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 685 = 828  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_686 (_h1 : 1 ≤ 686) :
    ∃ k : ℕ, k ≤ 686 ∧ Nat.Prime (k * sigma 686 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 686 = 1200  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_687 (_h1 : 1 ≤ 687) :
    ∃ k : ℕ, k ≤ 687 ∧ Nat.Prime (k * sigma 687 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 687 = 920  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_688 (_h1 : 1 ≤ 688) :
    ∃ k : ℕ, k ≤ 688 ∧ Nat.Prime (k * sigma 688 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 688 = 1364  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_689 (_h1 : 1 ≤ 689) :
    ∃ k : ℕ, k ≤ 689 ∧ Nat.Prime (k * sigma 689 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 689 = 756  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_690 (_h1 : 1 ≤ 690) :
    ∃ k : ℕ, k ≤ 690 ∧ Nat.Prime (k * sigma 690 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 690 = 1728  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_691 (_h1 : 1 ≤ 691) :
    ∃ k : ℕ, k ≤ 691 ∧ Nat.Prime (k * sigma 691 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 691 = 692  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_692 (_h1 : 1 ≤ 692) :
    ∃ k : ℕ, k ≤ 692 ∧ Nat.Prime (k * sigma 692 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 692 = 1218  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_693 (_h1 : 1 ≤ 693) :
    ∃ k : ℕ, k ≤ 693 ∧ Nat.Prime (k * sigma 693 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 693 = 1248  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_694 (_h1 : 1 ≤ 694) :
    ∃ k : ℕ, k ≤ 694 ∧ Nat.Prime (k * sigma 694 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 694 = 1044  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_695 (_h1 : 1 ≤ 695) :
    ∃ k : ℕ, k ≤ 695 ∧ Nat.Prime (k * sigma 695 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 695 = 840  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_696 (_h1 : 1 ≤ 696) :
    ∃ k : ℕ, k ≤ 696 ∧ Nat.Prime (k * sigma 696 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 696 = 1800  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_697 (_h1 : 1 ≤ 697) :
    ∃ k : ℕ, k ≤ 697 ∧ Nat.Prime (k * sigma 697 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 697 = 756  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_698 (_h1 : 1 ≤ 698) :
    ∃ k : ℕ, k ≤ 698 ∧ Nat.Prime (k * sigma 698 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 698 = 1050  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_699 (_h1 : 1 ≤ 699) :
    ∃ k : ℕ, k ≤ 699 ∧ Nat.Prime (k * sigma 699 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 699 = 936  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_700 (_h1 : 1 ≤ 700) :
    ∃ k : ℕ, k ≤ 700 ∧ Nat.Prime (k * sigma 700 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 700 = 1736  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_701 (_h1 : 1 ≤ 701) :
    ∃ k : ℕ, k ≤ 701 ∧ Nat.Prime (k * sigma 701 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 701 = 702  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_702 (_h1 : 1 ≤ 702) :
    ∃ k : ℕ, k ≤ 702 ∧ Nat.Prime (k * sigma 702 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 702 = 1680  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_703 (_h1 : 1 ≤ 703) :
    ∃ k : ℕ, k ≤ 703 ∧ Nat.Prime (k * sigma 703 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 703 = 760  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_704 (_h1 : 1 ≤ 704) :
    ∃ k : ℕ, k ≤ 704 ∧ Nat.Prime (k * sigma 704 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 704 = 1524  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_705 (_h1 : 1 ≤ 705) :
    ∃ k : ℕ, k ≤ 705 ∧ Nat.Prime (k * sigma 705 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 705 = 1152  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_706 (_h1 : 1 ≤ 706) :
    ∃ k : ℕ, k ≤ 706 ∧ Nat.Prime (k * sigma 706 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 706 = 1062  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_707 (_h1 : 1 ≤ 707) :
    ∃ k : ℕ, k ≤ 707 ∧ Nat.Prime (k * sigma 707 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have hs : sigma 707 = 816  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_708 (_h1 : 1 ≤ 708) :
    ∃ k : ℕ, k ≤ 708 ∧ Nat.Prime (k * sigma 708 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 708 = 1680  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_709 (_h1 : 1 ≤ 709) :
    ∃ k : ℕ, k ≤ 709 ∧ Nat.Prime (k * sigma 709 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 709 = 710  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_710 (_h1 : 1 ≤ 710) :
    ∃ k : ℕ, k ≤ 710 ∧ Nat.Prime (k * sigma 710 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 710 = 1296  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_711 (_h1 : 1 ≤ 711) :
    ∃ k : ℕ, k ≤ 711 ∧ Nat.Prime (k * sigma 711 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 711 = 1040  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_712 (_h1 : 1 ≤ 712) :
    ∃ k : ℕ, k ≤ 712 ∧ Nat.Prime (k * sigma 712 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 712 = 1350  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_713 (_h1 : 1 ≤ 713) :
    ∃ k : ℕ, k ≤ 713 ∧ Nat.Prime (k * sigma 713 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 713 = 768  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_714 (_h1 : 1 ≤ 714) :
    ∃ k : ℕ, k ≤ 714 ∧ Nat.Prime (k * sigma 714 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 714 = 1728  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_715 (_h1 : 1 ≤ 715) :
    ∃ k : ℕ, k ≤ 715 ∧ Nat.Prime (k * sigma 715 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 715 = 1008  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_716 (_h1 : 1 ≤ 716) :
    ∃ k : ℕ, k ≤ 716 ∧ Nat.Prime (k * sigma 716 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 716 = 1260  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_717 (_h1 : 1 ≤ 717) :
    ∃ k : ℕ, k ≤ 717 ∧ Nat.Prime (k * sigma 717 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 717 = 960  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_718 (_h1 : 1 ≤ 718) :
    ∃ k : ℕ, k ≤ 718 ∧ Nat.Prime (k * sigma 718 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 718 = 1080  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_719 (_h1 : 1 ≤ 719) :
    ∃ k : ℕ, k ≤ 719 ∧ Nat.Prime (k * sigma 719 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 719 = 720  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_720 (_h1 : 1 ≤ 720) :
    ∃ k : ℕ, k ≤ 720 ∧ Nat.Prime (k * sigma 720 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 720 = 2418  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_721 (_h1 : 1 ≤ 721) :
    ∃ k : ℕ, k ≤ 721 ∧ Nat.Prime (k * sigma 721 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 721 = 832  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_722 (_h1 : 1 ≤ 722) :
    ∃ k : ℕ, k ≤ 722 ∧ Nat.Prime (k * sigma 722 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 722 = 1143  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_723 (_h1 : 1 ≤ 723) :
    ∃ k : ℕ, k ≤ 723 ∧ Nat.Prime (k * sigma 723 + 1) := by
  refine ⟨9, by norm_num, ?_⟩
  have hs : sigma 723 = 968  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_724 (_h1 : 1 ≤ 724) :
    ∃ k : ℕ, k ≤ 724 ∧ Nat.Prime (k * sigma 724 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 724 = 1274  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_725 (_h1 : 1 ≤ 725) :
    ∃ k : ℕ, k ≤ 725 ∧ Nat.Prime (k * sigma 725 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 725 = 930  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_726 (_h1 : 1 ≤ 726) :
    ∃ k : ℕ, k ≤ 726 ∧ Nat.Prime (k * sigma 726 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 726 = 1596  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_727 (_h1 : 1 ≤ 727) :
    ∃ k : ℕ, k ≤ 727 ∧ Nat.Prime (k * sigma 727 + 1) := by
  refine ⟨9, by norm_num, ?_⟩
  have hs : sigma 727 = 728  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_728 (_h1 : 1 ≤ 728) :
    ∃ k : ℕ, k ≤ 728 ∧ Nat.Prime (k * sigma 728 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 728 = 1680  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_729 (_h1 : 1 ≤ 729) :
    ∃ k : ℕ, k ≤ 729 ∧ Nat.Prime (k * sigma 729 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 729 = 1093  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_730 (_h1 : 1 ≤ 730) :
    ∃ k : ℕ, k ≤ 730 ∧ Nat.Prime (k * sigma 730 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 730 = 1332  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_731 (_h1 : 1 ≤ 731) :
    ∃ k : ℕ, k ≤ 731 ∧ Nat.Prime (k * sigma 731 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 731 = 792  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_732 (_h1 : 1 ≤ 732) :
    ∃ k : ℕ, k ≤ 732 ∧ Nat.Prime (k * sigma 732 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 732 = 1736  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_733 (_h1 : 1 ≤ 733) :
    ∃ k : ℕ, k ≤ 733 ∧ Nat.Prime (k * sigma 733 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 733 = 734  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_734 (_h1 : 1 ≤ 734) :
    ∃ k : ℕ, k ≤ 734 ∧ Nat.Prime (k * sigma 734 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 734 = 1104  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_735 (_h1 : 1 ≤ 735) :
    ∃ k : ℕ, k ≤ 735 ∧ Nat.Prime (k * sigma 735 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 735 = 1368  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_736 (_h1 : 1 ≤ 736) :
    ∃ k : ℕ, k ≤ 736 ∧ Nat.Prime (k * sigma 736 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 736 = 1512  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_737 (_h1 : 1 ≤ 737) :
    ∃ k : ℕ, k ≤ 737 ∧ Nat.Prime (k * sigma 737 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have hs : sigma 737 = 816  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_738 (_h1 : 1 ≤ 738) :
    ∃ k : ℕ, k ≤ 738 ∧ Nat.Prime (k * sigma 738 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 738 = 1638  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_739 (_h1 : 1 ≤ 739) :
    ∃ k : ℕ, k ≤ 739 ∧ Nat.Prime (k * sigma 739 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 739 = 740  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_740 (_h1 : 1 ≤ 740) :
    ∃ k : ℕ, k ≤ 740 ∧ Nat.Prime (k * sigma 740 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 740 = 1596  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_741 (_h1 : 1 ≤ 741) :
    ∃ k : ℕ, k ≤ 741 ∧ Nat.Prime (k * sigma 741 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 741 = 1120  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_742 (_h1 : 1 ≤ 742) :
    ∃ k : ℕ, k ≤ 742 ∧ Nat.Prime (k * sigma 742 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 742 = 1296  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_743 (_h1 : 1 ≤ 743) :
    ∃ k : ℕ, k ≤ 743 ∧ Nat.Prime (k * sigma 743 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 743 = 744  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_744 (_h1 : 1 ≤ 744) :
    ∃ k : ℕ, k ≤ 744 ∧ Nat.Prime (k * sigma 744 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 744 = 1920  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_745 (_h1 : 1 ≤ 745) :
    ∃ k : ℕ, k ≤ 745 ∧ Nat.Prime (k * sigma 745 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 745 = 900  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_746 (_h1 : 1 ≤ 746) :
    ∃ k : ℕ, k ≤ 746 ∧ Nat.Prime (k * sigma 746 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 746 = 1122  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_747 (_h1 : 1 ≤ 747) :
    ∃ k : ℕ, k ≤ 747 ∧ Nat.Prime (k * sigma 747 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 747 = 1092  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_748 (_h1 : 1 ≤ 748) :
    ∃ k : ℕ, k ≤ 748 ∧ Nat.Prime (k * sigma 748 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 748 = 1512  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_749 (_h1 : 1 ≤ 749) :
    ∃ k : ℕ, k ≤ 749 ∧ Nat.Prime (k * sigma 749 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 749 = 864  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_750 (_h1 : 1 ≤ 750) :
    ∃ k : ℕ, k ≤ 750 ∧ Nat.Prime (k * sigma 750 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 750 = 1872  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_751 (_h1 : 1 ≤ 751) :
    ∃ k : ℕ, k ≤ 751 ∧ Nat.Prime (k * sigma 751 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 751 = 752  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_752 (_h1 : 1 ≤ 752) :
    ∃ k : ℕ, k ≤ 752 ∧ Nat.Prime (k * sigma 752 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 752 = 1488  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_753 (_h1 : 1 ≤ 753) :
    ∃ k : ℕ, k ≤ 753 ∧ Nat.Prime (k * sigma 753 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 753 = 1008  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_754 (_h1 : 1 ≤ 754) :
    ∃ k : ℕ, k ≤ 754 ∧ Nat.Prime (k * sigma 754 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 754 = 1260  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_755 (_h1 : 1 ≤ 755) :
    ∃ k : ℕ, k ≤ 755 ∧ Nat.Prime (k * sigma 755 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 755 = 912  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_756 (_h1 : 1 ≤ 756) :
    ∃ k : ℕ, k ≤ 756 ∧ Nat.Prime (k * sigma 756 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 756 = 2240  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_757 (_h1 : 1 ≤ 757) :
    ∃ k : ℕ, k ≤ 757 ∧ Nat.Prime (k * sigma 757 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 757 = 758  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_758 (_h1 : 1 ≤ 758) :
    ∃ k : ℕ, k ≤ 758 ∧ Nat.Prime (k * sigma 758 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 758 = 1140  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_759 (_h1 : 1 ≤ 759) :
    ∃ k : ℕ, k ≤ 759 ∧ Nat.Prime (k * sigma 759 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 759 = 1152  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_760 (_h1 : 1 ≤ 760) :
    ∃ k : ℕ, k ≤ 760 ∧ Nat.Prime (k * sigma 760 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 760 = 1800  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_761 (_h1 : 1 ≤ 761) :
    ∃ k : ℕ, k ≤ 761 ∧ Nat.Prime (k * sigma 761 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 761 = 762  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_762 (_h1 : 1 ≤ 762) :
    ∃ k : ℕ, k ≤ 762 ∧ Nat.Prime (k * sigma 762 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 762 = 1536  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_763 (_h1 : 1 ≤ 763) :
    ∃ k : ℕ, k ≤ 763 ∧ Nat.Prime (k * sigma 763 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 763 = 880  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_764 (_h1 : 1 ≤ 764) :
    ∃ k : ℕ, k ≤ 764 ∧ Nat.Prime (k * sigma 764 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 764 = 1344  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_765 (_h1 : 1 ≤ 765) :
    ∃ k : ℕ, k ≤ 765 ∧ Nat.Prime (k * sigma 765 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 765 = 1404  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_766 (_h1 : 1 ≤ 766) :
    ∃ k : ℕ, k ≤ 766 ∧ Nat.Prime (k * sigma 766 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 766 = 1152  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_767 (_h1 : 1 ≤ 767) :
    ∃ k : ℕ, k ≤ 767 ∧ Nat.Prime (k * sigma 767 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 767 = 840  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_768 (_h1 : 1 ≤ 768) :
    ∃ k : ℕ, k ≤ 768 ∧ Nat.Prime (k * sigma 768 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 768 = 2044  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_769 (_h1 : 1 ≤ 769) :
    ∃ k : ℕ, k ≤ 769 ∧ Nat.Prime (k * sigma 769 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 769 = 770  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_770 (_h1 : 1 ≤ 770) :
    ∃ k : ℕ, k ≤ 770 ∧ Nat.Prime (k * sigma 770 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 770 = 1728  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_771 (_h1 : 1 ≤ 771) :
    ∃ k : ℕ, k ≤ 771 ∧ Nat.Prime (k * sigma 771 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 771 = 1032  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_772 (_h1 : 1 ≤ 772) :
    ∃ k : ℕ, k ≤ 772 ∧ Nat.Prime (k * sigma 772 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 772 = 1358  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_773 (_h1 : 1 ≤ 773) :
    ∃ k : ℕ, k ≤ 773 ∧ Nat.Prime (k * sigma 773 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 773 = 774  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_774 (_h1 : 1 ≤ 774) :
    ∃ k : ℕ, k ≤ 774 ∧ Nat.Prime (k * sigma 774 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 774 = 1716  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_775 (_h1 : 1 ≤ 775) :
    ∃ k : ℕ, k ≤ 775 ∧ Nat.Prime (k * sigma 775 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 775 = 992  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_776 (_h1 : 1 ≤ 776) :
    ∃ k : ℕ, k ≤ 776 ∧ Nat.Prime (k * sigma 776 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 776 = 1470  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_777 (_h1 : 1 ≤ 777) :
    ∃ k : ℕ, k ≤ 777 ∧ Nat.Prime (k * sigma 777 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 777 = 1216  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_778 (_h1 : 1 ≤ 778) :
    ∃ k : ℕ, k ≤ 778 ∧ Nat.Prime (k * sigma 778 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 778 = 1170  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_779 (_h1 : 1 ≤ 779) :
    ∃ k : ℕ, k ≤ 779 ∧ Nat.Prime (k * sigma 779 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 779 = 840  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_780 (_h1 : 1 ≤ 780) :
    ∃ k : ℕ, k ≤ 780 ∧ Nat.Prime (k * sigma 780 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 780 = 2352  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_781 (_h1 : 1 ≤ 781) :
    ∃ k : ℕ, k ≤ 781 ∧ Nat.Prime (k * sigma 781 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 781 = 864  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_782 (_h1 : 1 ≤ 782) :
    ∃ k : ℕ, k ≤ 782 ∧ Nat.Prime (k * sigma 782 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 782 = 1296  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_783 (_h1 : 1 ≤ 783) :
    ∃ k : ℕ, k ≤ 783 ∧ Nat.Prime (k * sigma 783 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 783 = 1200  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_784 (_h1 : 1 ≤ 784) :
    ∃ k : ℕ, k ≤ 784 ∧ Nat.Prime (k * sigma 784 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 784 = 1767  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_785 (_h1 : 1 ≤ 785) :
    ∃ k : ℕ, k ≤ 785 ∧ Nat.Prime (k * sigma 785 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 785 = 948  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_786 (_h1 : 1 ≤ 786) :
    ∃ k : ℕ, k ≤ 786 ∧ Nat.Prime (k * sigma 786 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 786 = 1584  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_787 (_h1 : 1 ≤ 787) :
    ∃ k : ℕ, k ≤ 787 ∧ Nat.Prime (k * sigma 787 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 787 = 788  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_788 (_h1 : 1 ≤ 788) :
    ∃ k : ℕ, k ≤ 788 ∧ Nat.Prime (k * sigma 788 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 788 = 1386  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_789 (_h1 : 1 ≤ 789) :
    ∃ k : ℕ, k ≤ 789 ∧ Nat.Prime (k * sigma 789 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 789 = 1056  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_790 (_h1 : 1 ≤ 790) :
    ∃ k : ℕ, k ≤ 790 ∧ Nat.Prime (k * sigma 790 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 790 = 1440  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_791 (_h1 : 1 ≤ 791) :
    ∃ k : ℕ, k ≤ 791 ∧ Nat.Prime (k * sigma 791 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 791 = 912  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_792 (_h1 : 1 ≤ 792) :
    ∃ k : ℕ, k ≤ 792 ∧ Nat.Prime (k * sigma 792 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 792 = 2340  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_793 (_h1 : 1 ≤ 793) :
    ∃ k : ℕ, k ≤ 793 ∧ Nat.Prime (k * sigma 793 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 793 = 868  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_794 (_h1 : 1 ≤ 794) :
    ∃ k : ℕ, k ≤ 794 ∧ Nat.Prime (k * sigma 794 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 794 = 1194  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_795 (_h1 : 1 ≤ 795) :
    ∃ k : ℕ, k ≤ 795 ∧ Nat.Prime (k * sigma 795 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 795 = 1296  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_796 (_h1 : 1 ≤ 796) :
    ∃ k : ℕ, k ≤ 796 ∧ Nat.Prime (k * sigma 796 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 796 = 1400  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_797 (_h1 : 1 ≤ 797) :
    ∃ k : ℕ, k ≤ 797 ∧ Nat.Prime (k * sigma 797 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 797 = 798  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_798 (_h1 : 1 ≤ 798) :
    ∃ k : ℕ, k ≤ 798 ∧ Nat.Prime (k * sigma 798 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 798 = 1920  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_799 (_h1 : 1 ≤ 799) :
    ∃ k : ℕ, k ≤ 799 ∧ Nat.Prime (k * sigma 799 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 799 = 864  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_800 (_h1 : 1 ≤ 800) :
    ∃ k : ℕ, k ≤ 800 ∧ Nat.Prime (k * sigma 800 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 800 = 1953  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_801 (_h1 : 1 ≤ 801) :
    ∃ k : ℕ, k ≤ 801 ∧ Nat.Prime (k * sigma 801 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 801 = 1170  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_802 (_h1 : 1 ≤ 802) :
    ∃ k : ℕ, k ≤ 802 ∧ Nat.Prime (k * sigma 802 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 802 = 1206  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_803 (_h1 : 1 ≤ 803) :
    ∃ k : ℕ, k ≤ 803 ∧ Nat.Prime (k * sigma 803 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 803 = 888  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_804 (_h1 : 1 ≤ 804) :
    ∃ k : ℕ, k ≤ 804 ∧ Nat.Prime (k * sigma 804 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 804 = 1904  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_805 (_h1 : 1 ≤ 805) :
    ∃ k : ℕ, k ≤ 805 ∧ Nat.Prime (k * sigma 805 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 805 = 1152  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_806 (_h1 : 1 ≤ 806) :
    ∃ k : ℕ, k ≤ 806 ∧ Nat.Prime (k * sigma 806 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 806 = 1344  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_807 (_h1 : 1 ≤ 807) :
    ∃ k : ℕ, k ≤ 807 ∧ Nat.Prime (k * sigma 807 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 807 = 1080  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_808 (_h1 : 1 ≤ 808) :
    ∃ k : ℕ, k ≤ 808 ∧ Nat.Prime (k * sigma 808 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 808 = 1530  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_809 (_h1 : 1 ≤ 809) :
    ∃ k : ℕ, k ≤ 809 ∧ Nat.Prime (k * sigma 809 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 809 = 810  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_810 (_h1 : 1 ≤ 810) :
    ∃ k : ℕ, k ≤ 810 ∧ Nat.Prime (k * sigma 810 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 810 = 2178  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_811 (_h1 : 1 ≤ 811) :
    ∃ k : ℕ, k ≤ 811 ∧ Nat.Prime (k * sigma 811 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 811 = 812  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_812 (_h1 : 1 ≤ 812) :
    ∃ k : ℕ, k ≤ 812 ∧ Nat.Prime (k * sigma 812 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 812 = 1680  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_813 (_h1 : 1 ≤ 813) :
    ∃ k : ℕ, k ≤ 813 ∧ Nat.Prime (k * sigma 813 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 813 = 1088  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_814 (_h1 : 1 ≤ 814) :
    ∃ k : ℕ, k ≤ 814 ∧ Nat.Prime (k * sigma 814 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 814 = 1368  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_815 (_h1 : 1 ≤ 815) :
    ∃ k : ℕ, k ≤ 815 ∧ Nat.Prime (k * sigma 815 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 815 = 984  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_816 (_h1 : 1 ≤ 816) :
    ∃ k : ℕ, k ≤ 816 ∧ Nat.Prime (k * sigma 816 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 816 = 2232  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_817 (_h1 : 1 ≤ 817) :
    ∃ k : ℕ, k ≤ 817 ∧ Nat.Prime (k * sigma 817 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 817 = 880  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_818 (_h1 : 1 ≤ 818) :
    ∃ k : ℕ, k ≤ 818 ∧ Nat.Prime (k * sigma 818 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 818 = 1230  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_819 (_h1 : 1 ≤ 819) :
    ∃ k : ℕ, k ≤ 819 ∧ Nat.Prime (k * sigma 819 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 819 = 1456  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_820 (_h1 : 1 ≤ 820) :
    ∃ k : ℕ, k ≤ 820 ∧ Nat.Prime (k * sigma 820 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 820 = 1764  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_821 (_h1 : 1 ≤ 821) :
    ∃ k : ℕ, k ≤ 821 ∧ Nat.Prime (k * sigma 821 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 821 = 822  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_822 (_h1 : 1 ≤ 822) :
    ∃ k : ℕ, k ≤ 822 ∧ Nat.Prime (k * sigma 822 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 822 = 1656  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_823 (_h1 : 1 ≤ 823) :
    ∃ k : ℕ, k ≤ 823 ∧ Nat.Prime (k * sigma 823 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 823 = 824  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_824 (_h1 : 1 ≤ 824) :
    ∃ k : ℕ, k ≤ 824 ∧ Nat.Prime (k * sigma 824 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 824 = 1560  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_825 (_h1 : 1 ≤ 825) :
    ∃ k : ℕ, k ≤ 825 ∧ Nat.Prime (k * sigma 825 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 825 = 1488  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_826 (_h1 : 1 ≤ 826) :
    ∃ k : ℕ, k ≤ 826 ∧ Nat.Prime (k * sigma 826 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 826 = 1440  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_827 (_h1 : 1 ≤ 827) :
    ∃ k : ℕ, k ≤ 827 ∧ Nat.Prime (k * sigma 827 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 827 = 828  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_828 (_h1 : 1 ≤ 828) :
    ∃ k : ℕ, k ≤ 828 ∧ Nat.Prime (k * sigma 828 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 828 = 2184  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_829 (_h1 : 1 ≤ 829) :
    ∃ k : ℕ, k ≤ 829 ∧ Nat.Prime (k * sigma 829 + 1) := by
  refine ⟨14, by norm_num, ?_⟩
  have hs : sigma 829 = 830  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_830 (_h1 : 1 ≤ 830) :
    ∃ k : ℕ, k ≤ 830 ∧ Nat.Prime (k * sigma 830 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 830 = 1512  := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num

private theorem block_681_705 (n : ℕ) (hlo : 681 ≤ n) (hhi : n ≤ 705) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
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
private theorem block_706_730 (n : ℕ) (hlo : 706 ≤ n) (hhi : n ≤ 730) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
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
private theorem block_731_755 (n : ℕ) (hlo : 731 ≤ n) (hhi : n ≤ 755) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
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
private theorem block_756_780 (n : ℕ) (hlo : 756 ≤ n) (hhi : n ≤ 780) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
  · exact exists_759 h0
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
private theorem block_781_805 (n : ℕ) (hlo : 781 ≤ n) (hhi : n ≤ 805) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
private theorem block_806_830 (n : ℕ) (hlo : 806 ≤ n) (hhi : n ≤ 830) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0

private theorem of_range (n : ℕ) (hlo : 681 ≤ n) (hN : n ≤ 830) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  rcases Nat.lt_or_ge n 706 with h706 | h706
  · exact block_681_705 n hlo (Nat.lt_succ_iff.mp h706) h0
  rcases Nat.lt_or_ge n 731 with h731 | h731
  · exact block_706_730 n h706 (Nat.lt_succ_iff.mp h731) h0
  rcases Nat.lt_or_ge n 756 with h756 | h756
  · exact block_731_755 n h731 (Nat.lt_succ_iff.mp h756) h0
  rcases Nat.lt_or_ge n 781 with h781 | h781
  · exact block_756_780 n h756 (Nat.lt_succ_iff.mp h781) h0
  rcases Nat.lt_or_ge n 806 with h806 | h806
  · exact block_781_805 n h781 (Nat.lt_succ_iff.mp h806) h0
  exact block_806_830 n h806 hN h0

def H1 : Prop := ∀ n : ℕ, 680 < n → n ≤ 830 → 1 ≤ n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

def H2 : Prop := ∀ n : ℕ, 830 < n → 1 ≤ n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 681 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 830
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
