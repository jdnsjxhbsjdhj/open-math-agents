import OMAReductions.R_oeis_a391269_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391269.R1.H2.R1.H1.R1.H2.R1.H2.R1 at p = 850 (cases in [701, 850]). -/

namespace OMA.R_oeis_a391269_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a391269

private lemma gpf_eq (m p : ℕ) (fs : List ℕ) (hprod : fs.prod = m)
    (hprimes : ∀ q ∈ fs, q.Prime) (hmem : p ∈ fs) (hle : ∀ q ∈ fs, q ≤ p) :
    gpf m = p := by
  have hm0 : m ≠ 0 := by
    rw [← hprod]; exact List.prod_ne_zero (fun h => (hprimes 0 h).ne_zero rfl)
  have hpf : m.primeFactors = fs.toFinset := by
    ext q
    simp only [Nat.mem_primeFactors, List.mem_toFinset, ne_eq, hm0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hq, hd⟩
      exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq) (fun b hb => Nat.prime_iff.mp (hprimes b hb)) (hprod ▸ hd)
    · intro hq
      exact ⟨hprimes q hq, hprod ▸ List.dvd_prod hq⟩
  unfold gpf
  rw [hpf]
  exact le_antisymm (Finset.sup_le fun q hq => hle q (List.mem_toFinset.mp hq))
    (Finset.le_sup (f := id) (List.mem_toFinset.mpr hmem))



private theorem exists_701 (hp1 : Nat.Prime 701) (hp2 : Nat.Prime (2 * 701 + 1)) (hp3 : Nat.Prime (4 * 701 + 3)) (hp4 : Nat.Prime (8 * 701 + 7)) : ∃ j : ℕ, g^[j] (8 * 701 + 7) ≤ 701 :=
  absurd hp2 (by norm_num)
private theorem exists_702 (hp1 : Nat.Prime 702) (hp2 : Nat.Prime (2 * 702 + 1)) (hp3 : Nat.Prime (4 * 702 + 3)) (hp4 : Nat.Prime (8 * 702 + 7)) : ∃ j : ℕ, g^[j] (8 * 702 + 7) ≤ 702 :=
  absurd hp1 (by norm_num)
private theorem exists_703 (hp1 : Nat.Prime 703) (hp2 : Nat.Prime (2 * 703 + 1)) (hp3 : Nat.Prime (4 * 703 + 3)) (hp4 : Nat.Prime (8 * 703 + 7)) : ∃ j : ℕ, g^[j] (8 * 703 + 7) ≤ 703 :=
  absurd hp1 (by norm_num)
private theorem exists_704 (hp1 : Nat.Prime 704) (hp2 : Nat.Prime (2 * 704 + 1)) (hp3 : Nat.Prime (4 * 704 + 3)) (hp4 : Nat.Prime (8 * 704 + 7)) : ∃ j : ℕ, g^[j] (8 * 704 + 7) ≤ 704 :=
  absurd hp1 (by norm_num)
private theorem exists_705 (hp1 : Nat.Prime 705) (hp2 : Nat.Prime (2 * 705 + 1)) (hp3 : Nat.Prime (4 * 705 + 3)) (hp4 : Nat.Prime (8 * 705 + 7)) : ∃ j : ℕ, g^[j] (8 * 705 + 7) ≤ 705 :=
  absurd hp1 (by norm_num)
private theorem exists_706 (hp1 : Nat.Prime 706) (hp2 : Nat.Prime (2 * 706 + 1)) (hp3 : Nat.Prime (4 * 706 + 3)) (hp4 : Nat.Prime (8 * 706 + 7)) : ∃ j : ℕ, g^[j] (8 * 706 + 7) ≤ 706 :=
  absurd hp1 (by norm_num)
private theorem exists_707 (hp1 : Nat.Prime 707) (hp2 : Nat.Prime (2 * 707 + 1)) (hp3 : Nat.Prime (4 * 707 + 3)) (hp4 : Nat.Prime (8 * 707 + 7)) : ∃ j : ℕ, g^[j] (8 * 707 + 7) ≤ 707 :=
  absurd hp1 (by norm_num)
private theorem exists_708 (hp1 : Nat.Prime 708) (hp2 : Nat.Prime (2 * 708 + 1)) (hp3 : Nat.Prime (4 * 708 + 3)) (hp4 : Nat.Prime (8 * 708 + 7)) : ∃ j : ℕ, g^[j] (8 * 708 + 7) ≤ 708 :=
  absurd hp1 (by norm_num)
private theorem exists_709 (hp1 : Nat.Prime 709) (hp2 : Nat.Prime (2 * 709 + 1)) (hp3 : Nat.Prime (4 * 709 + 3)) (hp4 : Nat.Prime (8 * 709 + 7)) : ∃ j : ℕ, g^[j] (8 * 709 + 7) ≤ 709 :=
  absurd hp2 (by norm_num)
private theorem exists_710 (hp1 : Nat.Prime 710) (hp2 : Nat.Prime (2 * 710 + 1)) (hp3 : Nat.Prime (4 * 710 + 3)) (hp4 : Nat.Prime (8 * 710 + 7)) : ∃ j : ℕ, g^[j] (8 * 710 + 7) ≤ 710 :=
  absurd hp1 (by norm_num)
private theorem exists_711 (hp1 : Nat.Prime 711) (hp2 : Nat.Prime (2 * 711 + 1)) (hp3 : Nat.Prime (4 * 711 + 3)) (hp4 : Nat.Prime (8 * 711 + 7)) : ∃ j : ℕ, g^[j] (8 * 711 + 7) ≤ 711 :=
  absurd hp1 (by norm_num)
private theorem exists_712 (hp1 : Nat.Prime 712) (hp2 : Nat.Prime (2 * 712 + 1)) (hp3 : Nat.Prime (4 * 712 + 3)) (hp4 : Nat.Prime (8 * 712 + 7)) : ∃ j : ℕ, g^[j] (8 * 712 + 7) ≤ 712 :=
  absurd hp1 (by norm_num)
private theorem exists_713 (hp1 : Nat.Prime 713) (hp2 : Nat.Prime (2 * 713 + 1)) (hp3 : Nat.Prime (4 * 713 + 3)) (hp4 : Nat.Prime (8 * 713 + 7)) : ∃ j : ℕ, g^[j] (8 * 713 + 7) ≤ 713 :=
  absurd hp1 (by norm_num)
private theorem exists_714 (hp1 : Nat.Prime 714) (hp2 : Nat.Prime (2 * 714 + 1)) (hp3 : Nat.Prime (4 * 714 + 3)) (hp4 : Nat.Prime (8 * 714 + 7)) : ∃ j : ℕ, g^[j] (8 * 714 + 7) ≤ 714 :=
  absurd hp1 (by norm_num)
private theorem exists_715 (hp1 : Nat.Prime 715) (hp2 : Nat.Prime (2 * 715 + 1)) (hp3 : Nat.Prime (4 * 715 + 3)) (hp4 : Nat.Prime (8 * 715 + 7)) : ∃ j : ℕ, g^[j] (8 * 715 + 7) ≤ 715 :=
  absurd hp1 (by norm_num)
private theorem exists_716 (hp1 : Nat.Prime 716) (hp2 : Nat.Prime (2 * 716 + 1)) (hp3 : Nat.Prime (4 * 716 + 3)) (hp4 : Nat.Prime (8 * 716 + 7)) : ∃ j : ℕ, g^[j] (8 * 716 + 7) ≤ 716 :=
  absurd hp1 (by norm_num)
private theorem exists_717 (hp1 : Nat.Prime 717) (hp2 : Nat.Prime (2 * 717 + 1)) (hp3 : Nat.Prime (4 * 717 + 3)) (hp4 : Nat.Prime (8 * 717 + 7)) : ∃ j : ℕ, g^[j] (8 * 717 + 7) ≤ 717 :=
  absurd hp1 (by norm_num)
private theorem exists_718 (hp1 : Nat.Prime 718) (hp2 : Nat.Prime (2 * 718 + 1)) (hp3 : Nat.Prime (4 * 718 + 3)) (hp4 : Nat.Prime (8 * 718 + 7)) : ∃ j : ℕ, g^[j] (8 * 718 + 7) ≤ 718 :=
  absurd hp1 (by norm_num)
private theorem exists_719 (hp1 : Nat.Prime 719) (hp2 : Nat.Prime (2 * 719 + 1)) (hp3 : Nat.Prime (4 * 719 + 3)) (hp4 : Nat.Prime (8 * 719 + 7)) : ∃ j : ℕ, g^[j] (8 * 719 + 7) ≤ 719 :=
  absurd hp4 (by norm_num)
private theorem exists_720 (hp1 : Nat.Prime 720) (hp2 : Nat.Prime (2 * 720 + 1)) (hp3 : Nat.Prime (4 * 720 + 3)) (hp4 : Nat.Prime (8 * 720 + 7)) : ∃ j : ℕ, g^[j] (8 * 720 + 7) ≤ 720 :=
  absurd hp1 (by norm_num)
private theorem exists_721 (hp1 : Nat.Prime 721) (hp2 : Nat.Prime (2 * 721 + 1)) (hp3 : Nat.Prime (4 * 721 + 3)) (hp4 : Nat.Prime (8 * 721 + 7)) : ∃ j : ℕ, g^[j] (8 * 721 + 7) ≤ 721 :=
  absurd hp1 (by norm_num)
private theorem exists_722 (hp1 : Nat.Prime 722) (hp2 : Nat.Prime (2 * 722 + 1)) (hp3 : Nat.Prime (4 * 722 + 3)) (hp4 : Nat.Prime (8 * 722 + 7)) : ∃ j : ℕ, g^[j] (8 * 722 + 7) ≤ 722 :=
  absurd hp1 (by norm_num)
private theorem exists_723 (hp1 : Nat.Prime 723) (hp2 : Nat.Prime (2 * 723 + 1)) (hp3 : Nat.Prime (4 * 723 + 3)) (hp4 : Nat.Prime (8 * 723 + 7)) : ∃ j : ℕ, g^[j] (8 * 723 + 7) ≤ 723 :=
  absurd hp1 (by norm_num)
private theorem exists_724 (hp1 : Nat.Prime 724) (hp2 : Nat.Prime (2 * 724 + 1)) (hp3 : Nat.Prime (4 * 724 + 3)) (hp4 : Nat.Prime (8 * 724 + 7)) : ∃ j : ℕ, g^[j] (8 * 724 + 7) ≤ 724 :=
  absurd hp1 (by norm_num)
private theorem exists_725 (hp1 : Nat.Prime 725) (hp2 : Nat.Prime (2 * 725 + 1)) (hp3 : Nat.Prime (4 * 725 + 3)) (hp4 : Nat.Prime (8 * 725 + 7)) : ∃ j : ℕ, g^[j] (8 * 725 + 7) ≤ 725 :=
  absurd hp1 (by norm_num)
private theorem exists_726 (hp1 : Nat.Prime 726) (hp2 : Nat.Prime (2 * 726 + 1)) (hp3 : Nat.Prime (4 * 726 + 3)) (hp4 : Nat.Prime (8 * 726 + 7)) : ∃ j : ℕ, g^[j] (8 * 726 + 7) ≤ 726 :=
  absurd hp1 (by norm_num)
private theorem exists_727 (hp1 : Nat.Prime 727) (hp2 : Nat.Prime (2 * 727 + 1)) (hp3 : Nat.Prime (4 * 727 + 3)) (hp4 : Nat.Prime (8 * 727 + 7)) : ∃ j : ℕ, g^[j] (8 * 727 + 7) ≤ 727 :=
  absurd hp2 (by norm_num)
private theorem exists_728 (hp1 : Nat.Prime 728) (hp2 : Nat.Prime (2 * 728 + 1)) (hp3 : Nat.Prime (4 * 728 + 3)) (hp4 : Nat.Prime (8 * 728 + 7)) : ∃ j : ℕ, g^[j] (8 * 728 + 7) ≤ 728 :=
  absurd hp1 (by norm_num)
private theorem exists_729 (hp1 : Nat.Prime 729) (hp2 : Nat.Prime (2 * 729 + 1)) (hp3 : Nat.Prime (4 * 729 + 3)) (hp4 : Nat.Prime (8 * 729 + 7)) : ∃ j : ℕ, g^[j] (8 * 729 + 7) ≤ 729 :=
  absurd hp1 (by norm_num)
private theorem exists_730 (hp1 : Nat.Prime 730) (hp2 : Nat.Prime (2 * 730 + 1)) (hp3 : Nat.Prime (4 * 730 + 3)) (hp4 : Nat.Prime (8 * 730 + 7)) : ∃ j : ℕ, g^[j] (8 * 730 + 7) ≤ 730 :=
  absurd hp1 (by norm_num)
private theorem exists_731 (hp1 : Nat.Prime 731) (hp2 : Nat.Prime (2 * 731 + 1)) (hp3 : Nat.Prime (4 * 731 + 3)) (hp4 : Nat.Prime (8 * 731 + 7)) : ∃ j : ℕ, g^[j] (8 * 731 + 7) ≤ 731 :=
  absurd hp1 (by norm_num)
private theorem exists_732 (hp1 : Nat.Prime 732) (hp2 : Nat.Prime (2 * 732 + 1)) (hp3 : Nat.Prime (4 * 732 + 3)) (hp4 : Nat.Prime (8 * 732 + 7)) : ∃ j : ℕ, g^[j] (8 * 732 + 7) ≤ 732 :=
  absurd hp1 (by norm_num)
private theorem exists_733 (hp1 : Nat.Prime 733) (hp2 : Nat.Prime (2 * 733 + 1)) (hp3 : Nat.Prime (4 * 733 + 3)) (hp4 : Nat.Prime (8 * 733 + 7)) : ∃ j : ℕ, g^[j] (8 * 733 + 7) ≤ 733 :=
  absurd hp2 (by norm_num)
private theorem exists_734 (hp1 : Nat.Prime 734) (hp2 : Nat.Prime (2 * 734 + 1)) (hp3 : Nat.Prime (4 * 734 + 3)) (hp4 : Nat.Prime (8 * 734 + 7)) : ∃ j : ℕ, g^[j] (8 * 734 + 7) ≤ 734 :=
  absurd hp1 (by norm_num)
private theorem exists_735 (hp1 : Nat.Prime 735) (hp2 : Nat.Prime (2 * 735 + 1)) (hp3 : Nat.Prime (4 * 735 + 3)) (hp4 : Nat.Prime (8 * 735 + 7)) : ∃ j : ℕ, g^[j] (8 * 735 + 7) ≤ 735 :=
  absurd hp1 (by norm_num)
private theorem exists_736 (hp1 : Nat.Prime 736) (hp2 : Nat.Prime (2 * 736 + 1)) (hp3 : Nat.Prime (4 * 736 + 3)) (hp4 : Nat.Prime (8 * 736 + 7)) : ∃ j : ℕ, g^[j] (8 * 736 + 7) ≤ 736 :=
  absurd hp1 (by norm_num)
private theorem exists_737 (hp1 : Nat.Prime 737) (hp2 : Nat.Prime (2 * 737 + 1)) (hp3 : Nat.Prime (4 * 737 + 3)) (hp4 : Nat.Prime (8 * 737 + 7)) : ∃ j : ℕ, g^[j] (8 * 737 + 7) ≤ 737 :=
  absurd hp1 (by norm_num)
private theorem exists_738 (hp1 : Nat.Prime 738) (hp2 : Nat.Prime (2 * 738 + 1)) (hp3 : Nat.Prime (4 * 738 + 3)) (hp4 : Nat.Prime (8 * 738 + 7)) : ∃ j : ℕ, g^[j] (8 * 738 + 7) ≤ 738 :=
  absurd hp1 (by norm_num)
private theorem exists_739 (hp1 : Nat.Prime 739) (hp2 : Nat.Prime (2 * 739 + 1)) (hp3 : Nat.Prime (4 * 739 + 3)) (hp4 : Nat.Prime (8 * 739 + 7)) : ∃ j : ℕ, g^[j] (8 * 739 + 7) ≤ 739 :=
  absurd hp2 (by norm_num)
private theorem exists_740 (hp1 : Nat.Prime 740) (hp2 : Nat.Prime (2 * 740 + 1)) (hp3 : Nat.Prime (4 * 740 + 3)) (hp4 : Nat.Prime (8 * 740 + 7)) : ∃ j : ℕ, g^[j] (8 * 740 + 7) ≤ 740 :=
  absurd hp1 (by norm_num)
private theorem exists_741 (hp1 : Nat.Prime 741) (hp2 : Nat.Prime (2 * 741 + 1)) (hp3 : Nat.Prime (4 * 741 + 3)) (hp4 : Nat.Prime (8 * 741 + 7)) : ∃ j : ℕ, g^[j] (8 * 741 + 7) ≤ 741 :=
  absurd hp1 (by norm_num)
private theorem exists_742 (hp1 : Nat.Prime 742) (hp2 : Nat.Prime (2 * 742 + 1)) (hp3 : Nat.Prime (4 * 742 + 3)) (hp4 : Nat.Prime (8 * 742 + 7)) : ∃ j : ℕ, g^[j] (8 * 742 + 7) ≤ 742 :=
  absurd hp1 (by norm_num)
private theorem exists_743 (hp1 : Nat.Prime 743) (hp2 : Nat.Prime (2 * 743 + 1)) (hp3 : Nat.Prime (4 * 743 + 3)) (hp4 : Nat.Prime (8 * 743 + 7)) : ∃ j : ℕ, g^[j] (8 * 743 + 7) ≤ 743 :=
  absurd hp3 (by norm_num)
private theorem exists_744 (hp1 : Nat.Prime 744) (hp2 : Nat.Prime (2 * 744 + 1)) (hp3 : Nat.Prime (4 * 744 + 3)) (hp4 : Nat.Prime (8 * 744 + 7)) : ∃ j : ℕ, g^[j] (8 * 744 + 7) ≤ 744 :=
  absurd hp1 (by norm_num)
private theorem exists_745 (hp1 : Nat.Prime 745) (hp2 : Nat.Prime (2 * 745 + 1)) (hp3 : Nat.Prime (4 * 745 + 3)) (hp4 : Nat.Prime (8 * 745 + 7)) : ∃ j : ℕ, g^[j] (8 * 745 + 7) ≤ 745 :=
  absurd hp1 (by norm_num)
private theorem exists_746 (hp1 : Nat.Prime 746) (hp2 : Nat.Prime (2 * 746 + 1)) (hp3 : Nat.Prime (4 * 746 + 3)) (hp4 : Nat.Prime (8 * 746 + 7)) : ∃ j : ℕ, g^[j] (8 * 746 + 7) ≤ 746 :=
  absurd hp1 (by norm_num)
private theorem exists_747 (hp1 : Nat.Prime 747) (hp2 : Nat.Prime (2 * 747 + 1)) (hp3 : Nat.Prime (4 * 747 + 3)) (hp4 : Nat.Prime (8 * 747 + 7)) : ∃ j : ℕ, g^[j] (8 * 747 + 7) ≤ 747 :=
  absurd hp1 (by norm_num)
private theorem exists_748 (hp1 : Nat.Prime 748) (hp2 : Nat.Prime (2 * 748 + 1)) (hp3 : Nat.Prime (4 * 748 + 3)) (hp4 : Nat.Prime (8 * 748 + 7)) : ∃ j : ℕ, g^[j] (8 * 748 + 7) ≤ 748 :=
  absurd hp1 (by norm_num)
private theorem exists_749 (hp1 : Nat.Prime 749) (hp2 : Nat.Prime (2 * 749 + 1)) (hp3 : Nat.Prime (4 * 749 + 3)) (hp4 : Nat.Prime (8 * 749 + 7)) : ∃ j : ℕ, g^[j] (8 * 749 + 7) ≤ 749 :=
  absurd hp1 (by norm_num)
private theorem exists_750 (hp1 : Nat.Prime 750) (hp2 : Nat.Prime (2 * 750 + 1)) (hp3 : Nat.Prime (4 * 750 + 3)) (hp4 : Nat.Prime (8 * 750 + 7)) : ∃ j : ℕ, g^[j] (8 * 750 + 7) ≤ 750 :=
  absurd hp1 (by norm_num)
private theorem exists_751 (hp1 : Nat.Prime 751) (hp2 : Nat.Prime (2 * 751 + 1)) (hp3 : Nat.Prime (4 * 751 + 3)) (hp4 : Nat.Prime (8 * 751 + 7)) : ∃ j : ℕ, g^[j] (8 * 751 + 7) ≤ 751 :=
  absurd hp2 (by norm_num)
private theorem exists_752 (hp1 : Nat.Prime 752) (hp2 : Nat.Prime (2 * 752 + 1)) (hp3 : Nat.Prime (4 * 752 + 3)) (hp4 : Nat.Prime (8 * 752 + 7)) : ∃ j : ℕ, g^[j] (8 * 752 + 7) ≤ 752 :=
  absurd hp1 (by norm_num)
private theorem exists_753 (hp1 : Nat.Prime 753) (hp2 : Nat.Prime (2 * 753 + 1)) (hp3 : Nat.Prime (4 * 753 + 3)) (hp4 : Nat.Prime (8 * 753 + 7)) : ∃ j : ℕ, g^[j] (8 * 753 + 7) ≤ 753 :=
  absurd hp1 (by norm_num)
private theorem exists_754 (hp1 : Nat.Prime 754) (hp2 : Nat.Prime (2 * 754 + 1)) (hp3 : Nat.Prime (4 * 754 + 3)) (hp4 : Nat.Prime (8 * 754 + 7)) : ∃ j : ℕ, g^[j] (8 * 754 + 7) ≤ 754 :=
  absurd hp1 (by norm_num)
private theorem exists_755 (hp1 : Nat.Prime 755) (hp2 : Nat.Prime (2 * 755 + 1)) (hp3 : Nat.Prime (4 * 755 + 3)) (hp4 : Nat.Prime (8 * 755 + 7)) : ∃ j : ℕ, g^[j] (8 * 755 + 7) ≤ 755 :=
  absurd hp1 (by norm_num)
private theorem exists_756 (hp1 : Nat.Prime 756) (hp2 : Nat.Prime (2 * 756 + 1)) (hp3 : Nat.Prime (4 * 756 + 3)) (hp4 : Nat.Prime (8 * 756 + 7)) : ∃ j : ℕ, g^[j] (8 * 756 + 7) ≤ 756 :=
  absurd hp1 (by norm_num)
private theorem exists_757 (hp1 : Nat.Prime 757) (hp2 : Nat.Prime (2 * 757 + 1)) (hp3 : Nat.Prime (4 * 757 + 3)) (hp4 : Nat.Prime (8 * 757 + 7)) : ∃ j : ℕ, g^[j] (8 * 757 + 7) ≤ 757 :=
  absurd hp2 (by norm_num)
private theorem exists_758 (hp1 : Nat.Prime 758) (hp2 : Nat.Prime (2 * 758 + 1)) (hp3 : Nat.Prime (4 * 758 + 3)) (hp4 : Nat.Prime (8 * 758 + 7)) : ∃ j : ℕ, g^[j] (8 * 758 + 7) ≤ 758 :=
  absurd hp1 (by norm_num)
private theorem exists_759 (hp1 : Nat.Prime 759) (hp2 : Nat.Prime (2 * 759 + 1)) (hp3 : Nat.Prime (4 * 759 + 3)) (hp4 : Nat.Prime (8 * 759 + 7)) : ∃ j : ℕ, g^[j] (8 * 759 + 7) ≤ 759 :=
  absurd hp1 (by norm_num)
private theorem exists_760 (hp1 : Nat.Prime 760) (hp2 : Nat.Prime (2 * 760 + 1)) (hp3 : Nat.Prime (4 * 760 + 3)) (hp4 : Nat.Prime (8 * 760 + 7)) : ∃ j : ℕ, g^[j] (8 * 760 + 7) ≤ 760 :=
  absurd hp1 (by norm_num)
private theorem exists_761 (hp1 : Nat.Prime 761) (hp2 : Nat.Prime (2 * 761 + 1)) (hp3 : Nat.Prime (4 * 761 + 3)) (hp4 : Nat.Prime (8 * 761 + 7)) : ∃ j : ℕ, g^[j] (8 * 761 + 7) ≤ 761 :=
  absurd hp3 (by norm_num)
private theorem exists_762 (hp1 : Nat.Prime 762) (hp2 : Nat.Prime (2 * 762 + 1)) (hp3 : Nat.Prime (4 * 762 + 3)) (hp4 : Nat.Prime (8 * 762 + 7)) : ∃ j : ℕ, g^[j] (8 * 762 + 7) ≤ 762 :=
  absurd hp1 (by norm_num)
private theorem exists_763 (hp1 : Nat.Prime 763) (hp2 : Nat.Prime (2 * 763 + 1)) (hp3 : Nat.Prime (4 * 763 + 3)) (hp4 : Nat.Prime (8 * 763 + 7)) : ∃ j : ℕ, g^[j] (8 * 763 + 7) ≤ 763 :=
  absurd hp1 (by norm_num)
private theorem exists_764 (hp1 : Nat.Prime 764) (hp2 : Nat.Prime (2 * 764 + 1)) (hp3 : Nat.Prime (4 * 764 + 3)) (hp4 : Nat.Prime (8 * 764 + 7)) : ∃ j : ℕ, g^[j] (8 * 764 + 7) ≤ 764 :=
  absurd hp1 (by norm_num)
private theorem exists_765 (hp1 : Nat.Prime 765) (hp2 : Nat.Prime (2 * 765 + 1)) (hp3 : Nat.Prime (4 * 765 + 3)) (hp4 : Nat.Prime (8 * 765 + 7)) : ∃ j : ℕ, g^[j] (8 * 765 + 7) ≤ 765 :=
  absurd hp1 (by norm_num)
private theorem exists_766 (hp1 : Nat.Prime 766) (hp2 : Nat.Prime (2 * 766 + 1)) (hp3 : Nat.Prime (4 * 766 + 3)) (hp4 : Nat.Prime (8 * 766 + 7)) : ∃ j : ℕ, g^[j] (8 * 766 + 7) ≤ 766 :=
  absurd hp1 (by norm_num)
private theorem exists_767 (hp1 : Nat.Prime 767) (hp2 : Nat.Prime (2 * 767 + 1)) (hp3 : Nat.Prime (4 * 767 + 3)) (hp4 : Nat.Prime (8 * 767 + 7)) : ∃ j : ℕ, g^[j] (8 * 767 + 7) ≤ 767 :=
  absurd hp1 (by norm_num)
private theorem exists_768 (hp1 : Nat.Prime 768) (hp2 : Nat.Prime (2 * 768 + 1)) (hp3 : Nat.Prime (4 * 768 + 3)) (hp4 : Nat.Prime (8 * 768 + 7)) : ∃ j : ℕ, g^[j] (8 * 768 + 7) ≤ 768 :=
  absurd hp1 (by norm_num)
private theorem exists_769 (hp1 : Nat.Prime 769) (hp2 : Nat.Prime (2 * 769 + 1)) (hp3 : Nat.Prime (4 * 769 + 3)) (hp4 : Nat.Prime (8 * 769 + 7)) : ∃ j : ℕ, g^[j] (8 * 769 + 7) ≤ 769 :=
  absurd hp2 (by norm_num)
private theorem exists_770 (hp1 : Nat.Prime 770) (hp2 : Nat.Prime (2 * 770 + 1)) (hp3 : Nat.Prime (4 * 770 + 3)) (hp4 : Nat.Prime (8 * 770 + 7)) : ∃ j : ℕ, g^[j] (8 * 770 + 7) ≤ 770 :=
  absurd hp1 (by norm_num)
private theorem exists_771 (hp1 : Nat.Prime 771) (hp2 : Nat.Prime (2 * 771 + 1)) (hp3 : Nat.Prime (4 * 771 + 3)) (hp4 : Nat.Prime (8 * 771 + 7)) : ∃ j : ℕ, g^[j] (8 * 771 + 7) ≤ 771 :=
  absurd hp1 (by norm_num)
private theorem exists_772 (hp1 : Nat.Prime 772) (hp2 : Nat.Prime (2 * 772 + 1)) (hp3 : Nat.Prime (4 * 772 + 3)) (hp4 : Nat.Prime (8 * 772 + 7)) : ∃ j : ℕ, g^[j] (8 * 772 + 7) ≤ 772 :=
  absurd hp1 (by norm_num)
private theorem exists_773 (hp1 : Nat.Prime 773) (hp2 : Nat.Prime (2 * 773 + 1)) (hp3 : Nat.Prime (4 * 773 + 3)) (hp4 : Nat.Prime (8 * 773 + 7)) : ∃ j : ℕ, g^[j] (8 * 773 + 7) ≤ 773 :=
  absurd hp2 (by norm_num)
private theorem exists_774 (hp1 : Nat.Prime 774) (hp2 : Nat.Prime (2 * 774 + 1)) (hp3 : Nat.Prime (4 * 774 + 3)) (hp4 : Nat.Prime (8 * 774 + 7)) : ∃ j : ℕ, g^[j] (8 * 774 + 7) ≤ 774 :=
  absurd hp1 (by norm_num)
private theorem exists_775 (hp1 : Nat.Prime 775) (hp2 : Nat.Prime (2 * 775 + 1)) (hp3 : Nat.Prime (4 * 775 + 3)) (hp4 : Nat.Prime (8 * 775 + 7)) : ∃ j : ℕ, g^[j] (8 * 775 + 7) ≤ 775 :=
  absurd hp1 (by norm_num)
private theorem exists_776 (hp1 : Nat.Prime 776) (hp2 : Nat.Prime (2 * 776 + 1)) (hp3 : Nat.Prime (4 * 776 + 3)) (hp4 : Nat.Prime (8 * 776 + 7)) : ∃ j : ℕ, g^[j] (8 * 776 + 7) ≤ 776 :=
  absurd hp1 (by norm_num)
private theorem exists_777 (hp1 : Nat.Prime 777) (hp2 : Nat.Prime (2 * 777 + 1)) (hp3 : Nat.Prime (4 * 777 + 3)) (hp4 : Nat.Prime (8 * 777 + 7)) : ∃ j : ℕ, g^[j] (8 * 777 + 7) ≤ 777 :=
  absurd hp1 (by norm_num)
private theorem exists_778 (hp1 : Nat.Prime 778) (hp2 : Nat.Prime (2 * 778 + 1)) (hp3 : Nat.Prime (4 * 778 + 3)) (hp4 : Nat.Prime (8 * 778 + 7)) : ∃ j : ℕ, g^[j] (8 * 778 + 7) ≤ 778 :=
  absurd hp1 (by norm_num)
private theorem exists_779 (hp1 : Nat.Prime 779) (hp2 : Nat.Prime (2 * 779 + 1)) (hp3 : Nat.Prime (4 * 779 + 3)) (hp4 : Nat.Prime (8 * 779 + 7)) : ∃ j : ℕ, g^[j] (8 * 779 + 7) ≤ 779 :=
  absurd hp1 (by norm_num)
private theorem exists_780 (hp1 : Nat.Prime 780) (hp2 : Nat.Prime (2 * 780 + 1)) (hp3 : Nat.Prime (4 * 780 + 3)) (hp4 : Nat.Prime (8 * 780 + 7)) : ∃ j : ℕ, g^[j] (8 * 780 + 7) ≤ 780 :=
  absurd hp1 (by norm_num)
private theorem exists_781 (hp1 : Nat.Prime 781) (hp2 : Nat.Prime (2 * 781 + 1)) (hp3 : Nat.Prime (4 * 781 + 3)) (hp4 : Nat.Prime (8 * 781 + 7)) : ∃ j : ℕ, g^[j] (8 * 781 + 7) ≤ 781 :=
  absurd hp1 (by norm_num)
private theorem exists_782 (hp1 : Nat.Prime 782) (hp2 : Nat.Prime (2 * 782 + 1)) (hp3 : Nat.Prime (4 * 782 + 3)) (hp4 : Nat.Prime (8 * 782 + 7)) : ∃ j : ℕ, g^[j] (8 * 782 + 7) ≤ 782 :=
  absurd hp1 (by norm_num)
private theorem exists_783 (hp1 : Nat.Prime 783) (hp2 : Nat.Prime (2 * 783 + 1)) (hp3 : Nat.Prime (4 * 783 + 3)) (hp4 : Nat.Prime (8 * 783 + 7)) : ∃ j : ℕ, g^[j] (8 * 783 + 7) ≤ 783 :=
  absurd hp1 (by norm_num)
private theorem exists_784 (hp1 : Nat.Prime 784) (hp2 : Nat.Prime (2 * 784 + 1)) (hp3 : Nat.Prime (4 * 784 + 3)) (hp4 : Nat.Prime (8 * 784 + 7)) : ∃ j : ℕ, g^[j] (8 * 784 + 7) ≤ 784 :=
  absurd hp1 (by norm_num)
private theorem exists_785 (hp1 : Nat.Prime 785) (hp2 : Nat.Prime (2 * 785 + 1)) (hp3 : Nat.Prime (4 * 785 + 3)) (hp4 : Nat.Prime (8 * 785 + 7)) : ∃ j : ℕ, g^[j] (8 * 785 + 7) ≤ 785 :=
  absurd hp1 (by norm_num)
private theorem exists_786 (hp1 : Nat.Prime 786) (hp2 : Nat.Prime (2 * 786 + 1)) (hp3 : Nat.Prime (4 * 786 + 3)) (hp4 : Nat.Prime (8 * 786 + 7)) : ∃ j : ℕ, g^[j] (8 * 786 + 7) ≤ 786 :=
  absurd hp1 (by norm_num)
private theorem exists_787 (hp1 : Nat.Prime 787) (hp2 : Nat.Prime (2 * 787 + 1)) (hp3 : Nat.Prime (4 * 787 + 3)) (hp4 : Nat.Prime (8 * 787 + 7)) : ∃ j : ℕ, g^[j] (8 * 787 + 7) ≤ 787 :=
  absurd hp2 (by norm_num)
private theorem exists_788 (hp1 : Nat.Prime 788) (hp2 : Nat.Prime (2 * 788 + 1)) (hp3 : Nat.Prime (4 * 788 + 3)) (hp4 : Nat.Prime (8 * 788 + 7)) : ∃ j : ℕ, g^[j] (8 * 788 + 7) ≤ 788 :=
  absurd hp1 (by norm_num)
private theorem exists_789 (hp1 : Nat.Prime 789) (hp2 : Nat.Prime (2 * 789 + 1)) (hp3 : Nat.Prime (4 * 789 + 3)) (hp4 : Nat.Prime (8 * 789 + 7)) : ∃ j : ℕ, g^[j] (8 * 789 + 7) ≤ 789 :=
  absurd hp1 (by norm_num)
private theorem exists_790 (hp1 : Nat.Prime 790) (hp2 : Nat.Prime (2 * 790 + 1)) (hp3 : Nat.Prime (4 * 790 + 3)) (hp4 : Nat.Prime (8 * 790 + 7)) : ∃ j : ℕ, g^[j] (8 * 790 + 7) ≤ 790 :=
  absurd hp1 (by norm_num)
private theorem exists_791 (hp1 : Nat.Prime 791) (hp2 : Nat.Prime (2 * 791 + 1)) (hp3 : Nat.Prime (4 * 791 + 3)) (hp4 : Nat.Prime (8 * 791 + 7)) : ∃ j : ℕ, g^[j] (8 * 791 + 7) ≤ 791 :=
  absurd hp1 (by norm_num)
private theorem exists_792 (hp1 : Nat.Prime 792) (hp2 : Nat.Prime (2 * 792 + 1)) (hp3 : Nat.Prime (4 * 792 + 3)) (hp4 : Nat.Prime (8 * 792 + 7)) : ∃ j : ℕ, g^[j] (8 * 792 + 7) ≤ 792 :=
  absurd hp1 (by norm_num)
private theorem exists_793 (hp1 : Nat.Prime 793) (hp2 : Nat.Prime (2 * 793 + 1)) (hp3 : Nat.Prime (4 * 793 + 3)) (hp4 : Nat.Prime (8 * 793 + 7)) : ∃ j : ℕ, g^[j] (8 * 793 + 7) ≤ 793 :=
  absurd hp1 (by norm_num)
private theorem exists_794 (hp1 : Nat.Prime 794) (hp2 : Nat.Prime (2 * 794 + 1)) (hp3 : Nat.Prime (4 * 794 + 3)) (hp4 : Nat.Prime (8 * 794 + 7)) : ∃ j : ℕ, g^[j] (8 * 794 + 7) ≤ 794 :=
  absurd hp1 (by norm_num)
private theorem exists_795 (hp1 : Nat.Prime 795) (hp2 : Nat.Prime (2 * 795 + 1)) (hp3 : Nat.Prime (4 * 795 + 3)) (hp4 : Nat.Prime (8 * 795 + 7)) : ∃ j : ℕ, g^[j] (8 * 795 + 7) ≤ 795 :=
  absurd hp1 (by norm_num)
private theorem exists_796 (hp1 : Nat.Prime 796) (hp2 : Nat.Prime (2 * 796 + 1)) (hp3 : Nat.Prime (4 * 796 + 3)) (hp4 : Nat.Prime (8 * 796 + 7)) : ∃ j : ℕ, g^[j] (8 * 796 + 7) ≤ 796 :=
  absurd hp1 (by norm_num)
private theorem exists_797 (hp1 : Nat.Prime 797) (hp2 : Nat.Prime (2 * 797 + 1)) (hp3 : Nat.Prime (4 * 797 + 3)) (hp4 : Nat.Prime (8 * 797 + 7)) : ∃ j : ℕ, g^[j] (8 * 797 + 7) ≤ 797 :=
  absurd hp2 (by norm_num)
private theorem exists_798 (hp1 : Nat.Prime 798) (hp2 : Nat.Prime (2 * 798 + 1)) (hp3 : Nat.Prime (4 * 798 + 3)) (hp4 : Nat.Prime (8 * 798 + 7)) : ∃ j : ℕ, g^[j] (8 * 798 + 7) ≤ 798 :=
  absurd hp1 (by norm_num)
private theorem exists_799 (hp1 : Nat.Prime 799) (hp2 : Nat.Prime (2 * 799 + 1)) (hp3 : Nat.Prime (4 * 799 + 3)) (hp4 : Nat.Prime (8 * 799 + 7)) : ∃ j : ℕ, g^[j] (8 * 799 + 7) ≤ 799 :=
  absurd hp1 (by norm_num)
private theorem exists_800 (hp1 : Nat.Prime 800) (hp2 : Nat.Prime (2 * 800 + 1)) (hp3 : Nat.Prime (4 * 800 + 3)) (hp4 : Nat.Prime (8 * 800 + 7)) : ∃ j : ℕ, g^[j] (8 * 800 + 7) ≤ 800 :=
  absurd hp1 (by norm_num)
private theorem exists_801 (hp1 : Nat.Prime 801) (hp2 : Nat.Prime (2 * 801 + 1)) (hp3 : Nat.Prime (4 * 801 + 3)) (hp4 : Nat.Prime (8 * 801 + 7)) : ∃ j : ℕ, g^[j] (8 * 801 + 7) ≤ 801 :=
  absurd hp1 (by norm_num)
private theorem exists_802 (hp1 : Nat.Prime 802) (hp2 : Nat.Prime (2 * 802 + 1)) (hp3 : Nat.Prime (4 * 802 + 3)) (hp4 : Nat.Prime (8 * 802 + 7)) : ∃ j : ℕ, g^[j] (8 * 802 + 7) ≤ 802 :=
  absurd hp1 (by norm_num)
private theorem exists_803 (hp1 : Nat.Prime 803) (hp2 : Nat.Prime (2 * 803 + 1)) (hp3 : Nat.Prime (4 * 803 + 3)) (hp4 : Nat.Prime (8 * 803 + 7)) : ∃ j : ℕ, g^[j] (8 * 803 + 7) ≤ 803 :=
  absurd hp1 (by norm_num)
private theorem exists_804 (hp1 : Nat.Prime 804) (hp2 : Nat.Prime (2 * 804 + 1)) (hp3 : Nat.Prime (4 * 804 + 3)) (hp4 : Nat.Prime (8 * 804 + 7)) : ∃ j : ℕ, g^[j] (8 * 804 + 7) ≤ 804 :=
  absurd hp1 (by norm_num)
private theorem exists_805 (hp1 : Nat.Prime 805) (hp2 : Nat.Prime (2 * 805 + 1)) (hp3 : Nat.Prime (4 * 805 + 3)) (hp4 : Nat.Prime (8 * 805 + 7)) : ∃ j : ℕ, g^[j] (8 * 805 + 7) ≤ 805 :=
  absurd hp1 (by norm_num)
private theorem exists_806 (hp1 : Nat.Prime 806) (hp2 : Nat.Prime (2 * 806 + 1)) (hp3 : Nat.Prime (4 * 806 + 3)) (hp4 : Nat.Prime (8 * 806 + 7)) : ∃ j : ℕ, g^[j] (8 * 806 + 7) ≤ 806 :=
  absurd hp1 (by norm_num)
private theorem exists_807 (hp1 : Nat.Prime 807) (hp2 : Nat.Prime (2 * 807 + 1)) (hp3 : Nat.Prime (4 * 807 + 3)) (hp4 : Nat.Prime (8 * 807 + 7)) : ∃ j : ℕ, g^[j] (8 * 807 + 7) ≤ 807 :=
  absurd hp1 (by norm_num)
private theorem exists_808 (hp1 : Nat.Prime 808) (hp2 : Nat.Prime (2 * 808 + 1)) (hp3 : Nat.Prime (4 * 808 + 3)) (hp4 : Nat.Prime (8 * 808 + 7)) : ∃ j : ℕ, g^[j] (8 * 808 + 7) ≤ 808 :=
  absurd hp1 (by norm_num)
private theorem exists_809 (hp1 : Nat.Prime 809) (hp2 : Nat.Prime (2 * 809 + 1)) (hp3 : Nat.Prime (4 * 809 + 3)) (hp4 : Nat.Prime (8 * 809 + 7)) : ∃ j : ℕ, g^[j] (8 * 809 + 7) ≤ 809 :=
  absurd hp3 (by norm_num)
private theorem exists_810 (hp1 : Nat.Prime 810) (hp2 : Nat.Prime (2 * 810 + 1)) (hp3 : Nat.Prime (4 * 810 + 3)) (hp4 : Nat.Prime (8 * 810 + 7)) : ∃ j : ℕ, g^[j] (8 * 810 + 7) ≤ 810 :=
  absurd hp1 (by norm_num)
private theorem exists_811 (hp1 : Nat.Prime 811) (hp2 : Nat.Prime (2 * 811 + 1)) (hp3 : Nat.Prime (4 * 811 + 3)) (hp4 : Nat.Prime (8 * 811 + 7)) : ∃ j : ℕ, g^[j] (8 * 811 + 7) ≤ 811 :=
  absurd hp2 (by norm_num)
private theorem exists_812 (hp1 : Nat.Prime 812) (hp2 : Nat.Prime (2 * 812 + 1)) (hp3 : Nat.Prime (4 * 812 + 3)) (hp4 : Nat.Prime (8 * 812 + 7)) : ∃ j : ℕ, g^[j] (8 * 812 + 7) ≤ 812 :=
  absurd hp1 (by norm_num)
private theorem exists_813 (hp1 : Nat.Prime 813) (hp2 : Nat.Prime (2 * 813 + 1)) (hp3 : Nat.Prime (4 * 813 + 3)) (hp4 : Nat.Prime (8 * 813 + 7)) : ∃ j : ℕ, g^[j] (8 * 813 + 7) ≤ 813 :=
  absurd hp1 (by norm_num)
private theorem exists_814 (hp1 : Nat.Prime 814) (hp2 : Nat.Prime (2 * 814 + 1)) (hp3 : Nat.Prime (4 * 814 + 3)) (hp4 : Nat.Prime (8 * 814 + 7)) : ∃ j : ℕ, g^[j] (8 * 814 + 7) ≤ 814 :=
  absurd hp1 (by norm_num)
private theorem exists_815 (hp1 : Nat.Prime 815) (hp2 : Nat.Prime (2 * 815 + 1)) (hp3 : Nat.Prime (4 * 815 + 3)) (hp4 : Nat.Prime (8 * 815 + 7)) : ∃ j : ℕ, g^[j] (8 * 815 + 7) ≤ 815 :=
  absurd hp1 (by norm_num)
private theorem exists_816 (hp1 : Nat.Prime 816) (hp2 : Nat.Prime (2 * 816 + 1)) (hp3 : Nat.Prime (4 * 816 + 3)) (hp4 : Nat.Prime (8 * 816 + 7)) : ∃ j : ℕ, g^[j] (8 * 816 + 7) ≤ 816 :=
  absurd hp1 (by norm_num)
private theorem exists_817 (hp1 : Nat.Prime 817) (hp2 : Nat.Prime (2 * 817 + 1)) (hp3 : Nat.Prime (4 * 817 + 3)) (hp4 : Nat.Prime (8 * 817 + 7)) : ∃ j : ℕ, g^[j] (8 * 817 + 7) ≤ 817 :=
  absurd hp1 (by norm_num)
private theorem exists_818 (hp1 : Nat.Prime 818) (hp2 : Nat.Prime (2 * 818 + 1)) (hp3 : Nat.Prime (4 * 818 + 3)) (hp4 : Nat.Prime (8 * 818 + 7)) : ∃ j : ℕ, g^[j] (8 * 818 + 7) ≤ 818 :=
  absurd hp1 (by norm_num)
private theorem exists_819 (hp1 : Nat.Prime 819) (hp2 : Nat.Prime (2 * 819 + 1)) (hp3 : Nat.Prime (4 * 819 + 3)) (hp4 : Nat.Prime (8 * 819 + 7)) : ∃ j : ℕ, g^[j] (8 * 819 + 7) ≤ 819 :=
  absurd hp1 (by norm_num)
private theorem exists_820 (hp1 : Nat.Prime 820) (hp2 : Nat.Prime (2 * 820 + 1)) (hp3 : Nat.Prime (4 * 820 + 3)) (hp4 : Nat.Prime (8 * 820 + 7)) : ∃ j : ℕ, g^[j] (8 * 820 + 7) ≤ 820 :=
  absurd hp1 (by norm_num)
private theorem exists_821 (hp1 : Nat.Prime 821) (hp2 : Nat.Prime (2 * 821 + 1)) (hp3 : Nat.Prime (4 * 821 + 3)) (hp4 : Nat.Prime (8 * 821 + 7)) : ∃ j : ℕ, g^[j] (8 * 821 + 7) ≤ 821 :=
  absurd hp2 (by norm_num)
private theorem exists_822 (hp1 : Nat.Prime 822) (hp2 : Nat.Prime (2 * 822 + 1)) (hp3 : Nat.Prime (4 * 822 + 3)) (hp4 : Nat.Prime (8 * 822 + 7)) : ∃ j : ℕ, g^[j] (8 * 822 + 7) ≤ 822 :=
  absurd hp1 (by norm_num)
private theorem exists_823 (hp1 : Nat.Prime 823) (hp2 : Nat.Prime (2 * 823 + 1)) (hp3 : Nat.Prime (4 * 823 + 3)) (hp4 : Nat.Prime (8 * 823 + 7)) : ∃ j : ℕ, g^[j] (8 * 823 + 7) ≤ 823 :=
  absurd hp2 (by norm_num)
private theorem exists_824 (hp1 : Nat.Prime 824) (hp2 : Nat.Prime (2 * 824 + 1)) (hp3 : Nat.Prime (4 * 824 + 3)) (hp4 : Nat.Prime (8 * 824 + 7)) : ∃ j : ℕ, g^[j] (8 * 824 + 7) ≤ 824 :=
  absurd hp1 (by norm_num)
private theorem exists_825 (hp1 : Nat.Prime 825) (hp2 : Nat.Prime (2 * 825 + 1)) (hp3 : Nat.Prime (4 * 825 + 3)) (hp4 : Nat.Prime (8 * 825 + 7)) : ∃ j : ℕ, g^[j] (8 * 825 + 7) ≤ 825 :=
  absurd hp1 (by norm_num)
private theorem exists_826 (hp1 : Nat.Prime 826) (hp2 : Nat.Prime (2 * 826 + 1)) (hp3 : Nat.Prime (4 * 826 + 3)) (hp4 : Nat.Prime (8 * 826 + 7)) : ∃ j : ℕ, g^[j] (8 * 826 + 7) ≤ 826 :=
  absurd hp1 (by norm_num)
private theorem exists_827 (hp1 : Nat.Prime 827) (hp2 : Nat.Prime (2 * 827 + 1)) (hp3 : Nat.Prime (4 * 827 + 3)) (hp4 : Nat.Prime (8 * 827 + 7)) : ∃ j : ℕ, g^[j] (8 * 827 + 7) ≤ 827 :=
  absurd hp2 (by norm_num)
private theorem exists_828 (hp1 : Nat.Prime 828) (hp2 : Nat.Prime (2 * 828 + 1)) (hp3 : Nat.Prime (4 * 828 + 3)) (hp4 : Nat.Prime (8 * 828 + 7)) : ∃ j : ℕ, g^[j] (8 * 828 + 7) ≤ 828 :=
  absurd hp1 (by norm_num)
private theorem exists_829 (hp1 : Nat.Prime 829) (hp2 : Nat.Prime (2 * 829 + 1)) (hp3 : Nat.Prime (4 * 829 + 3)) (hp4 : Nat.Prime (8 * 829 + 7)) : ∃ j : ℕ, g^[j] (8 * 829 + 7) ≤ 829 :=
  absurd hp2 (by norm_num)
private theorem exists_830 (hp1 : Nat.Prime 830) (hp2 : Nat.Prime (2 * 830 + 1)) (hp3 : Nat.Prime (4 * 830 + 3)) (hp4 : Nat.Prime (8 * 830 + 7)) : ∃ j : ℕ, g^[j] (8 * 830 + 7) ≤ 830 :=
  absurd hp1 (by norm_num)
private theorem exists_831 (hp1 : Nat.Prime 831) (hp2 : Nat.Prime (2 * 831 + 1)) (hp3 : Nat.Prime (4 * 831 + 3)) (hp4 : Nat.Prime (8 * 831 + 7)) : ∃ j : ℕ, g^[j] (8 * 831 + 7) ≤ 831 :=
  absurd hp1 (by norm_num)
private theorem exists_832 (hp1 : Nat.Prime 832) (hp2 : Nat.Prime (2 * 832 + 1)) (hp3 : Nat.Prime (4 * 832 + 3)) (hp4 : Nat.Prime (8 * 832 + 7)) : ∃ j : ℕ, g^[j] (8 * 832 + 7) ≤ 832 :=
  absurd hp1 (by norm_num)
private theorem exists_833 (hp1 : Nat.Prime 833) (hp2 : Nat.Prime (2 * 833 + 1)) (hp3 : Nat.Prime (4 * 833 + 3)) (hp4 : Nat.Prime (8 * 833 + 7)) : ∃ j : ℕ, g^[j] (8 * 833 + 7) ≤ 833 :=
  absurd hp1 (by norm_num)
private theorem exists_834 (hp1 : Nat.Prime 834) (hp2 : Nat.Prime (2 * 834 + 1)) (hp3 : Nat.Prime (4 * 834 + 3)) (hp4 : Nat.Prime (8 * 834 + 7)) : ∃ j : ℕ, g^[j] (8 * 834 + 7) ≤ 834 :=
  absurd hp1 (by norm_num)
private theorem exists_835 (hp1 : Nat.Prime 835) (hp2 : Nat.Prime (2 * 835 + 1)) (hp3 : Nat.Prime (4 * 835 + 3)) (hp4 : Nat.Prime (8 * 835 + 7)) : ∃ j : ℕ, g^[j] (8 * 835 + 7) ≤ 835 :=
  absurd hp1 (by norm_num)
private theorem exists_836 (hp1 : Nat.Prime 836) (hp2 : Nat.Prime (2 * 836 + 1)) (hp3 : Nat.Prime (4 * 836 + 3)) (hp4 : Nat.Prime (8 * 836 + 7)) : ∃ j : ℕ, g^[j] (8 * 836 + 7) ≤ 836 :=
  absurd hp1 (by norm_num)
private theorem exists_837 (hp1 : Nat.Prime 837) (hp2 : Nat.Prime (2 * 837 + 1)) (hp3 : Nat.Prime (4 * 837 + 3)) (hp4 : Nat.Prime (8 * 837 + 7)) : ∃ j : ℕ, g^[j] (8 * 837 + 7) ≤ 837 :=
  absurd hp1 (by norm_num)
private theorem exists_838 (hp1 : Nat.Prime 838) (hp2 : Nat.Prime (2 * 838 + 1)) (hp3 : Nat.Prime (4 * 838 + 3)) (hp4 : Nat.Prime (8 * 838 + 7)) : ∃ j : ℕ, g^[j] (8 * 838 + 7) ≤ 838 :=
  absurd hp1 (by norm_num)
private theorem exists_839 (hp1 : Nat.Prime 839) (hp2 : Nat.Prime (2 * 839 + 1)) (hp3 : Nat.Prime (4 * 839 + 3)) (hp4 : Nat.Prime (8 * 839 + 7)) : ∃ j : ℕ, g^[j] (8 * 839 + 7) ≤ 839 :=
  absurd hp2 (by norm_num)
private theorem exists_840 (hp1 : Nat.Prime 840) (hp2 : Nat.Prime (2 * 840 + 1)) (hp3 : Nat.Prime (4 * 840 + 3)) (hp4 : Nat.Prime (8 * 840 + 7)) : ∃ j : ℕ, g^[j] (8 * 840 + 7) ≤ 840 :=
  absurd hp1 (by norm_num)
private theorem exists_841 (hp1 : Nat.Prime 841) (hp2 : Nat.Prime (2 * 841 + 1)) (hp3 : Nat.Prime (4 * 841 + 3)) (hp4 : Nat.Prime (8 * 841 + 7)) : ∃ j : ℕ, g^[j] (8 * 841 + 7) ≤ 841 :=
  absurd hp1 (by norm_num)
private theorem exists_842 (hp1 : Nat.Prime 842) (hp2 : Nat.Prime (2 * 842 + 1)) (hp3 : Nat.Prime (4 * 842 + 3)) (hp4 : Nat.Prime (8 * 842 + 7)) : ∃ j : ℕ, g^[j] (8 * 842 + 7) ≤ 842 :=
  absurd hp1 (by norm_num)
private theorem exists_843 (hp1 : Nat.Prime 843) (hp2 : Nat.Prime (2 * 843 + 1)) (hp3 : Nat.Prime (4 * 843 + 3)) (hp4 : Nat.Prime (8 * 843 + 7)) : ∃ j : ℕ, g^[j] (8 * 843 + 7) ≤ 843 :=
  absurd hp1 (by norm_num)
private theorem exists_844 (hp1 : Nat.Prime 844) (hp2 : Nat.Prime (2 * 844 + 1)) (hp3 : Nat.Prime (4 * 844 + 3)) (hp4 : Nat.Prime (8 * 844 + 7)) : ∃ j : ℕ, g^[j] (8 * 844 + 7) ≤ 844 :=
  absurd hp1 (by norm_num)
private theorem exists_845 (hp1 : Nat.Prime 845) (hp2 : Nat.Prime (2 * 845 + 1)) (hp3 : Nat.Prime (4 * 845 + 3)) (hp4 : Nat.Prime (8 * 845 + 7)) : ∃ j : ℕ, g^[j] (8 * 845 + 7) ≤ 845 :=
  absurd hp1 (by norm_num)
private theorem exists_846 (hp1 : Nat.Prime 846) (hp2 : Nat.Prime (2 * 846 + 1)) (hp3 : Nat.Prime (4 * 846 + 3)) (hp4 : Nat.Prime (8 * 846 + 7)) : ∃ j : ℕ, g^[j] (8 * 846 + 7) ≤ 846 :=
  absurd hp1 (by norm_num)
private theorem exists_847 (hp1 : Nat.Prime 847) (hp2 : Nat.Prime (2 * 847 + 1)) (hp3 : Nat.Prime (4 * 847 + 3)) (hp4 : Nat.Prime (8 * 847 + 7)) : ∃ j : ℕ, g^[j] (8 * 847 + 7) ≤ 847 :=
  absurd hp1 (by norm_num)
private theorem exists_848 (hp1 : Nat.Prime 848) (hp2 : Nat.Prime (2 * 848 + 1)) (hp3 : Nat.Prime (4 * 848 + 3)) (hp4 : Nat.Prime (8 * 848 + 7)) : ∃ j : ℕ, g^[j] (8 * 848 + 7) ≤ 848 :=
  absurd hp1 (by norm_num)
private theorem exists_849 (hp1 : Nat.Prime 849) (hp2 : Nat.Prime (2 * 849 + 1)) (hp3 : Nat.Prime (4 * 849 + 3)) (hp4 : Nat.Prime (8 * 849 + 7)) : ∃ j : ℕ, g^[j] (8 * 849 + 7) ≤ 849 :=
  absurd hp1 (by norm_num)
private theorem exists_850 (hp1 : Nat.Prime 850) (hp2 : Nat.Prime (2 * 850 + 1)) (hp3 : Nat.Prime (4 * 850 + 3)) (hp4 : Nat.Prime (8 * 850 + 7)) : ∃ j : ℕ, g^[j] (8 * 850 + 7) ≤ 850 :=
  absurd hp1 (by norm_num)

private theorem block_701_725 (p : ℕ) (hlo : 701 ≤ p) (hhi : p ≤ 725) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_701 h0 h1 h2 h3
  · exact exists_702 h0 h1 h2 h3
  · exact exists_703 h0 h1 h2 h3
  · exact exists_704 h0 h1 h2 h3
  · exact exists_705 h0 h1 h2 h3
  · exact exists_706 h0 h1 h2 h3
  · exact exists_707 h0 h1 h2 h3
  · exact exists_708 h0 h1 h2 h3
  · exact exists_709 h0 h1 h2 h3
  · exact exists_710 h0 h1 h2 h3
  · exact exists_711 h0 h1 h2 h3
  · exact exists_712 h0 h1 h2 h3
  · exact exists_713 h0 h1 h2 h3
  · exact exists_714 h0 h1 h2 h3
  · exact exists_715 h0 h1 h2 h3
  · exact exists_716 h0 h1 h2 h3
  · exact exists_717 h0 h1 h2 h3
  · exact exists_718 h0 h1 h2 h3
  · exact exists_719 h0 h1 h2 h3
  · exact exists_720 h0 h1 h2 h3
  · exact exists_721 h0 h1 h2 h3
  · exact exists_722 h0 h1 h2 h3
  · exact exists_723 h0 h1 h2 h3
  · exact exists_724 h0 h1 h2 h3
  · exact exists_725 h0 h1 h2 h3
private theorem block_726_750 (p : ℕ) (hlo : 726 ≤ p) (hhi : p ≤ 750) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_726 h0 h1 h2 h3
  · exact exists_727 h0 h1 h2 h3
  · exact exists_728 h0 h1 h2 h3
  · exact exists_729 h0 h1 h2 h3
  · exact exists_730 h0 h1 h2 h3
  · exact exists_731 h0 h1 h2 h3
  · exact exists_732 h0 h1 h2 h3
  · exact exists_733 h0 h1 h2 h3
  · exact exists_734 h0 h1 h2 h3
  · exact exists_735 h0 h1 h2 h3
  · exact exists_736 h0 h1 h2 h3
  · exact exists_737 h0 h1 h2 h3
  · exact exists_738 h0 h1 h2 h3
  · exact exists_739 h0 h1 h2 h3
  · exact exists_740 h0 h1 h2 h3
  · exact exists_741 h0 h1 h2 h3
  · exact exists_742 h0 h1 h2 h3
  · exact exists_743 h0 h1 h2 h3
  · exact exists_744 h0 h1 h2 h3
  · exact exists_745 h0 h1 h2 h3
  · exact exists_746 h0 h1 h2 h3
  · exact exists_747 h0 h1 h2 h3
  · exact exists_748 h0 h1 h2 h3
  · exact exists_749 h0 h1 h2 h3
  · exact exists_750 h0 h1 h2 h3
private theorem block_751_775 (p : ℕ) (hlo : 751 ≤ p) (hhi : p ≤ 775) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_751 h0 h1 h2 h3
  · exact exists_752 h0 h1 h2 h3
  · exact exists_753 h0 h1 h2 h3
  · exact exists_754 h0 h1 h2 h3
  · exact exists_755 h0 h1 h2 h3
  · exact exists_756 h0 h1 h2 h3
  · exact exists_757 h0 h1 h2 h3
  · exact exists_758 h0 h1 h2 h3
  · exact exists_759 h0 h1 h2 h3
  · exact exists_760 h0 h1 h2 h3
  · exact exists_761 h0 h1 h2 h3
  · exact exists_762 h0 h1 h2 h3
  · exact exists_763 h0 h1 h2 h3
  · exact exists_764 h0 h1 h2 h3
  · exact exists_765 h0 h1 h2 h3
  · exact exists_766 h0 h1 h2 h3
  · exact exists_767 h0 h1 h2 h3
  · exact exists_768 h0 h1 h2 h3
  · exact exists_769 h0 h1 h2 h3
  · exact exists_770 h0 h1 h2 h3
  · exact exists_771 h0 h1 h2 h3
  · exact exists_772 h0 h1 h2 h3
  · exact exists_773 h0 h1 h2 h3
  · exact exists_774 h0 h1 h2 h3
  · exact exists_775 h0 h1 h2 h3
private theorem block_776_800 (p : ℕ) (hlo : 776 ≤ p) (hhi : p ≤ 800) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_776 h0 h1 h2 h3
  · exact exists_777 h0 h1 h2 h3
  · exact exists_778 h0 h1 h2 h3
  · exact exists_779 h0 h1 h2 h3
  · exact exists_780 h0 h1 h2 h3
  · exact exists_781 h0 h1 h2 h3
  · exact exists_782 h0 h1 h2 h3
  · exact exists_783 h0 h1 h2 h3
  · exact exists_784 h0 h1 h2 h3
  · exact exists_785 h0 h1 h2 h3
  · exact exists_786 h0 h1 h2 h3
  · exact exists_787 h0 h1 h2 h3
  · exact exists_788 h0 h1 h2 h3
  · exact exists_789 h0 h1 h2 h3
  · exact exists_790 h0 h1 h2 h3
  · exact exists_791 h0 h1 h2 h3
  · exact exists_792 h0 h1 h2 h3
  · exact exists_793 h0 h1 h2 h3
  · exact exists_794 h0 h1 h2 h3
  · exact exists_795 h0 h1 h2 h3
  · exact exists_796 h0 h1 h2 h3
  · exact exists_797 h0 h1 h2 h3
  · exact exists_798 h0 h1 h2 h3
  · exact exists_799 h0 h1 h2 h3
  · exact exists_800 h0 h1 h2 h3
private theorem block_801_825 (p : ℕ) (hlo : 801 ≤ p) (hhi : p ≤ 825) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_801 h0 h1 h2 h3
  · exact exists_802 h0 h1 h2 h3
  · exact exists_803 h0 h1 h2 h3
  · exact exists_804 h0 h1 h2 h3
  · exact exists_805 h0 h1 h2 h3
  · exact exists_806 h0 h1 h2 h3
  · exact exists_807 h0 h1 h2 h3
  · exact exists_808 h0 h1 h2 h3
  · exact exists_809 h0 h1 h2 h3
  · exact exists_810 h0 h1 h2 h3
  · exact exists_811 h0 h1 h2 h3
  · exact exists_812 h0 h1 h2 h3
  · exact exists_813 h0 h1 h2 h3
  · exact exists_814 h0 h1 h2 h3
  · exact exists_815 h0 h1 h2 h3
  · exact exists_816 h0 h1 h2 h3
  · exact exists_817 h0 h1 h2 h3
  · exact exists_818 h0 h1 h2 h3
  · exact exists_819 h0 h1 h2 h3
  · exact exists_820 h0 h1 h2 h3
  · exact exists_821 h0 h1 h2 h3
  · exact exists_822 h0 h1 h2 h3
  · exact exists_823 h0 h1 h2 h3
  · exact exists_824 h0 h1 h2 h3
  · exact exists_825 h0 h1 h2 h3
private theorem block_826_850 (p : ℕ) (hlo : 826 ≤ p) (hhi : p ≤ 850) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_826 h0 h1 h2 h3
  · exact exists_827 h0 h1 h2 h3
  · exact exists_828 h0 h1 h2 h3
  · exact exists_829 h0 h1 h2 h3
  · exact exists_830 h0 h1 h2 h3
  · exact exists_831 h0 h1 h2 h3
  · exact exists_832 h0 h1 h2 h3
  · exact exists_833 h0 h1 h2 h3
  · exact exists_834 h0 h1 h2 h3
  · exact exists_835 h0 h1 h2 h3
  · exact exists_836 h0 h1 h2 h3
  · exact exists_837 h0 h1 h2 h3
  · exact exists_838 h0 h1 h2 h3
  · exact exists_839 h0 h1 h2 h3
  · exact exists_840 h0 h1 h2 h3
  · exact exists_841 h0 h1 h2 h3
  · exact exists_842 h0 h1 h2 h3
  · exact exists_843 h0 h1 h2 h3
  · exact exists_844 h0 h1 h2 h3
  · exact exists_845 h0 h1 h2 h3
  · exact exists_846 h0 h1 h2 h3
  · exact exists_847 h0 h1 h2 h3
  · exact exists_848 h0 h1 h2 h3
  · exact exists_849 h0 h1 h2 h3
  · exact exists_850 h0 h1 h2 h3

private theorem of_range (p : ℕ) (hlo : 701 ≤ p) (hN : p ≤ 850) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  rcases Nat.lt_or_ge p 726 with h726 | h726
  · exact block_701_725 p hlo (Nat.lt_succ_iff.mp h726) h0 h1 h2 h3
  rcases Nat.lt_or_ge p 751 with h751 | h751
  · exact block_726_750 p h726 (Nat.lt_succ_iff.mp h751) h0 h1 h2 h3
  rcases Nat.lt_or_ge p 776 with h776 | h776
  · exact block_751_775 p h751 (Nat.lt_succ_iff.mp h776) h0 h1 h2 h3
  rcases Nat.lt_or_ge p 801 with h801 | h801
  · exact block_776_800 p h776 (Nat.lt_succ_iff.mp h801) h0 h1 h2 h3
  rcases Nat.lt_or_ge p 826 with h826 | h826
  · exact block_801_825 p h801 (Nat.lt_succ_iff.mp h826) h0 h1 h2 h3
  exact block_826_850 p h826 hN h0 h1 h2 h3

def H1 : Prop := ∀ p : ℕ, 700 < p → p ≤ 850 → p.Prime → (2 * p + 1).Prime → (4 * p + 3).Prime → (8 * p + 7).Prime → ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p

def H2 : Prop := ∀ p : ℕ, 850 < p → p.Prime → (2 * p + 1).Prime → (4 * p + 3).Prime → (8 * p + 7).Prime → ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1 h2 h3
  have hl : 701 ≤ p := by omega
  exact of_range p hl hhi h0 h1 h2 h3

theorem main : H1 → H2 → OMA.R_oeis_a391269_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1 a2 a3
  by_cases hle : p ≤ 850
  · exact h1 p hlo hle a0 a1 a2 a3
  · exact h2 p (by omega) a0 a1 a2 a3

end OMA.R_oeis_a391269_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
