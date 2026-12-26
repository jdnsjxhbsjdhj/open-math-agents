import OMAReductions.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H1.R1.H1.R1.H2.R1 at n = 850 (cases in [701, 850]). -/

namespace OMA.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_701 (hr : 701 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 701 ∧ step^[p] (step^[t] 701) = step^[t] 701 :=
  absurd hr (by decide)
private theorem exists_702 (hr : 702 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 702 ∧ step^[p] (step^[t] 702) = step^[t] 702 :=
  absurd hr (by decide)
private theorem exists_703 (hr : 703 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 703 ∧ step^[p] (step^[t] 703) = step^[t] 703 :=
  absurd hr (by decide)
private theorem exists_704 (hr : 704 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 704 ∧ step^[p] (step^[t] 704) = step^[t] 704 :=
  absurd hr (by decide)
private theorem exists_705 (hr : 705 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 705 ∧ step^[p] (step^[t] 705) = step^[t] 705 :=
  absurd hr (by decide)
private theorem exists_706 (hr : 706 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 706 ∧ step^[p] (step^[t] 706) = step^[t] 706 :=
  absurd hr (by decide)
private theorem exists_707 (hr : 707 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 707 ∧ step^[p] (step^[t] 707) = step^[t] 707 :=
  absurd hr (by decide)
private theorem exists_708 (hr : 708 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 708 ∧ step^[p] (step^[t] 708) = step^[t] 708 :=
  absurd hr (by decide)
private theorem exists_709 (hr : 709 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 709 ∧ step^[p] (step^[t] 709) = step^[t] 709 :=
  absurd hr (by decide)
private theorem exists_710 (hr : 710 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 710 ∧ step^[p] (step^[t] 710) = step^[t] 710 :=
  absurd hr (by decide)
private theorem exists_711 (hr : 711 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 711 ∧ step^[p] (step^[t] 711) = step^[t] 711 :=
  absurd hr (by decide)
private theorem exists_712 (hr : 712 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 712 ∧ step^[p] (step^[t] 712) = step^[t] 712 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 712 = 500) (by decide : step^[15] 500 = 348)) (step_trans (by decide : step^[15] 348 = 10) (by decide : step^[12] 10 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_713 (hr : 713 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 713 ∧ step^[p] (step^[t] 713) = step^[t] 713 :=
  absurd hr (by decide)
private theorem exists_714 (hr : 714 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 714 ∧ step^[p] (step^[t] 714) = step^[t] 714 :=
  absurd hr (by decide)
private theorem exists_715 (hr : 715 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 715 ∧ step^[p] (step^[t] 715) = step^[t] 715 :=
  absurd hr (by decide)
private theorem exists_716 (hr : 716 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 716 ∧ step^[p] (step^[t] 716) = step^[t] 716 :=
  absurd hr (by decide)
private theorem exists_717 (hr : 717 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 717 ∧ step^[p] (step^[t] 717) = step^[t] 717 :=
  absurd hr (by decide)
private theorem exists_718 (hr : 718 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 718 ∧ step^[p] (step^[t] 718) = step^[t] 718 :=
  absurd hr (by decide)
private theorem exists_719 (hr : 719 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 719 ∧ step^[p] (step^[t] 719) = step^[t] 719 :=
  absurd hr (by decide)
private theorem exists_720 (hr : 720 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 720 ∧ step^[p] (step^[t] 720) = step^[t] 720 :=
  absurd hr (by decide)
private theorem exists_721 (hr : 721 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 721 ∧ step^[p] (step^[t] 721) = step^[t] 721 :=
  absurd hr (by decide)
private theorem exists_722 (hr : 722 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 722 ∧ step^[p] (step^[t] 722) = step^[t] 722 :=
  absurd hr (by decide)
private theorem exists_723 (hr : 723 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 723 ∧ step^[p] (step^[t] 723) = step^[t] 723 :=
  absurd hr (by decide)
private theorem exists_724 (hr : 724 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 724 ∧ step^[p] (step^[t] 724) = step^[t] 724 :=
  absurd hr (by decide)
private theorem exists_725 (hr : 725 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 725 ∧ step^[p] (step^[t] 725) = step^[t] 725 :=
  absurd hr (by decide)
private theorem exists_726 (hr : 726 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 726 ∧ step^[p] (step^[t] 726) = step^[t] 726 :=
  absurd hr (by decide)
private theorem exists_727 (hr : 727 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 727 ∧ step^[p] (step^[t] 727) = step^[t] 727 :=
  absurd hr (by decide)
private theorem exists_728 (hr : 728 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 728 ∧ step^[p] (step^[t] 728) = step^[t] 728 :=
  absurd hr (by decide)
private theorem exists_729 (hr : 729 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 729 ∧ step^[p] (step^[t] 729) = step^[t] 729 :=
  absurd hr (by decide)
private theorem exists_730 (hr : 730 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 730 ∧ step^[p] (step^[t] 730) = step^[t] 730 :=
  absurd hr (by decide)
private theorem exists_731 (hr : 731 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 731 ∧ step^[p] (step^[t] 731) = step^[t] 731 :=
  absurd hr (by decide)
private theorem exists_732 (hr : 732 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 732 ∧ step^[p] (step^[t] 732) = step^[t] 732 :=
  absurd hr (by decide)
private theorem exists_733 (hr : 733 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 733 ∧ step^[p] (step^[t] 733) = step^[t] 733 :=
  absurd hr (by decide)
private theorem exists_734 (hr : 734 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 734 ∧ step^[p] (step^[t] 734) = step^[t] 734 :=
  absurd hr (by decide)
private theorem exists_735 (hr : 735 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 735 ∧ step^[p] (step^[t] 735) = step^[t] 735 :=
  absurd hr (by decide)
private theorem exists_736 (hr : 736 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 736 ∧ step^[p] (step^[t] 736) = step^[t] 736 :=
  absurd hr (by decide)
private theorem exists_737 (hr : 737 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 737 ∧ step^[p] (step^[t] 737) = step^[t] 737 :=
  absurd hr (by decide)
private theorem exists_738 (hr : 738 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 738 ∧ step^[p] (step^[t] 738) = step^[t] 738 :=
  absurd hr (by decide)
private theorem exists_739 (hr : 739 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 739 ∧ step^[p] (step^[t] 739) = step^[t] 739 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 739 = 63184) (by decide : step^[15] 63184 = 43020)) (step_trans (by decide : step^[15] 43020 = 1194) (by decide : step^[15] 1194 = 834))) (step_trans (step_trans (by decide : step^[15] 834 = 125) (by decide : step^[15] 125 = 11210)) (step_trans (by decide : step^[15] 11210 = 7644) (by decide : step^[15] 7644 = 1043)))) (by decide : step^[7] 1043 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_740 (hr : 740 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 740 ∧ step^[p] (step^[t] 740) = step^[t] 740 :=
  absurd hr (by decide)
private theorem exists_741 (hr : 741 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 741 ∧ step^[p] (step^[t] 741) = step^[t] 741 :=
  absurd hr (by decide)
private theorem exists_742 (hr : 742 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 742 ∧ step^[p] (step^[t] 742) = step^[t] 742 :=
  absurd hr (by decide)
private theorem exists_743 (hr : 743 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 743 ∧ step^[p] (step^[t] 743) = step^[t] 743 :=
  absurd hr (by decide)
private theorem exists_744 (hr : 744 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 744 ∧ step^[p] (step^[t] 744) = step^[t] 744 :=
  absurd hr (by decide)
private theorem exists_745 (hr : 745 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 745 ∧ step^[p] (step^[t] 745) = step^[t] 745 :=
  absurd hr (by decide)
private theorem exists_746 (hr : 746 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 746 ∧ step^[p] (step^[t] 746) = step^[t] 746 :=
  absurd hr (by decide)
private theorem exists_747 (hr : 747 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 747 ∧ step^[p] (step^[t] 747) = step^[t] 747 :=
  absurd hr (by decide)
private theorem exists_748 (hr : 748 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 748 ∧ step^[p] (step^[t] 748) = step^[t] 748 :=
  absurd hr (by decide)
private theorem exists_749 (hr : 749 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 749 ∧ step^[p] (step^[t] 749) = step^[t] 749 :=
  absurd hr (by decide)
private theorem exists_750 (hr : 750 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 750 ∧ step^[p] (step^[t] 750) = step^[t] 750 :=
  absurd hr (by decide)
private theorem exists_751 (hr : 751 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 751 ∧ step^[p] (step^[t] 751) = step^[t] 751 :=
  absurd hr (by decide)
private theorem exists_752 (hr : 752 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 752 ∧ step^[p] (step^[t] 752) = step^[t] 752 :=
  absurd hr (by decide)
private theorem exists_753 (hr : 753 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 753 ∧ step^[p] (step^[t] 753) = step^[t] 753 :=
  absurd hr (by decide)
private theorem exists_754 (hr : 754 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 754 ∧ step^[p] (step^[t] 754) = step^[t] 754 :=
  absurd hr (by decide)
private theorem exists_755 (hr : 755 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 755 ∧ step^[p] (step^[t] 755) = step^[t] 755 :=
  absurd hr (by decide)
private theorem exists_756 (hr : 756 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 756 ∧ step^[p] (step^[t] 756) = step^[t] 756 :=
  absurd hr (by decide)
private theorem exists_757 (hr : 757 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 757 ∧ step^[p] (step^[t] 757) = step^[t] 757 :=
  absurd hr (by decide)
private theorem exists_758 (hr : 758 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 758 ∧ step^[p] (step^[t] 758) = step^[t] 758 :=
  absurd hr (by decide)
private theorem exists_759 (hr : 759 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 759 ∧ step^[p] (step^[t] 759) = step^[t] 759 :=
  absurd hr (by decide)
private theorem exists_760 (hr : 760 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 760 ∧ step^[p] (step^[t] 760) = step^[t] 760 :=
  absurd hr (by decide)
private theorem exists_761 (hr : 761 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 761 ∧ step^[p] (step^[t] 761) = step^[t] 761 :=
  absurd hr (by decide)
private theorem exists_762 (hr : 762 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 762 ∧ step^[p] (step^[t] 762) = step^[t] 762 :=
  absurd hr (by decide)
private theorem exists_763 (hr : 763 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 763 ∧ step^[p] (step^[t] 763) = step^[t] 763 :=
  absurd hr (by decide)
private theorem exists_764 (hr : 764 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 764 ∧ step^[p] (step^[t] 764) = step^[t] 764 :=
  absurd hr (by decide)
private theorem exists_765 (hr : 765 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 765 ∧ step^[p] (step^[t] 765) = step^[t] 765 :=
  absurd hr (by decide)
private theorem exists_766 (hr : 766 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 766 ∧ step^[p] (step^[t] 766) = step^[t] 766 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 766 = 327644) (by decide : step^[15] 327644 = 223034)) (step_trans (by decide : step^[15] 223034 = 94871950) (by decide : step^[15] 94871950 = 64568294))) (step_trans (step_trans (by decide : step^[15] 64568294 = 1098602600) (by decide : step^[15] 1098602600 = 3738452369)) (step_trans (by decide : step^[15] 3738452369 = 2544327873) (by decide : step^[15] 2544327873 = 1731626825)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1731626825 = 1178516129) (by decide : step^[15] 1178516129 = 20051956935)) (step_trans (by decide : step^[15] 20051956935 = 545881019) (by decide : step^[15] 545881019 = 1857587270))) (step_trans (step_trans (by decide : step^[15] 1857587270 = 6321213445) (by decide : step^[15] 6321213445 = 860422340)) (step_trans (by decide : step^[15] 860422340 = 2927944965) (by decide : step^[15] 2927944965 = 49817753809))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 49817753809 = 33905126185) (by decide : step^[15] 33905126185 = 23075259185)) (step_trans (by decide : step^[15] 23075259185 = 1963079208840) (by decide : step^[15] 1963079208840 = 10688309795))) (step_trans (step_trans (by decide : step^[15] 10688309795 = 36371420310) (by decide : step^[15] 36371420310 = 4950755505)) (step_trans (by decide : step^[15] 4950755505 = 16847005684) (by decide : step^[15] 16847005684 = 57328944969)))) (step_trans (step_trans (step_trans (by decide : step^[15] 57328944969 = 195085583290) (by decide : step^[15] 195085583290 = 663859849865)) (step_trans (by decide : step^[15] 663859849865 = 18072474361) (by decide : step^[15] 18072474361 = 12299822435))) (step_trans (step_trans (by decide : step^[15] 12299822435 = 1674210498) (by decide : step^[15] 1674210498 = 1139439548)) (step_trans (by decide : step^[15] 1139439548 = 775483414) (by decide : step^[15] 775483414 = 21111240)))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21111240 = 71839835) (by decide : step^[15] 71839835 = 48892999)) (step_trans (by decide : step^[15] 48892999 = 33275775) (by decide : step^[15] 33275775 = 4529394))) (step_trans (step_trans (by decide : step^[15] 4529394 = 123320) (by decide : step^[15] 123320 = 16789)) (step_trans (by decide : step^[15] 16789 = 465) (by decide : step^[15] 465 = 70)))) (step_trans (step_trans (by decide : step^[15] 70 = 31144) (by decide : step^[15] 31144 = 4249)) (step_trans (by decide : step^[15] 4249 = 580) (by decide : step^[5] 580 = 60))))) (by decide : step^[3] 60 = 60)
private theorem exists_767 (hr : 767 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 767 ∧ step^[p] (step^[t] 767) = step^[t] 767 :=
  absurd hr (by decide)
private theorem exists_768 (hr : 768 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 768 ∧ step^[p] (step^[t] 768) = step^[t] 768 :=
  absurd hr (by decide)
private theorem exists_769 (hr : 769 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 769 ∧ step^[p] (step^[t] 769) = step^[t] 769 :=
  absurd hr (by decide)
private theorem exists_770 (hr : 770 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 770 ∧ step^[p] (step^[t] 770) = step^[t] 770 :=
  absurd hr (by decide)
private theorem exists_771 (hr : 771 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 771 ∧ step^[p] (step^[t] 771) = step^[t] 771 :=
  absurd hr (by decide)
private theorem exists_772 (hr : 772 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 772 ∧ step^[p] (step^[t] 772) = step^[t] 772 :=
  absurd hr (by decide)
private theorem exists_773 (hr : 773 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 773 ∧ step^[p] (step^[t] 773) = step^[t] 773 :=
  absurd hr (by decide)
private theorem exists_774 (hr : 774 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 774 ∧ step^[p] (step^[t] 774) = step^[t] 774 :=
  absurd hr (by decide)
private theorem exists_775 (hr : 775 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 775 ∧ step^[p] (step^[t] 775) = step^[t] 775 :=
  absurd hr (by decide)
private theorem exists_776 (hr : 776 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 776 ∧ step^[p] (step^[t] 776) = step^[t] 776 :=
  absurd hr (by decide)
private theorem exists_777 (hr : 777 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 777 ∧ step^[p] (step^[t] 777) = step^[t] 777 :=
  absurd hr (by decide)
private theorem exists_778 (hr : 778 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 778 ∧ step^[p] (step^[t] 778) = step^[t] 778 :=
  absurd hr (by decide)
private theorem exists_779 (hr : 779 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 779 ∧ step^[p] (step^[t] 779) = step^[t] 779 :=
  absurd hr (by decide)
private theorem exists_780 (hr : 780 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 780 ∧ step^[p] (step^[t] 780) = step^[t] 780 :=
  absurd hr (by decide)
private theorem exists_781 (hr : 781 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 781 ∧ step^[p] (step^[t] 781) = step^[t] 781 :=
  absurd hr (by decide)
private theorem exists_782 (hr : 782 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 782 ∧ step^[p] (step^[t] 782) = step^[t] 782 :=
  absurd hr (by decide)
private theorem exists_783 (hr : 783 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 783 ∧ step^[p] (step^[t] 783) = step^[t] 783 :=
  absurd hr (by decide)
private theorem exists_784 (hr : 784 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 784 ∧ step^[p] (step^[t] 784) = step^[t] 784 :=
  absurd hr (by decide)
private theorem exists_785 (hr : 785 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 785 ∧ step^[p] (step^[t] 785) = step^[t] 785 :=
  absurd hr (by decide)
private theorem exists_786 (hr : 786 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 786 ∧ step^[p] (step^[t] 786) = step^[t] 786 :=
  absurd hr (by decide)
private theorem exists_787 (hr : 787 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 787 ∧ step^[p] (step^[t] 787) = step^[t] 787 :=
  absurd hr (by decide)
private theorem exists_788 (hr : 788 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 788 ∧ step^[p] (step^[t] 788) = step^[t] 788 :=
  absurd hr (by decide)
private theorem exists_789 (hr : 789 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 789 ∧ step^[p] (step^[t] 789) = step^[t] 789 :=
  absurd hr (by decide)
private theorem exists_790 (hr : 790 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 790 ∧ step^[p] (step^[t] 790) = step^[t] 790 :=
  absurd hr (by decide)
private theorem exists_791 (hr : 791 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 791 ∧ step^[p] (step^[t] 791) = step^[t] 791 :=
  absurd hr (by decide)
private theorem exists_792 (hr : 792 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 792 ∧ step^[p] (step^[t] 792) = step^[t] 792 :=
  absurd hr (by decide)
private theorem exists_793 (hr : 793 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 793 ∧ step^[p] (step^[t] 793) = step^[t] 793 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 793 = 13669) (by decide : step^[15] 13669 = 373)) (step_trans (by decide : step^[15] 373 = 269) (by decide : step^[5] 269 = 144))) (by decide : step^[6] 144 = 144)
private theorem exists_794 (hr : 794 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 794 ∧ step^[p] (step^[t] 794) = step^[t] 794 :=
  absurd hr (by decide)
private theorem exists_795 (hr : 795 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 795 ∧ step^[p] (step^[t] 795) = step^[t] 795 :=
  absurd hr (by decide)
private theorem exists_796 (hr : 796 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 796 ∧ step^[p] (step^[t] 796) = step^[t] 796 :=
  absurd hr (by decide)
private theorem exists_797 (hr : 797 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 797 ∧ step^[p] (step^[t] 797) = step^[t] 797 :=
  absurd hr (by decide)
private theorem exists_798 (hr : 798 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 798 ∧ step^[p] (step^[t] 798) = step^[t] 798 :=
  absurd hr (by decide)
private theorem exists_799 (hr : 799 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 799 ∧ step^[p] (step^[t] 799) = step^[t] 799 :=
  absurd hr (by decide)
private theorem exists_800 (hr : 800 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 800 ∧ step^[p] (step^[t] 800) = step^[t] 800 :=
  absurd hr (by decide)
private theorem exists_801 (hr : 801 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 801 ∧ step^[p] (step^[t] 801) = step^[t] 801 :=
  absurd hr (by decide)
private theorem exists_802 (hr : 802 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 802 ∧ step^[p] (step^[t] 802) = step^[t] 802 :=
  absurd hr (by decide)
private theorem exists_803 (hr : 803 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 803 ∧ step^[p] (step^[t] 803) = step^[t] 803 :=
  absurd hr (by decide)
private theorem exists_804 (hr : 804 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 804 ∧ step^[p] (step^[t] 804) = step^[t] 804 :=
  absurd hr (by decide)
private theorem exists_805 (hr : 805 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 805 ∧ step^[p] (step^[t] 805) = step^[t] 805 :=
  absurd hr (by decide)
private theorem exists_806 (hr : 806 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 806 ∧ step^[p] (step^[t] 806) = step^[t] 806 :=
  absurd hr (by decide)
private theorem exists_807 (hr : 807 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 807 ∧ step^[p] (step^[t] 807) = step^[t] 807 :=
  absurd hr (by decide)
private theorem exists_808 (hr : 808 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 808 ∧ step^[p] (step^[t] 808) = step^[t] 808 :=
  absurd hr (by decide)
private theorem exists_809 (hr : 809 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 809 ∧ step^[p] (step^[t] 809) = step^[t] 809 :=
  absurd hr (by decide)
private theorem exists_810 (hr : 810 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 810 ∧ step^[p] (step^[t] 810) = step^[t] 810 :=
  absurd hr (by decide)
private theorem exists_811 (hr : 811 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 811 ∧ step^[p] (step^[t] 811) = step^[t] 811 :=
  absurd hr (by decide)
private theorem exists_812 (hr : 812 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 812 ∧ step^[p] (step^[t] 812) = step^[t] 812 :=
  absurd hr (by decide)
private theorem exists_813 (hr : 813 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 813 ∧ step^[p] (step^[t] 813) = step^[t] 813 :=
  absurd hr (by decide)
private theorem exists_814 (hr : 814 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 814 ∧ step^[p] (step^[t] 814) = step^[t] 814 :=
  absurd hr (by decide)
private theorem exists_815 (hr : 815 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 815 ∧ step^[p] (step^[t] 815) = step^[t] 815 :=
  absurd hr (by decide)
private theorem exists_816 (hr : 816 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 816 ∧ step^[p] (step^[t] 816) = step^[t] 816 :=
  absurd hr (by decide)
private theorem exists_817 (hr : 817 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 817 ∧ step^[p] (step^[t] 817) = step^[t] 817 :=
  absurd hr (by decide)
private theorem exists_818 (hr : 818 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 818 ∧ step^[p] (step^[t] 818) = step^[t] 818 :=
  absurd hr (by decide)
private theorem exists_819 (hr : 819 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 819 ∧ step^[p] (step^[t] 819) = step^[t] 819 :=
  absurd hr (by decide)
private theorem exists_820 (hr : 820 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 820 ∧ step^[p] (step^[t] 820) = step^[t] 820 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 820 = 350284) (by decide : step^[15] 350284 = 5960050)) (step_trans (by decide : step^[15] 5960050 = 20281561) (by decide : step^[15] 20281561 = 13803295))) (step_trans (step_trans (by decide : step^[15] 13803295 = 375775) (by decide : step^[15] 375775 = 6393715)) (step_trans (by decide : step^[15] 6393715 = 543932460) (by decide : step^[15] 543932460 = 74038263)))) (step_trans (step_trans (step_trans (by decide : step^[15] 74038263 = 2015575) (by decide : step^[15] 2015575 = 6858894)) (step_trans (by decide : step^[15] 6858894 = 37345) (by decide : step^[15] 37345 = 210))) (step_trans (step_trans (by decide : step^[15] 210 = 18685) (by decide : step^[15] 18685 = 2548)) (step_trans (by decide : step^[15] 2548 = 1740) (by decide : step^[6] 1740 = 60))))) (by decide : step^[3] 60 = 60)
private theorem exists_821 (hr : 821 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 821 ∧ step^[p] (step^[t] 821) = step^[t] 821 :=
  absurd hr (by decide)
private theorem exists_822 (hr : 822 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 822 ∧ step^[p] (step^[t] 822) = step^[t] 822 :=
  absurd hr (by decide)
private theorem exists_823 (hr : 823 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 823 ∧ step^[p] (step^[t] 823) = step^[t] 823 :=
  absurd hr (by decide)
private theorem exists_824 (hr : 824 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 824 ∧ step^[p] (step^[t] 824) = step^[t] 824 :=
  absurd hr (by decide)
private theorem exists_825 (hr : 825 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 825 ∧ step^[p] (step^[t] 825) = step^[t] 825 :=
  absurd hr (by decide)
private theorem exists_826 (hr : 826 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 826 ∧ step^[p] (step^[t] 826) = step^[t] 826 :=
  absurd hr (by decide)
private theorem exists_827 (hr : 827 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 827 ∧ step^[p] (step^[t] 827) = step^[t] 827 :=
  absurd hr (by decide)
private theorem exists_828 (hr : 828 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 828 ∧ step^[p] (step^[t] 828) = step^[t] 828 :=
  absurd hr (by decide)
private theorem exists_829 (hr : 829 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 829 ∧ step^[p] (step^[t] 829) = step^[t] 829 :=
  absurd hr (by decide)
private theorem exists_830 (hr : 830 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 830 ∧ step^[p] (step^[t] 830) = step^[t] 830 :=
  absurd hr (by decide)
private theorem exists_831 (hr : 831 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 831 ∧ step^[p] (step^[t] 831) = step^[t] 831 :=
  absurd hr (by decide)
private theorem exists_832 (hr : 832 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 832 ∧ step^[p] (step^[t] 832) = step^[t] 832 :=
  absurd hr (by decide)
private theorem exists_833 (hr : 833 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 833 ∧ step^[p] (step^[t] 833) = step^[t] 833 :=
  absurd hr (by decide)
private theorem exists_834 (hr : 834 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 834 ∧ step^[p] (step^[t] 834) = step^[t] 834 :=
  absurd hr (by decide)
private theorem exists_835 (hr : 835 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 835 ∧ step^[p] (step^[t] 835) = step^[t] 835 :=
  absurd hr (by decide)
private theorem exists_836 (hr : 836 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 836 ∧ step^[p] (step^[t] 836) = step^[t] 836 :=
  absurd hr (by decide)
private theorem exists_837 (hr : 837 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 837 ∧ step^[p] (step^[t] 837) = step^[t] 837 :=
  absurd hr (by decide)
private theorem exists_838 (hr : 838 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 838 ∧ step^[p] (step^[t] 838) = step^[t] 838 :=
  absurd hr (by decide)
private theorem exists_839 (hr : 839 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 839 ∧ step^[p] (step^[t] 839) = step^[t] 839 :=
  absurd hr (by decide)
private theorem exists_840 (hr : 840 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 840 ∧ step^[p] (step^[t] 840) = step^[t] 840 :=
  absurd hr (by decide)
private theorem exists_841 (hr : 841 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 841 ∧ step^[p] (step^[t] 841) = step^[t] 841 :=
  absurd hr (by decide)
private theorem exists_842 (hr : 842 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 842 ∧ step^[p] (step^[t] 842) = step^[t] 842 :=
  absurd hr (by decide)
private theorem exists_843 (hr : 843 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 843 ∧ step^[p] (step^[t] 843) = step^[t] 843 :=
  absurd hr (by decide)
private theorem exists_844 (hr : 844 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 844 ∧ step^[p] (step^[t] 844) = step^[t] 844 :=
  absurd hr (by decide)
private theorem exists_845 (hr : 845 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 845 ∧ step^[p] (step^[t] 845) = step^[t] 845 :=
  absurd hr (by decide)
private theorem exists_846 (hr : 846 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 846 ∧ step^[p] (step^[t] 846) = step^[t] 846 :=
  absurd hr (by decide)
private theorem exists_847 (hr : 847 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 847 ∧ step^[p] (step^[t] 847) = step^[t] 847 :=
  mk_cycle (by omega) (by decide) (by decide : step^[11] 847 = 75) (by decide : step^[3] 75 = 75)
private theorem exists_848 (hr : 848 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 848 ∧ step^[p] (step^[t] 848) = step^[t] 848 :=
  absurd hr (by decide)
private theorem exists_849 (hr : 849 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 849 ∧ step^[p] (step^[t] 849) = step^[t] 849 :=
  absurd hr (by decide)
private theorem exists_850 (hr : 850 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 850 ∧ step^[p] (step^[t] 850) = step^[t] 850 :=
  absurd hr (by decide)

private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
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
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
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
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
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
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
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

private theorem of_range (n : ℕ) (hlo : 701 ≤ n) (hN : n ≤ 850) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n hlo (Nat.lt_succ_iff.mp h726) h0
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact block_726_750 n h726 (Nat.lt_succ_iff.mp h751) h0
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n h751 (Nat.lt_succ_iff.mp h776) h0
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0
  exact block_826_850 n h826 hN h0

def H1 : Prop := ∀ n : ℕ, 700 < n → n ≤ 850 → n % 27 = 10 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 850 < n → n % 27 = 10 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 701 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 850
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1_H2_R1
