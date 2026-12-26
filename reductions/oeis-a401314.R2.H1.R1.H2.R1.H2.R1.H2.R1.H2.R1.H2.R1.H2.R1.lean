import OMAReductions.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at i = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_751 :
    ∃ t : ℕ, step^[t] (2 * (54 * 751 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 81142 = 1805) (by decide : step^[15] 1805 = 3857)) (by decide : step^[15] 3857 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_752 :
    ∃ t : ℕ, step^[t] (2 * (54 * 752 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 81250 = 1808) (by decide : step^[15] 1808 = 483)) (by decide : step^[15] 483 = 258)) (by decide : step^[15] 258 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_753 :
    ∃ t : ℕ, step^[t] (2 * (54 * 753 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 81358 = 86882) (by decide : step^[15] 86882 = 1934)) (by decide : step^[15] 1934 = 1034)) (by decide : step^[15] 1034 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_754 :
    ∃ t : ℕ, step^[t] (2 * (54 * 754 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 81466 = 1812) (by decide : step^[15] 1812 = 46474)) (by decide : step^[15] 46474 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_755 :
    ∃ t : ℕ, step^[t] (2 * (54 * 755 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 81574 = 174230) (by decide : step^[15] 174230 = 3878)) (by decide : step^[15] 3878 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_756 :
    ∃ t : ℕ, step^[t] (2 * (54 * 756 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 81682 = 21807) (by decide : step^[15] 21807 = 23288)) (by decide : step^[15] 23288 = 518)) (by decide : step^[15] 518 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_757 :
    ∃ t : ℕ, step^[t] (2 * (54 * 757 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 81790 = 174686) (by decide : step^[15] 174686 = 93272)) (by decide : step^[15] 93272 = 24902)) (by decide : step^[15] 24902 = 2218)) (by decide : step^[9] 2218 = 2))⟩
private theorem exists_758 :
    ∃ t : ℕ, step^[t] (2 * (54 * 758 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 81898 = 14579) (by decide : step^[15] 14579 = 31139)) (by decide : step^[15] 31139 = 399046)) (by decide : step^[15] 399046 = 61)) (by decide : step^[15] 61 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_759 :
    ∃ t : ℕ, step^[t] (2 * (54 * 759 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 82006 = 1824) (by decide : step^[15] 1824 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_760 :
    ∃ t : ℕ, step^[t] (2 * (54 * 760 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 82114 = 87694) (by decide : step^[15] 87694 = 46824)) (by decide : step^[15] 46824 = 2086)) (by decide : step^[15] 2086 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_761 :
    ∃ t : ℕ, step^[t] (2 * (54 * 761 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 82222 = 305) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_762 :
    ∃ t : ℕ, step^[t] (2 * (54 * 762 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 82330 = 7330) (by decide : step^[15] 7330 = 326)) (by decide : step^[15] 326 = 2))⟩
private theorem exists_763 :
    ∃ t : ℕ, step^[t] (2 * (54 * 763 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 82438 = 3668) (by decide : step^[15] 3668 = 7836)) (by decide : step^[15] 7836 = 100438)) (by decide : step^[15] 100438 = 26818)) (by decide : step^[15] 26818 = 1193)) (by decide : step^[15] 1193 = 5102)) (by decide : step^[15] 5102 = 10906)) (by decide : step^[15] 10906 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_764 :
    ∃ t : ℕ, step^[t] (2 * (54 * 764 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 82546 = 22038) (by decide : step^[15] 22038 = 23542)) (by decide : step^[15] 23542 = 1047)) (by decide : step^[15] 1047 = 559)) (by decide : step^[15] 559 = 1196)) (by decide : step^[15] 1196 = 320)) (by decide : step^[15] 320 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_765 :
    ∃ t : ℕ, step^[t] (2 * (54 * 765 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 82654 = 7355) (by decide : step^[15] 7355 = 31426)) (by decide : step^[15] 31426 = 349)) (by decide : step^[15] 349 = 374)) (by decide : step^[15] 374 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_766 :
    ∃ t : ℕ, step^[t] (2 * (54 * 766 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 82762 = 7366) (by decide : step^[15] 7366 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_767 :
    ∃ t : ℕ, step^[t] (2 * (54 * 767 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 82870 = 3687) (by decide : step^[15] 3687 = 15754)) (by decide : step^[14] 15754 = 2))⟩
private theorem exists_768 :
    ∃ t : ℕ, step^[t] (2 * (54 * 768 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 82978 = 154) (by decide : step^[14] 154 = 2))⟩
private theorem exists_769 :
    ∃ t : ℕ, step^[t] (2 * (54 * 769 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 83086 = 1848) (by decide : step^[15] 1848 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_770 :
    ∃ t : ℕ, step^[t] (2 * (54 * 770 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 83194 = 177694) (by decide : step^[15] 177694 = 1318)) (by decide : step^[15] 1318 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_771 :
    ∃ t : ℕ, step^[t] (2 * (54 * 771 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 83302 = 3707) (by decide : step^[15] 3707 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_772 :
    ∃ t : ℕ, step^[t] (2 * (54 * 772 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 83410 = 44537) (by decide : step^[15] 44537 = 23782)) (by decide : step^[15] 23782 = 1058)) (by decide : step^[15] 1058 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_773 :
    ∃ t : ℕ, step^[t] (2 * (54 * 773 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 83518 = 178378) (by decide : step^[15] 178378 = 15875)) (by decide : step^[15] 15875 = 33910)) (by decide : step^[15] 33910 = 1510)) (by decide : step^[15] 1510 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_774 :
    ∃ t : ℕ, step^[t] (2 * (54 * 774 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 83626 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_775 :
    ∃ t : ℕ, step^[t] (2 * (54 * 775 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 83734 = 178846) (by decide : step^[15] 178846 = 15915)) (by decide : step^[15] 15915 = 708)) (by decide : step^[15] 708 = 189)) (by decide : step^[15] 189 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_776 :
    ∃ t : ℕ, step^[t] (2 * (54 * 776 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 83842 = 1865) (by decide : step^[15] 1865 = 332)) (by decide : step^[15] 332 = 358)) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_777 :
    ∃ t : ℕ, step^[t] (2 * (54 * 777 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 83950 = 3735) (by decide : step^[15] 3735 = 47878)) (by decide : step^[15] 47878 = 177)) (by decide : step^[15] 177 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_778 :
    ∃ t : ℕ, step^[t] (2 * (54 * 778 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 84058 = 3742) (by decide : step^[15] 3742 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_779 :
    ∃ t : ℕ, step^[t] (2 * (54 * 779 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 84166 = 3746) (by decide : step^[15] 3746 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_780 :
    ∃ t : ℕ, step^[t] (2 * (54 * 780 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 84274 = 938) (by decide : step^[13] 938 = 2))⟩
private theorem exists_781 :
    ∃ t : ℕ, step^[t] (2 * (54 * 781 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 84382 = 15018) (by decide : step^[15] 15018 = 2))⟩
private theorem exists_782 :
    ∃ t : ℕ, step^[t] (2 * (54 * 782 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 84490 = 78) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_783 :
    ∃ t : ℕ, step^[t] (2 * (54 * 783 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 84598 = 3766) (by decide : step^[15] 3766 = 2012)) (by decide : step^[15] 2012 = 1078)) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_784 :
    ∃ t : ℕ, step^[t] (2 * (54 * 784 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 84706 = 78) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_785 :
    ∃ t : ℕ, step^[t] (2 * (54 * 785 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 84814 = 90574) (by decide : step^[15] 90574 = 48362)) (by decide : step^[15] 48362 = 4306)) (by decide : step^[15] 4306 = 383)) (by decide : step^[15] 383 = 19682)) (by decide : step^[15] 19682 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_786 :
    ∃ t : ℕ, step^[t] (2 * (54 * 786 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 84922 = 15118) (by decide : step^[15] 15118 = 674)) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_787 :
    ∃ t : ℕ, step^[t] (2 * (54 * 787 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 85030 = 3783) (by decide : step^[15] 3783 = 168)) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_788 :
    ∃ t : ℕ, step^[t] (2 * (54 * 788 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 85138 = 90922) (by decide : step^[15] 90922 = 8098)) (by decide : step^[15] 8098 = 180)) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_789 :
    ∃ t : ℕ, step^[t] (2 * (54 * 789 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 85246 = 182067) (by decide : step^[15] 182067 = 388850)) (by decide : step^[15] 388850 = 415246)) (by decide : step^[15] 415246 = 443434)) (by decide : step^[15] 443434 = 4934)) (by decide : step^[15] 4934 = 440)) (by decide : step^[15] 440 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_790 :
    ∃ t : ℕ, step^[t] (2 * (54 * 790 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 85354 = 950) (by decide : step^[15] 950 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_791 :
    ∃ t : ℕ, step^[t] (2 * (54 * 791 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 85462 = 45634) (by decide : step^[15] 45634 = 84)) (by decide : step^[15] 84 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_792 :
    ∃ t : ℕ, step^[t] (2 * (54 * 792 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 85570 = 39) (by decide : step^[15] 39 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_793 :
    ∃ t : ℕ, step^[t] (2 * (54 * 793 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 85678 = 3812) (by decide : step^[15] 3812 = 2038)) (by decide : step^[15] 2038 = 1090)) (by decide : step^[15] 1090 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_794 :
    ∃ t : ℕ, step^[t] (2 * (54 * 794 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 85786 = 159) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_795 :
    ∃ t : ℕ, step^[t] (2 * (54 * 795 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 85894 = 45866) (by decide : step^[15] 45866 = 170)) (by decide : step^[3] 170 = 2))⟩
private theorem exists_796 :
    ∃ t : ℕ, step^[t] (2 * (54 * 796 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86002 = 45922) (by decide : step^[15] 45922 = 1022)) (by decide : step^[15] 1022 = 4373)) (by decide : step^[15] 4373 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_797 :
    ∃ t : ℕ, step^[t] (2 * (54 * 797 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86110 = 45978) (by decide : step^[15] 45978 = 1023)) (by decide : step^[15] 1023 = 104974)) (by decide : step^[15] 104974 = 224206)) (by decide : step^[15] 224206 = 239426)) (by decide : step^[15] 239426 = 63922)) (by decide : step^[15] 63922 = 1422)) (by decide : step^[15] 1422 = 382)) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_798 :
    ∃ t : ℕ, step^[t] (2 * (54 * 798 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86218 = 3838) (by decide : step^[15] 3838 = 16402)) (by decide : step^[15] 16402 = 730)) (by decide : step^[15] 730 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_799 :
    ∃ t : ℕ, step^[t] (2 * (54 * 799 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86326 = 46094) (by decide : step^[15] 46094 = 24614)) (by decide : step^[15] 24614 = 1095)) (by decide : step^[15] 1095 = 585)) (by decide : step^[15] 585 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_800 :
    ∃ t : ℕ, step^[t] (2 * (54 * 800 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86434 = 23078) (by decide : step^[15] 23078 = 24650)) (by decide : step^[15] 24650 = 1097)) (by decide : step^[15] 1097 = 195)) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_801 :
    ∃ t : ℕ, step^[t] (2 * (54 * 801 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86542 = 7701) (by decide : step^[15] 7701 = 1030)) (by decide : step^[15] 1030 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_802 :
    ∃ t : ℕ, step^[t] (2 * (54 * 802 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 86650 = 642) (by decide : step^[14] 642 = 2))⟩
private theorem exists_803 :
    ∃ t : ℕ, step^[t] (2 * (54 * 803 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86758 = 7721) (by decide : step^[15] 7721 = 16493)) (by decide : step^[15] 16493 = 17614)) (by decide : step^[15] 17614 = 1567)) (by decide : step^[15] 1567 = 1674)) (by decide : step^[15] 1674 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_804 :
    ∃ t : ℕ, step^[t] (2 * (54 * 804 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86866 = 185530) (by decide : step^[15] 185530 = 1376)) (by decide : step^[15] 1376 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_805 :
    ∃ t : ℕ, step^[t] (2 * (54 * 805 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86974 = 371518) (by decide : step^[15] 371518 = 396735)) (by decide : step^[15] 396735 = 1694651)) (by decide : step^[15] 1694651 = 150806)) (by decide : step^[15] 150806 = 6710)) (by decide : step^[15] 6710 = 14336)) (by decide : step^[15] 14336 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_806 :
    ∃ t : ℕ, step^[t] (2 * (54 * 806 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 87082 = 969) (by decide : step^[15] 969 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_807 :
    ∃ t : ℕ, step^[t] (2 * (54 * 807 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 87190 = 1940) (by decide : step^[15] 1940 = 2074)) (by decide : step^[15] 2074 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_808 :
    ∃ t : ℕ, step^[t] (2 * (54 * 808 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 87298 = 23307) (by decide : step^[15] 23307 = 49786)) (by decide : step^[15] 49786 = 184)) (by decide : step^[9] 184 = 2))⟩
private theorem exists_809 :
    ∃ t : ℕ, step^[t] (2 * (54 * 809 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 87406 = 7778) (by decide : step^[15] 7778 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_810 :
    ∃ t : ℕ, step^[t] (2 * (54 * 810 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 87514 = 3894) (by decide : step^[15] 3894 = 4162)) (by decide : step^[15] 4162 = 185)) (by decide : step^[15] 185 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_811 :
    ∃ t : ℕ, step^[t] (2 * (54 * 811 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 87622 = 162) (by decide : step^[14] 162 = 2))⟩
private theorem exists_812 :
    ∃ t : ℕ, step^[t] (2 * (54 * 812 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 87730 = 1952) (by decide : step^[15] 1952 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_813 :
    ∃ t : ℕ, step^[t] (2 * (54 * 813 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 87838 = 3908) (by decide : step^[15] 3908 = 50098)) (by decide : step^[15] 50098 = 1115)) (by decide : step^[15] 1115 = 2384)) (by decide : step^[15] 2384 = 318)) (by decide : step^[15] 318 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_814 :
    ∃ t : ℕ, step^[t] (2 * (54 * 814 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 87946 = 82) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_815 :
    ∃ t : ℕ, step^[t] (2 * (54 * 815 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 88054 = 23508) (by decide : step^[15] 23508 = 602518)) (by decide : step^[15] 602518 = 13404)) (by decide : step^[15] 13404 = 596)) (by decide : step^[15] 596 = 1275)) (by decide : step^[15] 1275 = 2726)) (by decide : step^[15] 2726 = 11662)) (by decide : step^[15] 11662 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_816 :
    ∃ t : ℕ, step^[t] (2 * (54 * 816 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 88162 = 3923) (by decide : step^[15] 3923 = 4190)) (by decide : step^[15] 4190 = 2238)) (by decide : step^[15] 2238 = 4786)) (by decide : step^[15] 4786 = 1282)) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_817 :
    ∃ t : ℕ, step^[t] (2 * (54 * 817 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 88270 = 94263) (by decide : step^[15] 94263 = 2415886)) (by decide : step^[15] 2415886 = 644966)) (by decide : step^[15] 644966 = 2391)) (by decide : step^[15] 2391 = 5110)) (by decide : step^[15] 5110 = 227)) (by decide : step^[15] 227 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_818 :
    ∃ t : ℕ, step^[t] (2 * (54 * 818 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 88378 = 7865) (by decide : step^[15] 7865 = 4202)) (by decide : step^[15] 4202 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_819 :
    ∃ t : ℕ, step^[t] (2 * (54 * 819 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 88486 = 15749) (by decide : step^[15] 15749 = 16820)) (by decide : step^[15] 16820 = 17963)) (by decide : step^[15] 17963 = 66)) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_820 :
    ∃ t : ℕ, step^[t] (2 * (54 * 820 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 88594 = 11826) (by decide : step^[15] 11826 = 25270)) (by decide : step^[15] 25270 = 1124)) (by decide : step^[15] 1124 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_821 :
    ∃ t : ℕ, step^[t] (2 * (54 * 821 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 88702 = 378898) (by decide : step^[15] 378898 = 202310)) (by decide : step^[15] 202310 = 4502)) (by decide : step^[15] 4502 = 2410)) (by decide : step^[9] 2410 = 2))⟩
private theorem exists_822 :
    ∃ t : ℕ, step^[t] (2 * (54 * 822 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 88810 = 329) (by decide : step^[15] 329 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_823 :
    ∃ t : ℕ, step^[t] (2 * (54 * 823 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 88918 = 23739) (by decide : step^[15] 23739 = 101410)) (by decide : step^[15] 101410 = 2258)) (by decide : step^[15] 2258 = 100)) (by decide : step^[9] 100 = 2))⟩
private theorem exists_824 :
    ∃ t : ℕ, step^[t] (2 * (54 * 824 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 89026 = 95074) (by decide : step^[15] 95074 = 1058)) (by decide : step^[15] 1058 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_825 :
    ∃ t : ℕ, step^[t] (2 * (54 * 825 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 89134 = 3966) (by decide : step^[15] 3966 = 8474)) (by decide : step^[15] 8474 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_826 :
    ∃ t : ℕ, step^[t] (2 * (54 * 826 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 89242 = 165) (by decide : step^[14] 165 = 2))⟩
private theorem exists_827 :
    ∃ t : ℕ, step^[t] (2 * (54 * 827 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 89350 = 166) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_828 :
    ∃ t : ℕ, step^[t] (2 * (54 * 828 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 89458 = 47770) (by decide : step^[15] 47770 = 8504)) (by decide : step^[15] 8504 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_829 :
    ∃ t : ℕ, step^[t] (2 * (54 * 829 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 89566 = 191294) (by decide : step^[15] 191294 = 204279)) (by decide : step^[15] 204279 = 436289)) (by decide : step^[15] 436289 = 465910)) (by decide : step^[15] 465910 = 20730)) (by decide : step^[15] 20730 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_830 :
    ∃ t : ℕ, step^[t] (2 * (54 * 830 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 89674 = 1995) (by decide : step^[15] 1995 = 89)) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_831 :
    ∃ t : ℕ, step^[t] (2 * (54 * 831 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 89782 = 47939) (by decide : step^[15] 47939 = 6399)) (by decide : step^[15] 6399 = 656098)) (by decide : step^[15] 656098 = 608)) (by decide : step^[15] 608 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_832 :
    ∃ t : ℕ, step^[t] (2 * (54 * 832 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 89890 = 24002) (by decide : step^[15] 24002 = 12818)) (by decide : step^[15] 12818 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_833 :
    ∃ t : ℕ, step^[t] (2 * (54 * 833 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 89998 = 24027) (by decide : step^[15] 24027 = 2138)) (by decide : step^[13] 2138 = 2))⟩
private theorem exists_834 :
    ∃ t : ℕ, step^[t] (2 * (54 * 834 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 90106 = 384910) (by decide : step^[15] 384910 = 102759)) (by decide : step^[15] 102759 = 438938)) (by decide : step^[15] 438938 = 39062)) (by decide : step^[15] 39062 = 72)) (by decide : step^[15] 72 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_835 :
    ∃ t : ℕ, step^[t] (2 * (54 * 835 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 90214 = 4014) (by decide : step^[15] 4014 = 357)) (by decide : step^[14] 357 = 2))⟩
private theorem exists_836 :
    ∃ t : ℕ, step^[t] (2 * (54 * 836 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 90322 = 8038) (by decide : step^[15] 8038 = 2))⟩
private theorem exists_837 :
    ∃ t : ℕ, step^[t] (2 * (54 * 837 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 90430 = 193139) (by decide : step^[15] 193139 = 2474986)) (by decide : step^[15] 2474986 = 110124)) (by decide : step^[15] 110124 = 29400)) (by decide : step^[15] 29400 = 654)) (by decide : step^[15] 654 = 701)) (by decide : step^[15] 701 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_838 :
    ∃ t : ℕ, step^[t] (2 * (54 * 838 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 90538 = 168) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_839 :
    ∃ t : ℕ, step^[t] (2 * (54 * 839 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 90646 = 1008) (by decide : step^[15] 1008 = 6470)) (by decide : step^[15] 6470 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_840 :
    ∃ t : ℕ, step^[t] (2 * (54 * 840 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 90754 = 1010) (by decide : step^[15] 1010 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_841 :
    ∃ t : ℕ, step^[t] (2 * (54 * 841 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 90862 = 16172) (by decide : step^[15] 16172 = 8636)) (by decide : step^[15] 8636 = 110686)) (by decide : step^[15] 110686 = 59100)) (by decide : step^[15] 59100 = 657)) (by decide : step^[15] 657 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_842 :
    ∃ t : ℕ, step^[t] (2 * (54 * 842 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 90970 = 24290) (by decide : step^[15] 24290 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_843 :
    ∃ t : ℕ, step^[t] (2 * (54 * 843 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 91078 = 84) (by decide : step^[15] 84 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_844 :
    ∃ t : ℕ, step^[t] (2 * (54 * 844 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 91186 = 4058) (by decide : step^[15] 4058 = 90)) (by decide : step^[9] 90 = 2))⟩
private theorem exists_845 :
    ∃ t : ℕ, step^[t] (2 * (54 * 845 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 91294 = 8124) (by decide : step^[15] 8124 = 4338)) (by decide : step^[15] 4338 = 2318)) (by decide : step^[15] 2318 = 2482)) (by decide : step^[15] 2482 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_846 :
    ∃ t : ℕ, step^[t] (2 * (54 * 846 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 91402 = 48814) (by decide : step^[15] 48814 = 13034)) (by decide : step^[15] 13034 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_847 :
    ∃ t : ℕ, step^[t] (2 * (54 * 847 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 91510 = 97726) (by decide : step^[15] 97726 = 17393)) (by decide : step^[15] 17393 = 774)) (by decide : step^[15] 774 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_848 :
    ∃ t : ℕ, step^[t] (2 * (54 * 848 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 91618 = 170) (by decide : step^[3] 170 = 2))⟩
private theorem exists_849 :
    ∃ t : ℕ, step^[t] (2 * (54 * 849 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 91726 = 195910) (by decide : step^[15] 195910 = 34870)) (by decide : step^[15] 34870 = 37239)) (by decide : step^[15] 37239 = 954422)) (by decide : step^[15] 954422 = 1019202)) (by decide : step^[15] 1019202 = 22674)) (by decide : step^[15] 22674 = 24218)) (by decide : step^[15] 24218 = 2156)) (by decide : step^[15] 2156 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_850 :
    ∃ t : ℕ, step^[t] (2 * (54 * 850 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 91834 = 2043) (by decide : step^[15] 2043 = 2183)) (by decide : step^[15] 2183 = 194)) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_851 :
    ∃ t : ℕ, step^[t] (2 * (54 * 851 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 91942 = 4091) (by decide : step^[15] 4091 = 4370)) (by decide : step^[15] 4370 = 4670)) (by decide : step^[15] 4670 = 4990)) (by decide : step^[15] 4990 = 10661)) (by decide : step^[15] 10661 = 474)) (by decide : step^[15] 474 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_852 :
    ∃ t : ℕ, step^[t] (2 * (54 * 852 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 92050 = 170) (by decide : step^[3] 170 = 2))⟩
private theorem exists_853 :
    ∃ t : ℕ, step^[t] (2 * (54 * 853 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 92158 = 393659) (by decide : step^[15] 393659 = 35031)) (by decide : step^[15] 35031 = 18706)) (by decide : step^[15] 18706 = 19979)) (by decide : step^[15] 19979 = 1778)) (by decide : step^[15] 1778 = 951)) (by decide : step^[15] 951 = 2033)) (by decide : step^[15] 2033 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_854 :
    ∃ t : ℕ, step^[t] (2 * (54 * 854 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 92266 = 85) (by decide : step^[15] 85 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_855 :
    ∃ t : ℕ, step^[t] (2 * (54 * 855 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 92374 = 24662) (by decide : step^[15] 24662 = 13174)) (by decide : step^[15] 13174 = 14074)) (by decide : step^[15] 14074 = 2506)) (by decide : step^[15] 2506 = 674)) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_856 :
    ∃ t : ℕ, step^[t] (2 * (54 * 856 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 92482 = 49382) (by decide : step^[15] 49382 = 549)) (by decide : step^[15] 549 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_857 :
    ∃ t : ℕ, step^[t] (2 * (54 * 857 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 92590 = 171) (by decide : step^[15] 171 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_858 :
    ∃ t : ℕ, step^[t] (2 * (54 * 858 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 92698 = 4126) (by decide : step^[15] 4126 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_859 :
    ∃ t : ℕ, step^[t] (2 * (54 * 859 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 92806 = 49558) (by decide : step^[15] 49558 = 13234)) (by decide : step^[15] 13234 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_860 :
    ∃ t : ℕ, step^[t] (2 * (54 * 860 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 92914 = 99224) (by decide : step^[15] 99224 = 26494)) (by decide : step^[15] 26494 = 56588)) (by decide : step^[15] 56588 = 2518)) (by decide : step^[15] 2518 = 1346)) (by decide : step^[15] 1346 = 180)) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_861 :
    ∃ t : ℕ, step^[t] (2 * (54 * 861 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 93022 = 49670) (by decide : step^[15] 49670 = 2210)) (by decide : step^[15] 2210 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_862 :
    ∃ t : ℕ, step^[t] (2 * (54 * 862 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 93130 = 99466) (by decide : step^[15] 99466 = 4427)) (by decide : step^[15] 4427 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_863 :
    ∃ t : ℕ, step^[t] (2 * (54 * 863 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 93238 = 199138) (by decide : step^[15] 199138 = 184)) (by decide : step^[9] 184 = 2))⟩
private theorem exists_864 :
    ∃ t : ℕ, step^[t] (2 * (54 * 864 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 93346 = 49846) (by decide : step^[15] 49846 = 2218)) (by decide : step^[9] 2218 = 2))⟩
private theorem exists_865 :
    ∃ t : ℕ, step^[t] (2 * (54 * 865 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 93454 = 1039) (by decide : step^[15] 1039 = 1110)) (by decide : step^[15] 1110 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_866 :
    ∃ t : ℕ, step^[t] (2 * (54 * 866 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 93562 = 4163) (by decide : step^[15] 4163 = 92)) (by decide : step^[15] 92 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_867 :
    ∃ t : ℕ, step^[t] (2 * (54 * 867 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 93670 = 100034) (by decide : step^[15] 100034 = 53414)) (by decide : step^[15] 53414 = 4753)) (by decide : step^[15] 4753 = 2542)) (by decide : step^[15] 2542 = 113)) (by decide : step^[5] 113 = 2))⟩
private theorem exists_868 :
    ∃ t : ℕ, step^[t] (2 * (54 * 868 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 93778 = 8345) (by decide : step^[15] 8345 = 371)) (by decide : step^[15] 371 = 9538)) (by decide : step^[15] 9538 = 1274)) (by decide : step^[15] 1274 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_869 :
    ∃ t : ℕ, step^[t] (2 * (54 * 869 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 93886 = 4178) (by decide : step^[15] 4178 = 2232)) (by decide : step^[15] 2232 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_870 :
    ∃ t : ℕ, step^[t] (2 * (54 * 870 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 93994 = 4184) (by decide : step^[15] 4184 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_871 :
    ∃ t : ℕ, step^[t] (2 * (54 * 871 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 94102 = 43) (by decide : step^[15] 43 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_872 :
    ∃ t : ℕ, step^[t] (2 * (54 * 872 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 94210 = 6288) (by decide : step^[15] 6288 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_873 :
    ∃ t : ℕ, step^[t] (2 * (54 * 873 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 94318 = 201446) (by decide : step^[15] 201446 = 17927)) (by decide : step^[15] 17927 = 1595)) (by decide : step^[15] 1595 = 854)) (by decide : step^[15] 854 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_874 :
    ∃ t : ℕ, step^[t] (2 * (54 * 874 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 94426 = 8403) (by decide : step^[15] 8403 = 4487)) (by decide : step^[15] 4487 = 16)) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_875 :
    ∃ t : ℕ, step^[t] (2 * (54 * 875 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 94534 = 8414) (by decide : step^[15] 8414 = 8987)) (by decide : step^[15] 8987 = 38393)) (by decide : step^[15] 38393 = 41002)) (by decide : step^[15] 41002 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_876 :
    ∃ t : ℕ, step^[t] (2 * (54 * 876 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 94642 = 8423) (by decide : step^[15] 8423 = 749)) (by decide : step^[15] 749 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_877 :
    ∃ t : ℕ, step^[t] (2 * (54 * 877 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 94750 = 8432) (by decide : step^[15] 8432 = 187)) (by decide : step^[15] 187 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_878 :
    ∃ t : ℕ, step^[t] (2 * (54 * 878 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 94858 = 4222) (by decide : step^[15] 4222 = 9022)) (by decide : step^[15] 9022 = 9636)) (by decide : step^[15] 9636 = 10294)) (by decide : step^[15] 10294 = 10995)) (by decide : step^[15] 10995 = 11742)) (by decide : step^[15] 11742 = 25082)) (by decide : step^[15] 25082 = 2232)) (by decide : step^[15] 2232 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_879 :
    ∃ t : ℕ, step^[t] (2 * (54 * 879 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 94966 = 25354) (by decide : step^[15] 25354 = 564)) (by decide : step^[15] 564 = 302)) (by decide : step^[8] 302 = 2))⟩
private theorem exists_880 :
    ∃ t : ℕ, step^[t] (2 * (54 * 880 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 95074 = 1058) (by decide : step^[15] 1058 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_881 :
    ∃ t : ℕ, step^[t] (2 * (54 * 881 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 95182 = 203290) (by decide : step^[15] 203290 = 4523)) (by decide : step^[15] 4523 = 4832)) (by decide : step^[15] 4832 = 2582)) (by decide : step^[15] 2582 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_882 :
    ∃ t : ℕ, step^[t] (2 * (54 * 882 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 95290 = 2120) (by decide : step^[15] 2120 = 2267)) (by decide : step^[15] 2267 = 4846)) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_883 :
    ∃ t : ℕ, step^[t] (2 * (54 * 883 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 95398 = 16979) (by decide : step^[15] 16979 = 18132)) (by decide : step^[15] 18132 = 1613)) (by decide : step^[15] 1613 = 20686)) (by decide : step^[15] 20686 = 22092)) (by decide : step^[15] 22092 = 11798)) (by decide : step^[15] 11798 = 262)) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_884 :
    ∃ t : ℕ, step^[t] (2 * (54 * 884 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 95506 = 4249) (by decide : step^[15] 4249 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_885 :
    ∃ t : ℕ, step^[t] (2 * (54 * 885 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 95614 = 102105) (by decide : step^[15] 102105 = 378)) (by decide : step^[15] 378 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_886 :
    ∃ t : ℕ, step^[t] (2 * (54 * 886 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 95722 = 177) (by decide : step^[15] 177 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_887 :
    ∃ t : ℕ, step^[t] (2 * (54 * 887 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 95830 = 25586) (by decide : step^[15] 25586 = 284)) (by decide : step^[15] 284 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_888 :
    ∃ t : ℕ, step^[t] (2 * (54 * 888 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 95938 = 51227) (by decide : step^[15] 51227 = 109410)) (by decide : step^[15] 109410 = 101)) (by decide : step^[15] 101 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_889 :
    ∃ t : ℕ, step^[t] (2 * (54 * 889 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 96046 = 4274) (by decide : step^[15] 4274 = 95)) (by decide : step^[15] 95 = 102)) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_890 :
    ∃ t : ℕ, step^[t] (2 * (54 * 890 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 96154 = 8558) (by decide : step^[15] 8558 = 18286)) (by decide : step^[15] 18286 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_891 :
    ∃ t : ℕ, step^[t] (2 * (54 * 891 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 96262 = 51406) (by decide : step^[15] 51406 = 54897)) (by decide : step^[15] 54897 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_892 :
    ∃ t : ℕ, step^[t] (2 * (54 * 892 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 96370 = 25730) (by decide : step^[15] 25730 = 574)) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_893 :
    ∃ t : ℕ, step^[t] (2 * (54 * 893 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 96478 = 103028) (by decide : step^[15] 103028 = 27506)) (by decide : step^[15] 27506 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_894 :
    ∃ t : ℕ, step^[t] (2 * (54 * 894 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 96586 = 4298) (by decide : step^[14] 4298 = 2))⟩
private theorem exists_895 :
    ∃ t : ℕ, step^[t] (2 * (54 * 895 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 96694 = 4302) (by decide : step^[15] 4302 = 4596)) (by decide : step^[15] 4596 = 117826)) (by decide : step^[15] 117826 = 2621)) (by decide : step^[15] 2621 = 1400)) (by decide : step^[15] 1400 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_896 :
    ∃ t : ℕ, step^[t] (2 * (54 * 896 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 96802 = 179) (by decide : step^[15] 179 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_897 :
    ∃ t : ℕ, step^[t] (2 * (54 * 897 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 96910 = 103490) (by decide : step^[15] 103490 = 4606)) (by decide : step^[15] 4606 = 19682)) (by decide : step^[15] 19682 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_898 :
    ∃ t : ℕ, step^[t] (2 * (54 * 898 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 97018 = 719) (by decide : step^[15] 719 = 18454)) (by decide : step^[15] 18454 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_899 :
    ∃ t : ℕ, step^[t] (2 * (54 * 899 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 97126 = 2162) (by decide : step^[15] 2162 = 290)) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_900 :
    ∃ t : ℕ, step^[t] (2 * (54 * 900 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 97234 = 51918) (by decide : step^[15] 51918 = 110888)) (by decide : step^[15] 110888 = 59208)) (by decide : step^[15] 59208 = 2634)) (by decide : step^[15] 2634 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩

private theorem block_751_775 (i : ℕ) (hlo : 751 ≤ i) (hhi : i ≤ 775) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
private theorem block_776_800 (i : ℕ) (hlo : 776 ≤ i) (hhi : i ≤ 800) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
private theorem block_801_825 (i : ℕ) (hlo : 801 ≤ i) (hhi : i ≤ 825) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
private theorem block_826_850 (i : ℕ) (hlo : 826 ≤ i) (hhi : i ≤ 850) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
private theorem block_851_875 (i : ℕ) (hlo : 851 ≤ i) (hhi : i ≤ 875) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
private theorem block_876_900 (i : ℕ) (hlo : 876 ≤ i) (hhi : i ≤ 900) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900

private theorem of_range (i : ℕ) (hlo : 751 ≤ i) (hN : i ≤ 900) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  rcases Nat.lt_or_ge i 776 with h776 | h776
  · exact block_751_775 i hlo (Nat.lt_succ_iff.mp h776)
  rcases Nat.lt_or_ge i 801 with h801 | h801
  · exact block_776_800 i h776 (Nat.lt_succ_iff.mp h801)
  rcases Nat.lt_or_ge i 826 with h826 | h826
  · exact block_801_825 i h801 (Nat.lt_succ_iff.mp h826)
  rcases Nat.lt_or_ge i 851 with h851 | h851
  · exact block_826_850 i h826 (Nat.lt_succ_iff.mp h851)
  rcases Nat.lt_or_ge i 876 with h876 | h876
  · exact block_851_875 i h851 (Nat.lt_succ_iff.mp h876)
  exact block_876_900 i h876 hN

def H1 : Prop := ∀ i : ℕ, 750 < i → i ≤ 900 → ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

def H2 : Prop := ∀ i : ℕ, 900 < i → ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 751 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 900
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
