import OMAReductions.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at i = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_751 :
    ∃ t : ℕ, step^[t] (2 * (27 * 751 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40580 = 10834) (by decide : step^[15] 10834 = 23146)) (by decide : step^[15] 23146 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_752 :
    ∃ t : ℕ, step^[t] (2 * (27 * 752 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40634 = 3617) (by decide : step^[15] 3617 = 1934)) (by decide : step^[15] 1934 = 1034)) (by decide : step^[15] 1034 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_753 :
    ∃ t : ℕ, step^[t] (2 * (27 * 753 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40688 = 43451) (by decide : step^[15] 43451 = 92806)) (by decide : step^[15] 92806 = 49558)) (by decide : step^[15] 49558 = 13234)) (by decide : step^[15] 13234 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_754 :
    ∃ t : ℕ, step^[t] (2 * (27 * 754 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 40742 = 3626) (by decide : step^[7] 3626 = 2))⟩
private theorem exists_755 :
    ∃ t : ℕ, step^[t] (2 * (27 * 755 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 40796 = 907) (by decide : step^[15] 907 = 3886)) (by decide : step^[15] 3886 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_756 :
    ∃ t : ℕ, step^[t] (2 * (27 * 756 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40850 = 43630) (by decide : step^[15] 43630 = 93190)) (by decide : step^[15] 93190 = 2074)) (by decide : step^[15] 2074 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_757 :
    ∃ t : ℕ, step^[t] (2 * (27 * 757 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40904 = 21842) (by decide : step^[15] 21842 = 46655)) (by decide : step^[15] 46655 = 1195742)) (by decide : step^[15] 1195742 = 2553802)) (by decide : step^[15] 2553802 = 4734)) (by decide : step^[15] 4734 = 20230)) (by decide : step^[15] 20230 = 450)) (by decide : step^[15] 450 = 485)) (by decide : step^[15] 485 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_758 :
    ∃ t : ℕ, step^[t] (2 * (27 * 758 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40958 = 174959) (by decide : step^[15] 174959 = 373670)) (by decide : step^[15] 373670 = 16626)) (by decide : step^[15] 16626 = 8879)) (by decide : step^[15] 8879 = 1580)) (by decide : step^[15] 1580 = 845)) (by decide : step^[15] 845 = 903)) (by decide : step^[15] 903 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_759 :
    ∃ t : ℕ, step^[t] (2 * (27 * 759 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41012 = 43798) (by decide : step^[15] 43798 = 3898)) (by decide : step^[15] 3898 = 347)) (by decide : step^[15] 347 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_760 :
    ∃ t : ℕ, step^[t] (2 * (27 * 760 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 41066 = 1834) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_761 :
    ∃ t : ℕ, step^[t] (2 * (27 * 761 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 41120 = 458) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_762 :
    ∃ t : ℕ, step^[t] (2 * (27 * 762 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41174 = 21986) (by decide : step^[15] 21986 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_763 :
    ∃ t : ℕ, step^[t] (2 * (27 * 763 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41228 = 3670) (by decide : step^[15] 3670 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_764 :
    ∃ t : ℕ, step^[t] (2 * (27 * 764 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41282 = 11022) (by decide : step^[15] 11022 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_765 :
    ∃ t : ℕ, step^[t] (2 * (27 * 765 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 41336 = 922) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_766 :
    ∃ t : ℕ, step^[t] (2 * (27 * 766 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41390 = 44206) (by decide : step^[15] 44206 = 1967)) (by decide : step^[15] 1967 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_767 :
    ∃ t : ℕ, step^[t] (2 * (27 * 767 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41444 = 22130) (by decide : step^[15] 22130 = 5909)) (by decide : step^[15] 5909 = 3158)) (by decide : step^[15] 3158 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_768 :
    ∃ t : ℕ, step^[t] (2 * (27 * 768 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 41498 = 154) (by decide : step^[14] 154 = 2))⟩
private theorem exists_769 :
    ∃ t : ℕ, step^[t] (2 * (27 * 769 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 41552 = 266246) (by decide : step^[15] 266246 = 2962)) (by decide : step^[15] 2962 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_770 :
    ∃ t : ℕ, step^[t] (2 * (27 * 770 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41606 = 1851) (by decide : step^[15] 1851 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_771 :
    ∃ t : ℕ, step^[t] (2 * (27 * 771 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41660 = 533870) (by decide : step^[15] 533870 = 23754)) (by decide : step^[15] 23754 = 530)) (by decide : step^[15] 530 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_772 :
    ∃ t : ℕ, step^[t] (2 * (27 * 772 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41714 = 44549) (by decide : step^[15] 44549 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_773 :
    ∃ t : ℕ, step^[t] (2 * (27 * 773 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41768 = 11151) (by decide : step^[15] 11151 = 23818)) (by decide : step^[15] 23818 = 530)) (by decide : step^[15] 530 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_774 :
    ∃ t : ℕ, step^[t] (2 * (27 * 774 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 41822 = 930) (by decide : step^[15] 930 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_775 :
    ∃ t : ℕ, step^[t] (2 * (27 * 775 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41876 = 3726) (by decide : step^[15] 3726 = 3982)) (by decide : step^[15] 3982 = 88)) (by decide : step^[15] 88 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_776 :
    ∃ t : ℕ, step^[t] (2 * (27 * 776 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41930 = 11198) (by decide : step^[15] 11198 = 47842)) (by decide : step^[15] 47842 = 1066)) (by decide : step^[15] 1066 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_777 :
    ∃ t : ℕ, step^[t] (2 * (27 * 777 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41984 = 5604) (by decide : step^[15] 5604 = 2993)) (by decide : step^[15] 2993 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_778 :
    ∃ t : ℕ, step^[t] (2 * (27 * 778 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42038 = 44894) (by decide : step^[15] 44894 = 3995)) (by decide : step^[15] 3995 = 355)) (by decide : step^[15] 355 = 95)) (by decide : step^[15] 95 = 102)) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_779 :
    ∃ t : ℕ, step^[t] (2 * (27 * 779 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42092 = 44954) (by decide : step^[15] 44954 = 2002)) (by decide : step^[15] 2002 = 2141)) (by decide : step^[15] 2141 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_780 :
    ∃ t : ℕ, step^[t] (2 * (27 * 780 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 42146 = 1875) (by decide : step^[15] 1875 = 2003)) (by decide : step^[15] 2003 = 12842)) (by decide : step^[12] 12842 = 2))⟩
private theorem exists_781 :
    ∃ t : ℕ, step^[t] (2 * (27 * 781 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42200 = 470) (by decide : step^[15] 470 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_782 :
    ∃ t : ℕ, step^[t] (2 * (27 * 782 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 42254 = 1880) (by decide : step^[15] 1880 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_783 :
    ∃ t : ℕ, step^[t] (2 * (27 * 783 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 42308 = 22590) (by decide : step^[15] 22590 = 24125)) (by decide : step^[15] 24125 = 1073)) (by decide : step^[13] 1073 = 2))⟩
private theorem exists_784 :
    ∃ t : ℕ, step^[t] (2 * (27 * 784 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42362 = 3770) (by decide : step^[15] 3770 = 168)) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_785 :
    ∃ t : ℕ, step^[t] (2 * (27 * 785 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42416 = 543562) (by decide : step^[15] 543562 = 2015)) (by decide : step^[15] 2015 = 4305)) (by decide : step^[15] 4305 = 383)) (by decide : step^[15] 383 = 19682)) (by decide : step^[15] 19682 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_786 :
    ∃ t : ℕ, step^[t] (2 * (27 * 786 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42470 = 90718) (by decide : step^[15] 90718 = 24219)) (by decide : step^[15] 24219 = 51728)) (by decide : step^[15] 51728 = 55241)) (by decide : step^[15] 55241 = 58994)) (by decide : step^[15] 58994 = 7875)) (by decide : step^[15] 7875 = 701)) (by decide : step^[15] 701 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_787 :
    ∃ t : ℕ, step^[t] (2 * (27 * 787 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 42524 = 22706) (by decide : step^[15] 22706 = 12130)) (by decide : step^[12] 12130 = 2))⟩
private theorem exists_788 :
    ∃ t : ℕ, step^[t] (2 * (27 * 788 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 42578 = 1894) (by decide : step^[15] 1894 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_789 :
    ∃ t : ℕ, step^[t] (2 * (27 * 789 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42632 = 948) (by decide : step^[15] 948 = 254)) (by decide : step^[15] 254 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_790 :
    ∃ t : ℕ, step^[t] (2 * (27 * 790 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42686 = 1899) (by decide : step^[15] 1899 = 84)) (by decide : step^[15] 84 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_791 :
    ∃ t : ℕ, step^[t] (2 * (27 * 791 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42740 = 273854) (by decide : step^[15] 273854 = 48740)) (by decide : step^[15] 48740 = 52054)) (by decide : step^[15] 52054 = 13898)) (by decide : step^[15] 13898 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_792 :
    ∃ t : ℕ, step^[t] (2 * (27 * 792 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 42794 = 953) (by decide : step^[15] 953 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_793 :
    ∃ t : ℕ, step^[t] (2 * (27 * 793 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42848 = 22882) (by decide : step^[15] 22882 = 509)) (by decide : step^[15] 509 = 272)) (by decide : step^[15] 272 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_794 :
    ∃ t : ℕ, step^[t] (2 * (27 * 794 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 42902 = 477) (by decide : step^[15] 477 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_795 :
    ∃ t : ℕ, step^[t] (2 * (27 * 795 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 42956 = 79) (by decide : step^[15] 79 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_796 :
    ∃ t : ℕ, step^[t] (2 * (27 * 796 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 43010 = 239) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_797 :
    ∃ t : ℕ, step^[t] (2 * (27 * 797 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43064 = 80) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_798 :
    ∃ t : ℕ, step^[t] (2 * (27 * 798 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43118 = 7674) (by decide : step^[15] 7674 = 16402)) (by decide : step^[15] 16402 = 730)) (by decide : step^[15] 730 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_799 :
    ∃ t : ℕ, step^[t] (2 * (27 * 799 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43172 = 960) (by decide : step^[15] 960 = 128)) (by decide : step^[15] 128 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_800 :
    ∃ t : ℕ, step^[t] (2 * (27 * 800 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 43226 = 92338) (by decide : step^[15] 92338 = 2054)) (by decide : step^[15] 2054 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_801 :
    ∃ t : ℕ, step^[t] (2 * (27 * 801 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 43280 = 46222) (by decide : step^[15] 46222 = 24682)) (by decide : step^[15] 24682 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_802 :
    ∃ t : ℕ, step^[t] (2 * (27 * 802 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 43334 = 3857) (by decide : step^[15] 3857 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_803 :
    ∃ t : ℕ, step^[t] (2 * (27 * 803 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 43388 = 482) (by decide : step^[12] 482 = 2))⟩
private theorem exists_804 :
    ∃ t : ℕ, step^[t] (2 * (27 * 804 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43442 = 1934) (by decide : step^[15] 1934 = 1034)) (by decide : step^[15] 1034 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_805 :
    ∃ t : ℕ, step^[t] (2 * (27 * 805 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43496 = 1935) (by decide : step^[15] 1935 = 2067)) (by decide : step^[15] 2067 = 1104)) (by decide : step^[15] 1104 = 590)) (by decide : step^[15] 590 = 634)) (by decide : step^[15] 634 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_806 :
    ∃ t : ℕ, step^[t] (2 * (27 * 806 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43550 = 161) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_807 :
    ∃ t : ℕ, step^[t] (2 * (27 * 807 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43604 = 93129) (by decide : step^[15] 93129 = 99454)) (by decide : step^[15] 99454 = 8850)) (by decide : step^[15] 8850 = 394)) (by decide : step^[15] 394 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_808 :
    ∃ t : ℕ, step^[t] (2 * (27 * 808 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 43658 = 3887) (by decide : step^[15] 3887 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_809 :
    ∃ t : ℕ, step^[t] (2 * (27 * 809 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43712 = 11670) (by decide : step^[15] 11670 = 519)) (by decide : step^[15] 519 = 1114)) (by decide : step^[15] 1114 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_810 :
    ∃ t : ℕ, step^[t] (2 * (27 * 810 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43766 = 11686) (by decide : step^[15] 11686 = 1040)) (by decide : step^[15] 1040 = 1114)) (by decide : step^[15] 1114 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_811 :
    ∃ t : ℕ, step^[t] (2 * (27 * 811 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43820 = 46798) (by decide : step^[15] 46798 = 99953)) (by decide : step^[15] 99953 = 742)) (by decide : step^[15] 742 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_812 :
    ∃ t : ℕ, step^[t] (2 * (27 * 812 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 43874 = 490) (by decide : step^[13] 490 = 2))⟩
private theorem exists_813 :
    ∃ t : ℕ, step^[t] (2 * (27 * 813 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43928 = 977) (by decide : step^[15] 977 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_814 :
    ∃ t : ℕ, step^[t] (2 * (27 * 814 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43982 = 46970) (by decide : step^[15] 46970 = 100330)) (by decide : step^[15] 100330 = 8930)) (by decide : step^[15] 8930 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_815 :
    ∃ t : ℕ, step^[t] (2 * (27 * 815 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44036 = 23513) (by decide : step^[15] 23513 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_816 :
    ∃ t : ℕ, step^[t] (2 * (27 * 816 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44090 = 82) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_817 :
    ∃ t : ℕ, step^[t] (2 * (27 * 817 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44144 = 1131406) (by decide : step^[15] 1131406 = 302050)) (by decide : step^[15] 302050 = 6720)) (by decide : step^[15] 6720 = 1794)) (by decide : step^[15] 1794 = 240)) (by decide : step^[15] 240 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_818 :
    ∃ t : ℕ, step^[t] (2 * (27 * 818 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 44198 = 3933) (by decide : step^[15] 3933 = 4202)) (by decide : step^[15] 4202 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_819 :
    ∃ t : ℕ, step^[t] (2 * (27 * 819 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 44252 = 984) (by decide : step^[12] 984 = 2))⟩
private theorem exists_820 :
    ∃ t : ℕ, step^[t] (2 * (27 * 820 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 44306 = 23658) (by decide : step^[13] 23658 = 2))⟩
private theorem exists_821 :
    ∃ t : ℕ, step^[t] (2 * (27 * 821 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44360 = 23687) (by decide : step^[15] 23687 = 25298)) (by decide : step^[15] 25298 = 1126)) (by decide : step^[15] 1126 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_822 :
    ∃ t : ℕ, step^[t] (2 * (27 * 822 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44414 = 47430) (by decide : step^[15] 47430 = 4222)) (by decide : step^[15] 4222 = 9022)) (by decide : step^[15] 9022 = 9636)) (by decide : step^[15] 9636 = 10294)) (by decide : step^[15] 10294 = 10995)) (by decide : step^[15] 10995 = 11742)) (by decide : step^[15] 11742 = 25082)) (by decide : step^[15] 25082 = 2232)) (by decide : step^[15] 2232 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_823 :
    ∃ t : ℕ, step^[t] (2 * (27 * 823 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 44468 = 1978) (by decide : step^[15] 1978 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_824 :
    ∃ t : ℕ, step^[t] (2 * (27 * 824 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44522 = 1982) (by decide : step^[15] 1982 = 4238)) (by decide : step^[15] 4238 = 2264)) (by decide : step^[15] 2264 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_825 :
    ∃ t : ℕ, step^[t] (2 * (27 * 825 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 44576 = 11902) (by decide : step^[15] 11902 = 2118)) (by decide : step^[15] 2118 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_826 :
    ∃ t : ℕ, step^[t] (2 * (27 * 826 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 44630 = 994) (by decide : step^[13] 994 = 2))⟩
private theorem exists_827 :
    ∃ t : ℕ, step^[t] (2 * (27 * 827 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44684 = 23859) (by decide : step^[15] 23859 = 25479)) (by decide : step^[15] 25479 = 4535)) (by decide : step^[15] 4535 = 403)) (by decide : step^[15] 403 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_828 :
    ∃ t : ℕ, step^[t] (2 * (27 * 828 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44738 = 23890) (by decide : step^[15] 23890 = 51029)) (by decide : step^[15] 51029 = 13623)) (by decide : step^[15] 13623 = 174586)) (by decide : step^[15] 174586 = 31073)) (by decide : step^[15] 31073 = 16592)) (by decide : step^[15] 16592 = 53162)) (by decide : step^[15] 53162 = 4738)) (by decide : step^[15] 4738 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_829 :
    ∃ t : ℕ, step^[t] (2 * (27 * 829 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 44792 = 47842) (by decide : step^[15] 47842 = 1066)) (by decide : step^[15] 1066 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_830 :
    ∃ t : ℕ, step^[t] (2 * (27 * 830 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 44846 = 3994) (by decide : step^[15] 3994 = 358)) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_831 :
    ∃ t : ℕ, step^[t] (2 * (27 * 831 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44900 = 95902) (by decide : step^[15] 95902 = 8534)) (by decide : step^[15] 8534 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_832 :
    ∃ t : ℕ, step^[t] (2 * (27 * 832 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44954 = 2002) (by decide : step^[15] 2002 = 2141)) (by decide : step^[15] 2141 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_833 :
    ∃ t : ℕ, step^[t] (2 * (27 * 833 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 45008 = 6008) (by decide : step^[15] 6008 = 538)) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_834 :
    ∃ t : ℕ, step^[t] (2 * (27 * 834 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 45062 = 501) (by decide : step^[15] 501 = 536)) (by decide : step^[12] 536 = 2))⟩
private theorem exists_835 :
    ∃ t : ℕ, step^[t] (2 * (27 * 835 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45116 = 578158) (by decide : step^[15] 578158 = 617402)) (by decide : step^[15] 617402 = 4578)) (by decide : step^[15] 4578 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_836 :
    ∃ t : ℕ, step^[t] (2 * (27 * 836 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45170 = 1006) (by decide : step^[15] 1006 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_837 :
    ∃ t : ℕ, step^[t] (2 * (27 * 837 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45224 = 4024) (by decide : step^[15] 4024 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_838 :
    ∃ t : ℕ, step^[t] (2 * (27 * 838 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45278 = 48353) (by decide : step^[15] 48353 = 103274)) (by decide : step^[15] 103274 = 4596)) (by decide : step^[15] 4596 = 117826)) (by decide : step^[15] 117826 = 2621)) (by decide : step^[15] 2621 = 1400)) (by decide : step^[15] 1400 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_839 :
    ∃ t : ℕ, step^[t] (2 * (27 * 839 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45332 = 580922) (by decide : step^[15] 580922 = 155090)) (by decide : step^[15] 155090 = 82810)) (by decide : step^[15] 82810 = 88438)) (by decide : step^[15] 88438 = 188890)) (by decide : step^[15] 188890 = 8405)) (by decide : step^[15] 8405 = 4488)) (by decide : step^[15] 4488 = 16)) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_840 :
    ∃ t : ℕ, step^[t] (2 * (27 * 840 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45386 = 48478) (by decide : step^[15] 48478 = 25886)) (by decide : step^[15] 25886 = 55294)) (by decide : step^[15] 55294 = 236195)) (by decide : step^[15] 236195 = 3026726)) (by decide : step^[15] 3026726 = 134673)) (by decide : step^[15] 134673 = 23974)) (by decide : step^[15] 23974 = 2134)) (by decide : step^[15] 2134 = 574)) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_841 :
    ∃ t : ℕ, step^[t] (2 * (27 * 841 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45440 = 126) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_842 :
    ∃ t : ℕ, step^[t] (2 * (27 * 842 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 45494 = 48586) (by decide : step^[15] 48586 = 270)) (by decide : step^[15] 270 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_843 :
    ∃ t : ℕ, step^[t] (2 * (27 * 843 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 45548 = 254) (by decide : step^[15] 254 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_844 :
    ∃ t : ℕ, step^[t] (2 * (27 * 844 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 45602 = 84) (by decide : step^[15] 84 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_845 :
    ∃ t : ℕ, step^[t] (2 * (27 * 845 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45656 = 24380) (by decide : step^[15] 24380 = 26036)) (by decide : step^[15] 26036 = 13902)) (by decide : step^[15] 13902 = 29698)) (by decide : step^[15] 29698 = 3965)) (by decide : step^[15] 3965 = 4235)) (by decide : step^[15] 4235 = 4526)) (by decide : step^[15] 4526 = 201)) (by decide : step^[10] 201 = 2))⟩
private theorem exists_846 :
    ∃ t : ℕ, step^[t] (2 * (27 * 846 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45710 = 48815) (by decide : step^[15] 48815 = 52130)) (by decide : step^[15] 52130 = 4642)) (by decide : step^[15] 4642 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_847 :
    ∃ t : ℕ, step^[t] (2 * (27 * 847 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45764 = 12218) (by decide : step^[15] 12218 = 1088)) (by decide : step^[15] 1088 = 146)) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_848 :
    ∃ t : ℕ, step^[t] (2 * (27 * 848 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 45818 = 4078) (by decide : step^[15] 4078 = 181)) (by decide : step^[15] 181 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_849 :
    ∃ t : ℕ, step^[t] (2 * (27 * 849 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 45872 = 1020) (by decide : step^[15] 1020 = 545)) (by decide : step^[15] 545 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_850 :
    ∃ t : ℕ, step^[t] (2 * (27 * 850 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45926 = 4090) (by decide : step^[15] 4090 = 17494)) (by decide : step^[15] 17494 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_851 :
    ∃ t : ℕ, step^[t] (2 * (27 * 851 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45980 = 24551) (by decide : step^[15] 24551 = 52438)) (by decide : step^[15] 52438 = 14000)) (by decide : step^[15] 14000 = 311)) (by decide : step^[15] 311 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_852 :
    ∃ t : ℕ, step^[t] (2 * (27 * 852 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 46034 = 49162) (by decide : step^[15] 49162 = 273)) (by decide : step^[15] 273 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_853 :
    ∃ t : ℕ, step^[t] (2 * (27 * 853 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46088 = 2051) (by decide : step^[15] 2051 = 2194)) (by decide : step^[15] 2194 = 195)) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_854 :
    ∃ t : ℕ, step^[t] (2 * (27 * 854 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46142 = 24638) (by decide : step^[15] 24638 = 26312)) (by decide : step^[15] 26312 = 585)) (by decide : step^[15] 585 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_855 :
    ∃ t : ℕ, step^[t] (2 * (27 * 855 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 46196 = 24666) (by decide : step^[15] 24666 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_856 :
    ∃ t : ℕ, step^[t] (2 * (27 * 856 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 46250 = 86) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_857 :
    ∃ t : ℕ, step^[t] (2 * (27 * 857 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 46304 = 49450) (by decide : step^[15] 49450 = 1102)) (by decide : step^[15] 1102 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_858 :
    ∃ t : ℕ, step^[t] (2 * (27 * 858 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 46358 = 4126) (by decide : step^[15] 4126 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_859 :
    ∃ t : ℕ, step^[t] (2 * (27 * 859 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 46412 = 24782) (by decide : step^[15] 24782 = 26466)) (by decide : step^[15] 26466 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_860 :
    ∃ t : ℕ, step^[t] (2 * (27 * 860 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46466 = 1034) (by decide : step^[15] 1034 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_861 :
    ∃ t : ℕ, step^[t] (2 * (27 * 861 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46520 = 517) (by decide : step^[15] 517 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_862 :
    ∃ t : ℕ, step^[t] (2 * (27 * 862 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 46574 = 2072) (by decide : step^[15] 2072 = 554)) (by decide : step^[8] 554 = 2))⟩
private theorem exists_863 :
    ∃ t : ℕ, step^[t] (2 * (27 * 863 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 46628 = 49794) (by decide : step^[15] 49794 = 554)) (by decide : step^[8] 554 = 2))⟩
private theorem exists_864 :
    ∃ t : ℕ, step^[t] (2 * (27 * 864 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46682 = 2078) (by decide : step^[15] 2078 = 185)) (by decide : step^[15] 185 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_865 :
    ∃ t : ℕ, step^[t] (2 * (27 * 865 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 46736 = 21) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_866 :
    ∃ t : ℕ, step^[t] (2 * (27 * 866 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46790 = 2086) (by decide : step^[15] 2086 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_867 :
    ∃ t : ℕ, step^[t] (2 * (27 * 867 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46844 = 12506) (by decide : step^[15] 12506 = 1113)) (by decide : step^[15] 1113 = 598)) (by decide : step^[15] 598 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_868 :
    ∃ t : ℕ, step^[t] (2 * (27 * 868 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46898 = 2087) (by decide : step^[15] 2087 = 4462)) (by decide : step^[15] 4462 = 9538)) (by decide : step^[15] 9538 = 1274)) (by decide : step^[15] 1274 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_869 :
    ∃ t : ℕ, step^[t] (2 * (27 * 869 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 46952 = 1044) (by decide : step^[15] 1044 = 6698)) (by decide : step^[15] 6698 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_870 :
    ∃ t : ℕ, step^[t] (2 * (27 * 870 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 47006 = 8366) (by decide : step^[15] 8366 = 186)) (by decide : step^[10] 186 = 2))⟩
private theorem exists_871 :
    ∃ t : ℕ, step^[t] (2 * (27 * 871 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47060 = 1206130) (by decide : step^[15] 1206130 = 644002)) (by decide : step^[15] 644002 = 28655)) (by decide : step^[15] 28655 = 61202)) (by decide : step^[15] 61202 = 1361)) (by decide : step^[15] 1361 = 5830)) (by decide : step^[15] 5830 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_872 :
    ∃ t : ℕ, step^[t] (2 * (27 * 872 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47114 = 526) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_873 :
    ∃ t : ℕ, step^[t] (2 * (27 * 873 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 47168 = 25186) (by decide : step^[15] 25186 = 6730)) (by decide : step^[15] 6730 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_874 :
    ∃ t : ℕ, step^[t] (2 * (27 * 874 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 47222 = 50434) (by decide : step^[15] 50434 = 13466)) (by decide : step^[15] 13466 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_875 :
    ∃ t : ℕ, step^[t] (2 * (27 * 875 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47276 = 25244) (by decide : step^[15] 25244 = 13479)) (by decide : step^[15] 13479 = 28790)) (by decide : step^[15] 28790 = 640)) (by decide : step^[15] 640 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_876 :
    ∃ t : ℕ, step^[t] (2 * (27 * 876 + 13)) = 2 :=
  ⟨_, (by decide : step^[13] 47330 = 2)⟩
private theorem exists_877 :
    ∃ t : ℕ, step^[t] (2 * (27 * 877 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 47384 = 2108) (by decide : step^[15] 2108 = 27034)) (by decide : step^[15] 27034 = 2410)) (by decide : step^[9] 2410 = 2))⟩
private theorem exists_878 :
    ∃ t : ℕ, step^[t] (2 * (27 * 878 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47438 = 50660) (by decide : step^[15] 50660 = 27050)) (by decide : step^[15] 27050 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_879 :
    ∃ t : ℕ, step^[t] (2 * (27 * 879 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 47492 = 25358) (by decide : step^[15] 25358 = 564)) (by decide : step^[15] 564 = 302)) (by decide : step^[8] 302 = 2))⟩
private theorem exists_880 :
    ∃ t : ℕ, step^[t] (2 * (27 * 880 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 47546 = 352) (by decide : step^[15] 352 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_881 :
    ∃ t : ℕ, step^[t] (2 * (27 * 881 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47600 = 152498) (by decide : step^[15] 152498 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_882 :
    ∃ t : ℕ, step^[t] (2 * (27 * 882 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47654 = 50894) (by decide : step^[15] 50894 = 108701)) (by decide : step^[15] 108701 = 2418)) (by decide : step^[15] 2418 = 2590)) (by decide : step^[15] 2590 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_883 :
    ∃ t : ℕ, step^[t] (2 * (27 * 883 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47708 = 50948) (by decide : step^[15] 50948 = 1133)) (by decide : step^[15] 1133 = 1211)) (by decide : step^[15] 1211 = 5182)) (by decide : step^[15] 5182 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_884 :
    ∃ t : ℕ, step^[t] (2 * (27 * 884 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47762 = 51010) (by decide : step^[15] 51010 = 567)) (by decide : step^[15] 567 = 606)) (by decide : step^[15] 606 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_885 :
    ∃ t : ℕ, step^[t] (2 * (27 * 885 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 47816 = 88) (by decide : step^[15] 88 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_886 :
    ∃ t : ℕ, step^[t] (2 * (27 * 886 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47870 = 102242) (by decide : step^[15] 102242 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_887 :
    ∃ t : ℕ, step^[t] (2 * (27 * 887 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47924 = 102356) (by decide : step^[15] 102356 = 2623306)) (by decide : step^[15] 2623306 = 116723)) (by decide : step^[15] 116723 = 124646)) (by decide : step^[15] 124646 = 2774)) (by decide : step^[15] 2774 = 123)) (by decide : step^[15] 123 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_888 :
    ∃ t : ℕ, step^[t] (2 * (27 * 888 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 47978 = 178) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_889 :
    ∃ t : ℕ, step^[t] (2 * (27 * 889 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 48032 = 267) (by decide : step^[12] 267 = 2))⟩
private theorem exists_890 :
    ∃ t : ℕ, step^[t] (2 * (27 * 890 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48086 = 51353) (by decide : step^[15] 51353 = 27422)) (by decide : step^[15] 27422 = 1220)) (by decide : step^[15] 1220 = 1304)) (by decide : step^[15] 1304 = 698)) (by decide : step^[15] 698 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_891 :
    ∃ t : ℕ, step^[t] (2 * (27 * 891 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48140 = 12852) (by decide : step^[15] 12852 = 13726)) (by decide : step^[15] 13726 = 58642)) (by decide : step^[15] 58642 = 62626)) (by decide : step^[15] 62626 = 66886)) (by decide : step^[15] 66886 = 11906)) (by decide : step^[15] 11906 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_892 :
    ∃ t : ℕ, step^[t] (2 * (27 * 892 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48194 = 25738) (by decide : step^[15] 25738 = 573)) (by decide : step^[15] 573 = 153)) (by decide : step^[15] 153 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_893 :
    ∃ t : ℕ, step^[t] (2 * (27 * 893 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48248 = 12886) (by decide : step^[15] 12886 = 573)) (by decide : step^[15] 573 = 153)) (by decide : step^[15] 153 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_894 :
    ∃ t : ℕ, step^[t] (2 * (27 * 894 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 48302 = 2150) (by decide : step^[14] 2150 = 2))⟩
private theorem exists_895 :
    ∃ t : ℕ, step^[t] (2 * (27 * 895 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48356 = 25820) (by decide : step^[15] 25820 = 1150)) (by decide : step^[15] 1150 = 102)) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_896 :
    ∃ t : ℕ, step^[t] (2 * (27 * 896 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 48410 = 359) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_897 :
    ∃ t : ℕ, step^[t] (2 * (27 * 897 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48464 = 310534) (by decide : step^[15] 310534 = 13822)) (by decide : step^[15] 13822 = 59048)) (by decide : step^[15] 59048 = 126116)) (by decide : step^[15] 126116 = 33669)) (by decide : step^[15] 33669 = 17978)) (by decide : step^[15] 17978 = 800)) (by decide : step^[15] 800 = 215)) (by decide : step^[15] 215 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_898 :
    ∃ t : ℕ, step^[t] (2 * (27 * 898 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48518 = 25910) (by decide : step^[15] 25910 = 27671)) (by decide : step^[15] 27671 = 177302)) (by decide : step^[15] 177302 = 3946)) (by decide : step^[15] 3946 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_899 :
    ∃ t : ℕ, step^[t] (2 * (27 * 899 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48572 = 311222) (by decide : step^[15] 311222 = 332350)) (by decide : step^[15] 332350 = 354910)) (by decide : step^[15] 354910 = 189500)) (by decide : step^[15] 189500 = 101181)) (by decide : step^[15] 101181 = 54026)) (by decide : step^[15] 54026 = 1202)) (by decide : step^[15] 1202 = 1294)) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_900 :
    ∃ t : ℕ, step^[t] (2 * (27 * 900 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 48626 = 1082) (by decide : step^[15] 1082 = 24)) (by decide : step^[14] 24 = 2))⟩

private theorem block_751_775 (i : ℕ) (hlo : 751 ≤ i) (hhi : i ≤ 775) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 750 < i → i ≤ 900 → ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

def H2 : Prop := ∀ i : ℕ, 900 < i → ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 751 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 900
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
