import OMAReductions.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at i = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_751 :
    ∃ t : ℕ, step^[t] (2 * (9 * 751 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13532 = 602) (by decide : step^[8] 602 = 2))⟩
private theorem exists_752 :
    ∃ t : ℕ, step^[t] (2 * (9 * 752 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13550 = 50) (by decide : step^[15] 50 = 2))⟩
private theorem exists_753 :
    ∃ t : ℕ, step^[t] (2 * (9 * 753 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13568 = 1811) (by decide : step^[15] 1811 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_754 :
    ∃ t : ℕ, step^[t] (2 * (9 * 754 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 13586 = 604) (by decide : step^[15] 604 = 647)) (by decide : step^[15] 647 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_755 :
    ∃ t : ℕ, step^[t] (2 * (9 * 755 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13604 = 14530) (by decide : step^[15] 14530 = 7762)) (by decide : step^[15] 7762 = 345)) (by decide : step^[15] 345 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_756 :
    ∃ t : ℕ, step^[t] (2 * (9 * 756 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13622 = 14549) (by decide : step^[15] 14549 = 93230)) (by decide : step^[15] 93230 = 8297)) (by decide : step^[15] 8297 = 738)) (by decide : step^[10] 738 = 2))⟩
private theorem exists_757 :
    ∃ t : ℕ, step^[t] (2 * (9 * 757 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 13640 = 3642) (by decide : step^[15] 3642 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_758 :
    ∃ t : ℕ, step^[t] (2 * (9 * 758 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13658 = 1826) (by decide : step^[15] 1826 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_759 :
    ∃ t : ℕ, step^[t] (2 * (9 * 759 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 13676 = 610) (by decide : step^[15] 610 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_760 :
    ∃ t : ℕ, step^[t] (2 * (9 * 760 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 13694 = 14625) (by decide : step^[15] 14625 = 326)) (by decide : step^[15] 326 = 2))⟩
private theorem exists_761 :
    ∃ t : ℕ, step^[t] (2 * (9 * 761 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13712 = 3662) (by decide : step^[15] 3662 = 3914)) (by decide : step^[15] 3914 = 174)) (by decide : step^[15] 174 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_762 :
    ∃ t : ℕ, step^[t] (2 * (9 * 762 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13730 = 611) (by decide : step^[15] 611 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_763 :
    ∃ t : ℕ, step^[t] (2 * (9 * 763 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13748 = 7341) (by decide : step^[15] 7341 = 3920)) (by decide : step^[15] 3920 = 43)) (by decide : step^[15] 43 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_764 :
    ∃ t : ℕ, step^[t] (2 * (9 * 764 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13766 = 310) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_765 :
    ∃ t : ℕ, step^[t] (2 * (9 * 765 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 13784 = 153) (by decide : step^[15] 153 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_766 :
    ∃ t : ℕ, step^[t] (2 * (9 * 766 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13802 = 25) (by decide : step^[15] 25 = 2))⟩
private theorem exists_767 :
    ∃ t : ℕ, step^[t] (2 * (9 * 767 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13820 = 177118) (by decide : step^[15] 177118 = 189141)) (by decide : step^[15] 189141 = 100990)) (by decide : step^[15] 100990 = 431386)) (by decide : step^[15] 431386 = 76786)) (by decide : step^[15] 76786 = 41002)) (by decide : step^[15] 41002 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_768 :
    ∃ t : ℕ, step^[t] (2 * (9 * 768 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13838 = 14782) (by decide : step^[15] 14782 = 1315)) (by decide : step^[15] 1315 = 351)) (by decide : step^[15] 351 = 9022)) (by decide : step^[15] 9022 = 9636)) (by decide : step^[15] 9636 = 10294)) (by decide : step^[15] 10294 = 10995)) (by decide : step^[15] 10995 = 11742)) (by decide : step^[15] 11742 = 25082)) (by decide : step^[15] 25082 = 2232)) (by decide : step^[15] 2232 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_769 :
    ∃ t : ℕ, step^[t] (2 * (9 * 769 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13856 = 1850) (by decide : step^[15] 1850 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_770 :
    ∃ t : ℕ, step^[t] (2 * (9 * 770 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13874 = 14822) (by decide : step^[15] 14822 = 1319)) (by decide : step^[15] 1319 = 117)) (by decide : step^[15] 117 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_771 :
    ∃ t : ℕ, step^[t] (2 * (9 * 771 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13892 = 356074) (by decide : step^[15] 356074 = 1320)) (by decide : step^[15] 1320 = 1412)) (by decide : step^[15] 1412 = 9058)) (by decide : step^[15] 9058 = 404)) (by decide : step^[15] 404 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_772 :
    ∃ t : ℕ, step^[t] (2 * (9 * 772 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13910 = 309) (by decide : step^[15] 309 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_773 :
    ∃ t : ℕ, step^[t] (2 * (9 * 773 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 13928 = 14876) (by decide : step^[15] 14876 = 165)) (by decide : step^[14] 165 = 2))⟩
private theorem exists_774 :
    ∃ t : ℕ, step^[t] (2 * (9 * 774 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13946 = 2483) (by decide : step^[15] 2483 = 127330)) (by decide : step^[15] 127330 = 1416)) (by decide : step^[15] 1416 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_775 :
    ∃ t : ℕ, step^[t] (2 * (9 * 775 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13964 = 14914) (by decide : step^[15] 14914 = 332)) (by decide : step^[15] 332 = 358)) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_776 :
    ∃ t : ℕ, step^[t] (2 * (9 * 776 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 13982 = 1244) (by decide : step^[15] 1244 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_777 :
    ∃ t : ℕ, step^[t] (2 * (9 * 777 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14000 = 311) (by decide : step^[15] 311 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_778 :
    ∃ t : ℕ, step^[t] (2 * (9 * 778 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14018 = 7487) (by decide : step^[15] 7487 = 383818)) (by decide : step^[15] 383818 = 17078)) (by decide : step^[15] 17078 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_779 :
    ∃ t : ℕ, step^[t] (2 * (9 * 779 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14036 = 14990) (by decide : step^[15] 14990 = 16010)) (by decide : step^[15] 16010 = 59)) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_780 :
    ∃ t : ℕ, step^[t] (2 * (9 * 780 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 14054 = 314) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_781 :
    ∃ t : ℕ, step^[t] (2 * (9 * 781 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14072 = 626) (by decide : step^[15] 626 = 168)) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_782 :
    ∃ t : ℕ, step^[t] (2 * (9 * 782 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14090 = 627) (by decide : step^[15] 627 = 8050)) (by decide : step^[15] 8050 = 179)) (by decide : step^[15] 179 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_783 :
    ∃ t : ℕ, step^[t] (2 * (9 * 783 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14108 = 1883) (by decide : step^[15] 1883 = 2012)) (by decide : step^[15] 2012 = 1078)) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_784 :
    ∃ t : ℕ, step^[t] (2 * (9 * 784 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14126 = 629) (by decide : step^[15] 629 = 336)) (by decide : step^[15] 336 = 542)) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_785 :
    ∃ t : ℕ, step^[t] (2 * (9 * 785 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14144 = 90638) (by decide : step^[15] 90638 = 96794)) (by decide : step^[15] 96794 = 179)) (by decide : step^[15] 179 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_786 :
    ∃ t : ℕ, step^[t] (2 * (9 * 786 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14162 = 15126) (by decide : step^[15] 15126 = 1346)) (by decide : step^[15] 1346 = 180)) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_787 :
    ∃ t : ℕ, step^[t] (2 * (9 * 787 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 14180 = 15146) (by decide : step^[15] 15146 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_788 :
    ∃ t : ℕ, step^[t] (2 * (9 * 788 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 14198 = 52) (by decide : step^[15] 52 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_789 :
    ∃ t : ℕ, step^[t] (2 * (9 * 789 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 14216 = 1265) (by decide : step^[15] 1265 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_790 :
    ∃ t : ℕ, step^[t] (2 * (9 * 790 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14234 = 1268) (by decide : step^[15] 1268 = 1355)) (by decide : step^[15] 1355 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_791 :
    ∃ t : ℕ, step^[t] (2 * (9 * 791 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14252 = 15226) (by decide : step^[15] 15226 = 1355)) (by decide : step^[15] 1355 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_792 :
    ∃ t : ℕ, step^[t] (2 * (9 * 792 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14270 = 30482) (by decide : step^[15] 30482 = 16277)) (by decide : step^[15] 16277 = 17386)) (by decide : step^[15] 17386 = 774)) (by decide : step^[15] 774 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_793 :
    ∃ t : ℕ, step^[t] (2 * (9 * 793 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14288 = 3815) (by decide : step^[15] 3815 = 8150)) (by decide : step^[15] 8150 = 4353)) (by decide : step^[15] 4353 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_794 :
    ∃ t : ℕ, step^[t] (2 * (9 * 794 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14306 = 638) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_795 :
    ∃ t : ℕ, step^[t] (2 * (9 * 795 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14324 = 15297) (by decide : step^[15] 15297 = 16342)) (by decide : step^[15] 16342 = 8727)) (by decide : step^[15] 8727 = 9320)) (by decide : step^[15] 9320 = 4978)) (by decide : step^[15] 4978 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_796 :
    ∃ t : ℕ, step^[t] (2 * (9 * 796 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14342 = 7666) (by decide : step^[15] 7666 = 341)) (by decide : step^[15] 341 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_797 :
    ∃ t : ℕ, step^[t] (2 * (9 * 797 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14360 = 1917) (by decide : step^[15] 1917 = 2048)) (by decide : step^[15] 2048 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_798 :
    ∃ t : ℕ, step^[t] (2 * (9 * 798 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14378 = 646) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_799 :
    ∃ t : ℕ, step^[t] (2 * (9 * 799 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14396 = 184498) (by decide : step^[15] 184498 = 2052)) (by decide : step^[15] 2052 = 2194)) (by decide : step^[15] 2194 = 195)) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_800 :
    ∃ t : ℕ, step^[t] (2 * (9 * 800 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14414 = 641) (by decide : step^[15] 641 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_801 :
    ∃ t : ℕ, step^[t] (2 * (9 * 801 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14432 = 3854) (by decide : step^[15] 3854 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_802 :
    ∃ t : ℕ, step^[t] (2 * (9 * 802 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 14450 = 321) (by decide : step^[14] 321 = 2))⟩
private theorem exists_803 :
    ∃ t : ℕ, step^[t] (2 * (9 * 803 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14468 = 7726) (by decide : step^[15] 7726 = 1376)) (by decide : step^[15] 1376 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_804 :
    ∃ t : ℕ, step^[t] (2 * (9 * 804 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 14486 = 1294) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_805 :
    ∃ t : ℕ, step^[t] (2 * (9 * 805 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14504 = 30982) (by decide : step^[15] 30982 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_806 :
    ∃ t : ℕ, step^[t] (2 * (9 * 806 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 14522 = 2590) (by decide : step^[15] 2590 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_807 :
    ∃ t : ℕ, step^[t] (2 * (9 * 807 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14540 = 7766) (by decide : step^[15] 7766 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_808 :
    ∃ t : ℕ, step^[t] (2 * (9 * 808 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14558 = 15548) (by decide : step^[15] 15548 = 398518)) (by decide : step^[15] 398518 = 212784)) (by decide : step^[15] 212784 = 227230)) (by decide : step^[15] 227230 = 40442)) (by decide : step^[15] 40442 = 86386)) (by decide : step^[15] 86386 = 1922)) (by decide : step^[15] 1922 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_809 :
    ∃ t : ℕ, step^[t] (2 * (9 * 809 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14576 = 648) (by decide : step^[15] 648 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_810 :
    ∃ t : ℕ, step^[t] (2 * (9 * 810 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14594 = 3898) (by decide : step^[15] 3898 = 347)) (by decide : step^[15] 347 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_811 :
    ∃ t : ℕ, step^[t] (2 * (9 * 811 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14612 = 187262) (by decide : step^[15] 187262 = 399947)) (by decide : step^[15] 399947 = 741)) (by decide : step^[15] 741 = 99)) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_812 :
    ∃ t : ℕ, step^[t] (2 * (9 * 812 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14630 = 1302) (by decide : step^[15] 1302 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_813 :
    ∃ t : ℕ, step^[t] (2 * (9 * 813 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14648 = 13) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_814 :
    ∃ t : ℕ, step^[t] (2 * (9 * 814 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 14666 = 1306) (by decide : step^[15] 1306 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_815 :
    ∃ t : ℕ, step^[t] (2 * (9 * 815 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14684 = 653) (by decide : step^[15] 653 = 16766)) (by decide : step^[15] 16766 = 17906)) (by decide : step^[15] 17906 = 398)) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_816 :
    ∃ t : ℕ, step^[t] (2 * (9 * 816 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14702 = 1308) (by decide : step^[15] 1308 = 4198)) (by decide : step^[15] 4198 = 374)) (by decide : step^[15] 374 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_817 :
    ∃ t : ℕ, step^[t] (2 * (9 * 817 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14720 = 1966) (by decide : step^[15] 1966 = 4210)) (by decide : step^[15] 4210 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_818 :
    ∃ t : ℕ, step^[t] (2 * (9 * 818 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 14738 = 656) (by decide : step^[14] 656 = 2))⟩
private theorem exists_819 :
    ∃ t : ℕ, step^[t] (2 * (9 * 819 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 14756 = 1313) (by decide : step^[15] 1313 = 2))⟩
private theorem exists_820 :
    ∃ t : ℕ, step^[t] (2 * (9 * 820 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14774 = 657) (by decide : step^[15] 657 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_821 :
    ∃ t : ℕ, step^[t] (2 * (9 * 821 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 14792 = 3950) (by decide : step^[15] 3950 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_822 :
    ∃ t : ℕ, step^[t] (2 * (9 * 822 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14810 = 27) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_823 :
    ∃ t : ℕ, step^[t] (2 * (9 * 823 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14828 = 330) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_824 :
    ∃ t : ℕ, step^[t] (2 * (9 * 824 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14846 = 63422) (by decide : step^[15] 63422 = 135458)) (by decide : step^[15] 135458 = 6027)) (by decide : step^[15] 6027 = 12878)) (by decide : step^[15] 12878 = 6878)) (by decide : step^[15] 6878 = 3674)) (by decide : step^[15] 3674 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_825 :
    ∃ t : ℕ, step^[t] (2 * (9 * 825 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14864 = 15875) (by decide : step^[15] 15875 = 33910)) (by decide : step^[15] 33910 = 1510)) (by decide : step^[15] 1510 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_826 :
    ∃ t : ℕ, step^[t] (2 * (9 * 826 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14882 = 27) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_827 :
    ∃ t : ℕ, step^[t] (2 * (9 * 827 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14900 = 7956) (by decide : step^[15] 7956 = 203938)) (by decide : step^[15] 203938 = 9074)) (by decide : step^[15] 9074 = 404)) (by decide : step^[15] 404 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_828 :
    ∃ t : ℕ, step^[t] (2 * (9 * 828 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14918 = 1330) (by decide : step^[15] 1330 = 59)) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_829 :
    ∃ t : ℕ, step^[t] (2 * (9 * 829 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14936 = 7978) (by decide : step^[15] 7978 = 358)) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_830 :
    ∃ t : ℕ, step^[t] (2 * (9 * 830 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14954 = 55) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_831 :
    ∃ t : ℕ, step^[t] (2 * (9 * 831 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14972 = 3998) (by decide : step^[15] 3998 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_832 :
    ∃ t : ℕ, step^[t] (2 * (9 * 832 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14990 = 16010) (by decide : step^[15] 16010 = 59)) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_833 :
    ∃ t : ℕ, step^[t] (2 * (9 * 833 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15008 = 8018) (by decide : step^[15] 8018 = 8565)) (by decide : step^[15] 8565 = 4574)) (by decide : step^[15] 4574 = 9773)) (by decide : step^[15] 9773 = 10437)) (by decide : step^[15] 10437 = 11147)) (by decide : step^[15] 11147 = 47626)) (by decide : step^[15] 47626 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_834 :
    ∃ t : ℕ, step^[t] (2 * (9 * 834 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15026 = 167) (by decide : step^[15] 167 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_835 :
    ∃ t : ℕ, step^[t] (2 * (9 * 835 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15044 = 8033) (by decide : step^[15] 8033 = 4290)) (by decide : step^[15] 4290 = 2294)) (by decide : step^[15] 2294 = 614)) (by decide : step^[15] 614 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_836 :
    ∃ t : ℕ, step^[t] (2 * (9 * 836 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15062 = 16090) (by decide : step^[15] 16090 = 716)) (by decide : step^[15] 716 = 2))⟩
private theorem exists_837 :
    ∃ t : ℕ, step^[t] (2 * (9 * 837 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15080 = 671) (by decide : step^[15] 671 = 2870)) (by decide : step^[15] 2870 = 255)) (by decide : step^[15] 255 = 26242)) (by decide : step^[15] 26242 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_838 :
    ∃ t : ℕ, step^[t] (2 * (9 * 838 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 15098 = 4) (by decide : step^[11] 4 = 2))⟩
private theorem exists_839 :
    ∃ t : ℕ, step^[t] (2 * (9 * 839 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15116 = 32290) (by decide : step^[15] 32290 = 1437)) (by decide : step^[15] 1437 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_840 :
    ∃ t : ℕ, step^[t] (2 * (9 * 840 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15134 = 674) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_841 :
    ∃ t : ℕ, step^[t] (2 * (9 * 841 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15152 = 674) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_842 :
    ∃ t : ℕ, step^[t] (2 * (9 * 842 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15170 = 2026) (by decide : step^[15] 2026 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_843 :
    ∃ t : ℕ, step^[t] (2 * (9 * 843 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15188 = 778570) (by decide : step^[15] 778570 = 34642)) (by decide : step^[15] 34642 = 36996)) (by decide : step^[15] 36996 = 19754)) (by decide : step^[15] 19754 = 1762)) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_844 :
    ∃ t : ℕ, step^[t] (2 * (9 * 844 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 15206 = 56) (by decide : step^[4] 56 = 2))⟩
private theorem exists_845 :
    ∃ t : ℕ, step^[t] (2 * (9 * 845 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 15224 = 56) (by decide : step^[4] 56 = 2))⟩
private theorem exists_846 :
    ∃ t : ℕ, step^[t] (2 * (9 * 846 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 15242 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_847 :
    ∃ t : ℕ, step^[t] (2 * (9 * 847 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 15260 = 4074) (by decide : step^[15] 4074 = 728)) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_848 :
    ∃ t : ℕ, step^[t] (2 * (9 * 848 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 15278 = 56) (by decide : step^[4] 56 = 2))⟩
private theorem exists_849 :
    ∃ t : ℕ, step^[t] (2 * (9 * 849 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 15296 = 24506) (by decide : step^[15] 24506 = 2182)) (by decide : step^[15] 2182 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_850 :
    ∃ t : ℕ, step^[t] (2 * (9 * 850 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 15314 = 8178) (by decide : step^[15] 8178 = 2184)) (by decide : step^[15] 2184 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_851 :
    ∃ t : ℕ, step^[t] (2 * (9 * 851 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15332 = 8187) (by decide : step^[15] 8187 = 8744)) (by decide : step^[15] 8744 = 18682)) (by decide : step^[15] 18682 = 831)) (by decide : step^[15] 831 = 42646)) (by decide : step^[15] 42646 = 1898)) (by decide : step^[15] 1898 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_852 :
    ∃ t : ℕ, step^[t] (2 * (9 * 852 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15350 = 8198) (by decide : step^[15] 8198 = 2194)) (by decide : step^[15] 2194 = 195)) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_853 :
    ∃ t : ℕ, step^[t] (2 * (9 * 853 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 15368 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_854 :
    ∃ t : ℕ, step^[t] (2 * (9 * 854 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15386 = 28) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_855 :
    ∃ t : ℕ, step^[t] (2 * (9 * 855 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15404 = 171) (by decide : step^[15] 171 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_856 :
    ∃ t : ℕ, step^[t] (2 * (9 * 856 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15422 = 8235) (by decide : step^[15] 8235 = 366)) (by decide : step^[15] 366 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_857 :
    ∃ t : ℕ, step^[t] (2 * (9 * 857 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15440 = 4122) (by decide : step^[15] 4122 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_858 :
    ∃ t : ℕ, step^[t] (2 * (9 * 858 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15458 = 16522) (by decide : step^[15] 16522 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_859 :
    ∃ t : ℕ, step^[t] (2 * (9 * 859 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15476 = 688) (by decide : step^[15] 688 = 368)) (by decide : step^[15] 368 = 4738)) (by decide : step^[15] 4738 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_860 :
    ∃ t : ℕ, step^[t] (2 * (9 * 860 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15494 = 346) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_861 :
    ∃ t : ℕ, step^[t] (2 * (9 * 861 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15512 = 172) (by decide : step^[15] 172 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_862 :
    ∃ t : ℕ, step^[t] (2 * (9 * 862 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15530 = 350) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_863 :
    ∃ t : ℕ, step^[t] (2 * (9 * 863 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15548 = 398518) (by decide : step^[15] 398518 = 212784)) (by decide : step^[15] 212784 = 227230)) (by decide : step^[15] 227230 = 40442)) (by decide : step^[15] 40442 = 86386)) (by decide : step^[15] 86386 = 1922)) (by decide : step^[15] 1922 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_864 :
    ∃ t : ℕ, step^[t] (2 * (9 * 864 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15566 = 33250) (by decide : step^[15] 33250 = 742)) (by decide : step^[15] 742 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_865 :
    ∃ t : ℕ, step^[t] (2 * (9 * 865 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15584 = 8322) (by decide : step^[15] 8322 = 185)) (by decide : step^[15] 185 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_866 :
    ∃ t : ℕ, step^[t] (2 * (9 * 866 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15602 = 16666) (by decide : step^[15] 16666 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_867 :
    ∃ t : ℕ, step^[t] (2 * (9 * 867 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15620 = 8342) (by decide : step^[15] 8342 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_868 :
    ∃ t : ℕ, step^[t] (2 * (9 * 868 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 15638 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_869 :
    ∃ t : ℕ, step^[t] (2 * (9 * 869 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15656 = 16721) (by decide : step^[15] 16721 = 2976)) (by decide : step^[15] 2976 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_870 :
    ∃ t : ℕ, step^[t] (2 * (9 * 870 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15674 = 8374) (by decide : step^[15] 8374 = 8945)) (by decide : step^[15] 8945 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_871 :
    ∃ t : ℕ, step^[t] (2 * (9 * 871 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15692 = 4190) (by decide : step^[15] 4190 = 2238)) (by decide : step^[15] 2238 = 4786)) (by decide : step^[15] 4786 = 1282)) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_872 :
    ∃ t : ℕ, step^[t] (2 * (9 * 872 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15710 = 8390) (by decide : step^[15] 8390 = 374)) (by decide : step^[15] 374 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_873 :
    ∃ t : ℕ, step^[t] (2 * (9 * 873 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15728 = 8398) (by decide : step^[15] 8398 = 8970)) (by decide : step^[15] 8970 = 16)) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_874 :
    ∃ t : ℕ, step^[t] (2 * (9 * 874 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15746 = 701) (by decide : step^[15] 701 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_875 :
    ∃ t : ℕ, step^[t] (2 * (9 * 875 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15764 = 16835) (by decide : step^[15] 16835 = 35962)) (by decide : step^[15] 35962 = 3202)) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_876 :
    ∃ t : ℕ, step^[t] (2 * (9 * 876 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15782 = 702) (by decide : step^[15] 702 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_877 :
    ∃ t : ℕ, step^[t] (2 * (9 * 877 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 15800 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_878 :
    ∃ t : ℕ, step^[t] (2 * (9 * 878 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15818 = 176) (by decide : step^[15] 176 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_879 :
    ∃ t : ℕ, step^[t] (2 * (9 * 879 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15836 = 8458) (by decide : step^[15] 8458 = 377)) (by decide : step^[15] 377 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_880 :
    ∃ t : ℕ, step^[t] (2 * (9 * 880 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15854 = 705) (by decide : step^[15] 705 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_881 :
    ∃ t : ℕ, step^[t] (2 * (9 * 881 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15872 = 4238) (by decide : step^[15] 4238 = 2264)) (by decide : step^[15] 2264 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_882 :
    ∃ t : ℕ, step^[t] (2 * (9 * 882 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15890 = 8486) (by decide : step^[15] 8486 = 1511)) (by decide : step^[15] 1511 = 3230)) (by decide : step^[15] 3230 = 575)) (by decide : step^[15] 575 = 14762)) (by decide : step^[15] 14762 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_883 :
    ∃ t : ℕ, step^[t] (2 * (9 * 883 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15908 = 16989) (by decide : step^[15] 16989 = 36287)) (by decide : step^[15] 36287 = 155003)) (by decide : step^[15] 155003 = 165526)) (by decide : step^[15] 165526 = 7366)) (by decide : step^[15] 7366 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_884 :
    ∃ t : ℕ, step^[t] (2 * (9 * 884 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15926 = 34019) (by decide : step^[15] 34019 = 217978)) (by decide : step^[15] 217978 = 116390)) (by decide : step^[15] 116390 = 20715)) (by decide : step^[15] 20715 = 11061)) (by decide : step^[15] 11061 = 70882)) (by decide : step^[15] 70882 = 3158)) (by decide : step^[15] 3158 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_885 :
    ∃ t : ℕ, step^[t] (2 * (9 * 885 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15944 = 4257) (by decide : step^[15] 4257 = 2274)) (by decide : step^[9] 2274 = 2))⟩
private theorem exists_886 :
    ∃ t : ℕ, step^[t] (2 * (9 * 886 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15962 = 358) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_887 :
    ∃ t : ℕ, step^[t] (2 * (9 * 887 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15980 = 355) (by decide : step^[15] 355 = 95)) (by decide : step^[15] 95 = 102)) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_888 :
    ∃ t : ℕ, step^[t] (2 * (9 * 888 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15998 = 2847) (by decide : step^[15] 2847 = 12166)) (by decide : step^[15] 12166 = 541)) (by decide : step^[15] 541 = 290)) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_889 :
    ∃ t : ℕ, step^[t] (2 * (9 * 889 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 16016 = 356) (by decide : step^[14] 356 = 2))⟩
private theorem exists_890 :
    ∃ t : ℕ, step^[t] (2 * (9 * 890 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16034 = 1427) (by decide : step^[15] 1427 = 3050)) (by decide : step^[15] 3050 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_891 :
    ∃ t : ℕ, step^[t] (2 * (9 * 891 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16052 = 1428) (by decide : step^[15] 1428 = 1526)) (by decide : step^[15] 1526 = 816)) (by decide : step^[15] 816 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_892 :
    ∃ t : ℕ, step^[t] (2 * (9 * 892 + 7)) = 2 :=
  ⟨_, (by decide : step^[15] 16070 = 2)⟩
private theorem exists_893 :
    ∃ t : ℕ, step^[t] (2 * (9 * 893 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 16088 = 2150) (by decide : step^[14] 2150 = 2))⟩
private theorem exists_894 :
    ∃ t : ℕ, step^[t] (2 * (9 * 894 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 16106 = 1438) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_895 :
    ∃ t : ℕ, step^[t] (2 * (9 * 895 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16124 = 4306) (by decide : step^[15] 4306 = 383)) (by decide : step^[15] 383 = 19682)) (by decide : step^[15] 19682 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_896 :
    ∃ t : ℕ, step^[t] (2 * (9 * 896 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 16142 = 1438) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_897 :
    ∃ t : ℕ, step^[t] (2 * (9 * 897 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16160 = 4318) (by decide : step^[15] 4318 = 4613)) (by decide : step^[15] 4613 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_898 :
    ∃ t : ℕ, step^[t] (2 * (9 * 898 + 7)) = 2 :=
  ⟨_, (by decide : step^[15] 16178 = 2)⟩
private theorem exists_899 :
    ∃ t : ℕ, step^[t] (2 * (9 * 899 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16196 = 207562) (by decide : step^[15] 207562 = 2309)) (by decide : step^[15] 2309 = 2470)) (by decide : step^[15] 2470 = 440)) (by decide : step^[15] 440 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_900 :
    ∃ t : ℕ, step^[t] (2 * (9 * 900 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 16214 = 4330) (by decide : step^[15] 4330 = 98)) (by decide : step^[15] 98 = 2))⟩

private theorem block_751_775 (i : ℕ) (hlo : 751 ≤ i) (hhi : i ≤ 775) :
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 750 < i → i ≤ 900 → ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

def H2 : Prop := ∀ i : ℕ, 900 < i → ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 751 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 900
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
