import OMAReductions.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at i = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_751 :
    ∃ t : ℕ, step^[t] (2 * (162 * 751 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 243646 = 520370) (by decide : step^[15] 520370 = 11578)) (by decide : step^[15] 11578 = 515)) (by decide : step^[15] 515 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_752 :
    ∃ t : ℕ, step^[t] (2 * (162 * 752 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 243970 = 65134) (by decide : step^[15] 65134 = 5796)) (by decide : step^[15] 5796 = 6191)) (by decide : step^[15] 6191 = 6612)) (by decide : step^[15] 6612 = 84746)) (by decide : step^[15] 84746 = 22630)) (by decide : step^[15] 22630 = 4030)) (by decide : step^[15] 4030 = 717)) (by decide : step^[15] 717 = 1534)) (by decide : step^[15] 1534 = 6560)) (by decide : step^[15] 6560 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_753 :
    ∃ t : ℕ, step^[t] (2 * (162 * 753 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 244294 = 21742) (by decide : step^[15] 21742 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_754 :
    ∃ t : ℕ, step^[t] (2 * (162 * 754 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 244618 = 454) (by decide : step^[6] 454 = 2))⟩
private theorem exists_755 :
    ∃ t : ℕ, step^[t] (2 * (162 * 755 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 244942 = 523138) (by decide : step^[15] 523138 = 11638)) (by decide : step^[15] 11638 = 518)) (by decide : step^[15] 518 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_756 :
    ∃ t : ℕ, step^[t] (2 * (162 * 756 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 245266 = 130958) (by decide : step^[15] 130958 = 34962)) (by decide : step^[15] 34962 = 3111)) (by decide : step^[15] 3111 = 138)) (by decide : step^[7] 138 = 2))⟩
private theorem exists_757 :
    ∃ t : ℕ, step^[t] (2 * (162 * 757 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 245590 = 65566) (by decide : step^[15] 65566 = 2918)) (by decide : step^[15] 2918 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_758 :
    ∃ t : ℕ, step^[t] (2 * (162 * 758 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 245914 = 21886) (by decide : step^[15] 21886 = 23373)) (by decide : step^[15] 23373 = 24960)) (by decide : step^[15] 24960 = 3334)) (by decide : step^[15] 3334 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_759 :
    ∃ t : ℕ, step^[t] (2 * (162 * 759 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 246238 = 525905) (by decide : step^[15] 525905 = 280802)) (by decide : step^[15] 280802 = 521)) (by decide : step^[15] 521 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_760 :
    ∃ t : ℕ, step^[t] (2 * (162 * 760 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 246562 = 228) (by decide : step^[15] 228 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_761 :
    ∃ t : ℕ, step^[t] (2 * (162 * 761 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 246886 = 43942) (by decide : step^[15] 43942 = 46930)) (by decide : step^[15] 46930 = 50118)) (by decide : step^[15] 50118 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_762 :
    ∃ t : ℕ, step^[t] (2 * (162 * 762 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 247210 = 917) (by decide : step^[15] 917 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_763 :
    ∃ t : ℕ, step^[t] (2 * (162 * 763 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 247534 = 22028) (by decide : step^[15] 22028 = 23525)) (by decide : step^[15] 23525 = 262)) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_764 :
    ∃ t : ℕ, step^[t] (2 * (162 * 764 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 247858 = 11028) (by decide : step^[15] 11028 = 282670)) (by decide : step^[15] 282670 = 2096)) (by decide : step^[15] 2096 = 2240)) (by decide : step^[15] 2240 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_765 :
    ∃ t : ℕ, step^[t] (2 * (162 * 765 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 248182 = 530062) (by decide : step^[15] 530062 = 283020)) (by decide : step^[15] 283020 = 604462)) (by decide : step^[15] 604462 = 13450)) (by decide : step^[15] 13450 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_766 :
    ∃ t : ℕ, step^[t] (2 * (162 * 766 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 248506 = 5530) (by decide : step^[15] 5530 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_767 :
    ∃ t : ℕ, step^[t] (2 * (162 * 767 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 248830 = 1062881) (by decide : step^[15] 1062881 = 1135022)) (by decide : step^[15] 1135022 = 50502)) (by decide : step^[15] 50502 = 8990)) (by decide : step^[15] 8990 = 800)) (by decide : step^[15] 800 = 215)) (by decide : step^[15] 215 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_768 :
    ∃ t : ℕ, step^[t] (2 * (162 * 768 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 249154 = 66518) (by decide : step^[15] 66518 = 71036)) (by decide : step^[15] 71036 = 37930)) (by decide : step^[15] 37930 = 845)) (by decide : step^[15] 845 = 903)) (by decide : step^[15] 903 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_769 :
    ∃ t : ℕ, step^[t] (2 * (162 * 769 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 249478 = 5550) (by decide : step^[15] 5550 = 494)) (by decide : step^[15] 494 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_770 :
    ∃ t : ℕ, step^[t] (2 * (162 * 770 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 249802 = 66694) (by decide : step^[15] 66694 = 5938)) (by decide : step^[15] 5938 = 132)) (by decide : step^[15] 132 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_771 :
    ∃ t : ℕ, step^[t] (2 * (162 * 771 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 250126 = 11129) (by decide : step^[15] 11129 = 11886)) (by decide : step^[15] 11886 = 1058)) (by decide : step^[15] 1058 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_772 :
    ∃ t : ℕ, step^[t] (2 * (162 * 772 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 250450 = 22287) (by decide : step^[15] 22287 = 285610)) (by decide : step^[15] 285610 = 1059)) (by decide : step^[15] 1059 = 6794)) (by decide : step^[15] 6794 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_773 :
    ∃ t : ℕ, step^[t] (2 * (162 * 773 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 250774 = 5579) (by decide : step^[15] 5579 = 248)) (by decide : step^[12] 248 = 2))⟩
private theorem exists_774 :
    ∃ t : ℕ, step^[t] (2 * (162 * 774 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 251098 = 268150) (by decide : step^[15] 268150 = 11931)) (by decide : step^[15] 11931 = 25484)) (by decide : step^[15] 25484 = 54431)) (by decide : step^[15] 54431 = 232505)) (by decide : step^[15] 232505 = 248290)) (by decide : step^[15] 248290 = 11050)) (by decide : step^[15] 11050 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_775 :
    ∃ t : ℕ, step^[t] (2 * (162 * 775 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 251422 = 932) (by decide : step^[15] 932 = 998)) (by decide : step^[15] 998 = 89)) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_776 :
    ∃ t : ℕ, step^[t] (2 * (162 * 776 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 251746 = 5602) (by decide : step^[15] 5602 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_777 :
    ∃ t : ℕ, step^[t] (2 * (162 * 777 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 252070 = 538366) (by decide : step^[15] 538366 = 2299630)) (by decide : step^[15] 2299630 = 102321)) (by decide : step^[15] 102321 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_778 :
    ∃ t : ℕ, step^[t] (2 * (162 * 778 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 252394 = 44926) (by decide : step^[15] 44926 = 95954)) (by decide : step^[15] 95954 = 4269)) (by decide : step^[15] 4269 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_779 :
    ∃ t : ℕ, step^[t] (2 * (162 * 779 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 252718 = 22490) (by decide : step^[15] 22490 = 12014)) (by decide : step^[15] 12014 = 1070)) (by decide : step^[13] 1070 = 2))⟩
private theorem exists_780 :
    ∃ t : ℕ, step^[t] (2 * (162 * 780 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 253042 = 33778) (by decide : step^[15] 33778 = 4509)) (by decide : step^[15] 4509 = 401)) (by decide : step^[10] 401 = 2))⟩
private theorem exists_781 :
    ∃ t : ℕ, step^[t] (2 * (162 * 781 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 253366 = 270566) (by decide : step^[15] 270566 = 501)) (by decide : step^[15] 501 = 536)) (by decide : step^[12] 536 = 2))⟩
private theorem exists_782 :
    ∃ t : ℕ, step^[t] (2 * (162 * 782 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 253690 = 45152) (by decide : step^[15] 45152 = 24110)) (by decide : step^[15] 24110 = 4292)) (by decide : step^[15] 4292 = 2292)) (by decide : step^[15] 2292 = 1224)) (by decide : step^[15] 1224 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_783 :
    ∃ t : ℕ, step^[t] (2 * (162 * 783 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 254014 = 271256) (by decide : step^[15] 271256 = 3017)) (by decide : step^[15] 3017 = 3226)) (by decide : step^[12] 3226 = 2))⟩
private theorem exists_784 :
    ∃ t : ℕ, step^[t] (2 * (162 * 784 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 254338 = 5658) (by decide : step^[15] 5658 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_785 :
    ∃ t : ℕ, step^[t] (2 * (162 * 785 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 254662 = 5666) (by decide : step^[15] 5666 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_786 :
    ∃ t : ℕ, step^[t] (2 * (162 * 786 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 254986 = 2836) (by decide : step^[15] 2836 = 72718)) (by decide : step^[15] 72718 = 38830)) (by decide : step^[15] 38830 = 82942)) (by decide : step^[15] 82942 = 354293)) (by decide : step^[15] 354293 = 4540090)) (by decide : step^[15] 4540090 = 202010)) (by decide : step^[15] 202010 = 35962)) (by decide : step^[15] 35962 = 3202)) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_787 :
    ∃ t : ℕ, step^[t] (2 * (162 * 787 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 255310 = 136320) (by decide : step^[15] 136320 = 72790)) (by decide : step^[15] 72790 = 3239)) (by decide : step^[15] 3239 = 6920)) (by decide : step^[15] 6920 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_788 :
    ∃ t : ℕ, step^[t] (2 * (162 * 788 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 255634 = 22750) (by decide : step^[15] 22750 = 24296)) (by decide : step^[15] 24296 = 270)) (by decide : step^[15] 270 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_789 :
    ∃ t : ℕ, step^[t] (2 * (162 * 789 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 255958 = 273334) (by decide : step^[15] 273334 = 1013)) (by decide : step^[15] 1013 = 541)) (by decide : step^[15] 541 = 290)) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_790 :
    ∃ t : ℕ, step^[t] (2 * (162 * 790 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 256282 = 950) (by decide : step^[15] 950 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_791 :
    ∃ t : ℕ, step^[t] (2 * (162 * 791 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 256606 = 137012) (by decide : step^[15] 137012 = 292625)) (by decide : step^[15] 292625 = 52082)) (by decide : step^[15] 52082 = 96)) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_792 :
    ∃ t : ℕ, step^[t] (2 * (162 * 792 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 256930 = 11434) (by decide : step^[15] 11434 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_793 :
    ∃ t : ℕ, step^[t] (2 * (162 * 793 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 257254 = 137362) (by decide : step^[15] 137362 = 146690)) (by decide : step^[15] 146690 = 78326)) (by decide : step^[15] 78326 = 83645)) (by decide : step^[15] 83645 = 44662)) (by decide : step^[15] 44662 = 165)) (by decide : step^[14] 165 = 2))⟩
private theorem exists_794 :
    ∃ t : ℕ, step^[t] (2 * (162 * 794 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 257578 = 239) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_795 :
    ∃ t : ℕ, step^[t] (2 * (162 * 795 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 257902 = 11475) (by decide : step^[15] 11475 = 510)) (by decide : step^[15] 510 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_796 :
    ∃ t : ℕ, step^[t] (2 * (162 * 796 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 258226 = 5746) (by decide : step^[15] 5746 = 1535)) (by decide : step^[15] 1535 = 157462)) (by decide : step^[15] 157462 = 336310)) (by decide : step^[15] 336310 = 179570)) (by decide : step^[15] 179570 = 47942)) (by decide : step^[15] 47942 = 2134)) (by decide : step^[15] 2134 = 574)) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_797 :
    ∃ t : ℕ, step^[t] (2 * (162 * 797 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 258550 = 276101) (by decide : step^[15] 276101 = 36855)) (by decide : step^[15] 36855 = 39357)) (by decide : step^[15] 39357 = 504358)) (by decide : step^[15] 504358 = 1077190)) (by decide : step^[15] 1077190 = 7988)) (by decide : step^[15] 7988 = 17063)) (by decide : step^[15] 17063 = 18222)) (by decide : step^[15] 18222 = 406)) (by decide : step^[15] 406 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_798 :
    ∃ t : ℕ, step^[t] (2 * (162 * 798 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 258874 = 23037) (by decide : step^[15] 23037 = 6150)) (by decide : step^[15] 6150 = 1646)) (by decide : step^[15] 1646 = 293)) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_799 :
    ∃ t : ℕ, step^[t] (2 * (162 * 799 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 259198 = 23066) (by decide : step^[15] 23066 = 514)) (by decide : step^[15] 514 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_800 :
    ∃ t : ℕ, step^[t] (2 * (162 * 800 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 259522 = 138570) (by decide : step^[15] 138570 = 147986)) (by decide : step^[15] 147986 = 79018)) (by decide : step^[15] 79018 = 293)) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_801 :
    ∃ t : ℕ, step^[t] (2 * (162 * 801 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 259846 = 11562) (by decide : step^[15] 11562 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_802 :
    ∃ t : ℕ, step^[t] (2 * (162 * 802 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 260170 = 138922) (by decide : step^[15] 138922 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_803 :
    ∃ t : ℕ, step^[t] (2 * (162 * 803 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 260494 = 139090) (by decide : step^[15] 139090 = 148533)) (by decide : step^[15] 148533 = 1903390)) (by decide : step^[15] 1903390 = 42345)) (by decide : step^[15] 42345 = 3768)) (by decide : step^[15] 3768 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_804 :
    ∃ t : ℕ, step^[t] (2 * (162 * 804 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 260818 = 23210) (by decide : step^[13] 23210 = 2))⟩
private theorem exists_805 :
    ∃ t : ℕ, step^[t] (2 * (162 * 805 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 261142 = 5810) (by decide : step^[15] 5810 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_806 :
    ∃ t : ℕ, step^[t] (2 * (162 * 806 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 261466 = 2908) (by decide : step^[15] 2908 = 778)) (by decide : step^[15] 778 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_807 :
    ∃ t : ℕ, step^[t] (2 * (162 * 807 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 261790 = 279562) (by decide : step^[15] 279562 = 3110)) (by decide : step^[15] 3110 = 138)) (by decide : step^[7] 138 = 2))⟩
private theorem exists_808 :
    ∃ t : ℕ, step^[t] (2 * (162 * 808 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 262114 = 23327) (by decide : step^[15] 23327 = 99646)) (by decide : step^[15] 99646 = 212822)) (by decide : step^[15] 212822 = 56818)) (by decide : step^[15] 56818 = 2528)) (by decide : step^[15] 2528 = 338)) (by decide : step^[15] 338 = 728)) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_809 :
    ∃ t : ℕ, step^[t] (2 * (162 * 809 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 262438 = 46709) (by decide : step^[15] 46709 = 598570)) (by decide : step^[15] 598570 = 92)) (by decide : step^[15] 92 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_810 :
    ∃ t : ℕ, step^[t] (2 * (162 * 810 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 262762 = 974) (by decide : step^[15] 974 = 2086)) (by decide : step^[15] 2086 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_811 :
    ∃ t : ℕ, step^[t] (2 * (162 * 811 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 263086 = 140474) (by decide : step^[15] 140474 = 521)) (by decide : step^[15] 521 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_812 :
    ∃ t : ℕ, step^[t] (2 * (162 * 812 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 263410 = 11720) (by decide : step^[15] 11720 = 6262)) (by decide : step^[15] 6262 = 6694)) (by decide : step^[15] 6694 = 7154)) (by decide : step^[15] 7154 = 79)) (by decide : step^[15] 79 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_813 :
    ∃ t : ℕ, step^[t] (2 * (162 * 813 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 263734 = 563273) (by decide : step^[15] 563273 = 2406022)) (by decide : step^[15] 2406022 = 642334)) (by decide : step^[15] 642334 = 685934)) (by decide : step^[15] 685934 = 61042)) (by decide : step^[15] 61042 = 16298)) (by decide : step^[15] 16298 = 2914)) (by decide : step^[15] 2914 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_814 :
    ∃ t : ℕ, step^[t] (2 * (162 * 814 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 264058 = 563974) (by decide : step^[15] 563974 = 1045)) (by decide : step^[15] 1045 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_815 :
    ∃ t : ℕ, step^[t] (2 * (162 * 815 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 264382 = 564658) (by decide : step^[15] 564658 = 25126)) (by decide : step^[15] 25126 = 53674)) (by decide : step^[15] 53674 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_816 :
    ∃ t : ℕ, step^[t] (2 * (162 * 816 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 264706 = 2944) (by decide : step^[15] 2944 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_817 :
    ∃ t : ℕ, step^[t] (2 * (162 * 817 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 265030 = 11794) (by decide : step^[15] 11794 = 6299)) (by decide : step^[15] 6299 = 560)) (by decide : step^[15] 560 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_818 :
    ∃ t : ℕ, step^[t] (2 * (162 * 818 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 265354 = 20) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_819 :
    ∃ t : ℕ, step^[t] (2 * (162 * 819 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 265678 = 283712) (by decide : step^[15] 283712 = 151486)) (by decide : step^[15] 151486 = 26961)) (by decide : step^[15] 26961 = 57590)) (by decide : step^[15] 57590 = 2562)) (by decide : step^[15] 2562 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_820 :
    ∃ t : ℕ, step^[t] (2 * (162 * 820 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 266002 = 142030) (by decide : step^[15] 142030 = 303344)) (by decide : step^[15] 303344 = 6748)) (by decide : step^[15] 6748 = 7208)) (by decide : step^[15] 7208 = 7702)) (by decide : step^[15] 7702 = 171)) (by decide : step^[15] 171 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_821 :
    ∃ t : ℕ, step^[t] (2 * (162 * 821 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 266326 = 2962) (by decide : step^[15] 2962 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_822 :
    ∃ t : ℕ, step^[t] (2 * (162 * 822 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 266650 = 1977) (by decide : step^[15] 1977 = 530)) (by decide : step^[15] 530 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_823 :
    ∃ t : ℕ, step^[t] (2 * (162 * 823 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 266974 = 23758) (by decide : step^[15] 23758 = 50746)) (by decide : step^[15] 50746 = 2258)) (by decide : step^[15] 2258 = 100)) (by decide : step^[9] 100 = 2))⟩
private theorem exists_824 :
    ∃ t : ℕ, step^[t] (2 * (162 * 824 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 267298 = 20) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_825 :
    ∃ t : ℕ, step^[t] (2 * (162 * 825 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 267622 = 5954) (by decide : step^[15] 5954 = 132)) (by decide : step^[15] 132 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_826 :
    ∃ t : ℕ, step^[t] (2 * (162 * 826 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 267946 = 41) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_827 :
    ∃ t : ℕ, step^[t] (2 * (162 * 827 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 268270 = 23873) (by decide : step^[15] 23873 = 531)) (by decide : step^[15] 531 = 284)) (by decide : step^[15] 284 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_828 :
    ∃ t : ℕ, step^[t] (2 * (162 * 828 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 268594 = 11951) (by decide : step^[15] 11951 = 1063)) (by decide : step^[15] 1063 = 1138)) (by decide : step^[15] 1138 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_829 :
    ∃ t : ℕ, step^[t] (2 * (162 * 829 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 268918 = 498) (by decide : step^[15] 498 = 538)) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_830 :
    ∃ t : ℕ, step^[t] (2 * (162 * 830 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 269242 = 23962) (by decide : step^[15] 23962 = 89)) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_831 :
    ∃ t : ℕ, step^[t] (2 * (162 * 831 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 269566 = 575727) (by decide : step^[15] 575727 = 2459213)) (by decide : step^[15] 2459213 = 31513486)) (by decide : step^[15] 31513486 = 701090)) (by decide : step^[15] 701090 = 748682)) (by decide : step^[15] 748682 = 16658)) (by decide : step^[15] 16658 = 17792)) (by decide : step^[15] 17792 = 4751)) (by decide : step^[15] 4751 = 10150)) (by decide : step^[15] 10150 = 903)) (by decide : step^[15] 903 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_832 :
    ∃ t : ℕ, step^[t] (2 * (162 * 832 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 269890 = 3002) (by decide : step^[15] 3002 = 538)) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_833 :
    ∃ t : ℕ, step^[t] (2 * (162 * 833 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 270214 = 288562) (by decide : step^[15] 288562 = 267)) (by decide : step^[12] 267 = 2))⟩
private theorem exists_834 :
    ∃ t : ℕ, step^[t] (2 * (162 * 834 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 270538 = 12038) (by decide : step^[15] 12038 = 536)) (by decide : step^[12] 536 = 2))⟩
private theorem exists_835 :
    ∃ t : ℕ, step^[t] (2 * (162 * 835 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 270862 = 289250) (by decide : step^[15] 289250 = 3218)) (by decide : step^[15] 3218 = 3442)) (by decide : step^[15] 3442 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_836 :
    ∃ t : ℕ, step^[t] (2 * (162 * 836 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 271186 = 579190) (by decide : step^[15] 579190 = 51542)) (by decide : step^[15] 51542 = 573)) (by decide : step^[15] 573 = 153)) (by decide : step^[15] 153 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_837 :
    ∃ t : ℕ, step^[t] (2 * (162 * 837 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 271510 = 12082) (by decide : step^[15] 12082 = 1078)) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_838 :
    ∃ t : ℕ, step^[t] (2 * (162 * 838 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 271834 = 24191) (by decide : step^[15] 24191 = 103335)) (by decide : step^[15] 103335 = 110350)) (by decide : step^[15] 110350 = 4910)) (by decide : step^[15] 4910 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_839 :
    ∃ t : ℕ, step^[t] (2 * (162 * 839 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 272158 = 145318) (by decide : step^[15] 145318 = 155186)) (by decide : step^[15] 155186 = 331450)) (by decide : step^[15] 331450 = 14748)) (by decide : step^[15] 14748 = 47254)) (by decide : step^[15] 47254 = 4210)) (by decide : step^[15] 4210 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_840 :
    ∃ t : ℕ, step^[t] (2 * (162 * 840 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 272482 = 6062) (by decide : step^[15] 6062 = 12958)) (by decide : step^[15] 12958 = 27682)) (by decide : step^[15] 27682 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_841 :
    ∃ t : ℕ, step^[t] (2 * (162 * 841 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 272806 = 48554) (by decide : step^[15] 48554 = 542)) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_842 :
    ∃ t : ℕ, step^[t] (2 * (162 * 842 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 273130 = 506) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_843 :
    ∃ t : ℕ, step^[t] (2 * (162 * 843 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 273454 = 24335) (by decide : step^[15] 24335 = 311854)) (by decide : step^[15] 311854 = 27752)) (by decide : step^[15] 27752 = 14819)) (by decide : step^[15] 14819 = 94958)) (by decide : step^[15] 94958 = 16901)) (by decide : step^[15] 16901 = 752)) (by decide : step^[15] 752 = 402)) (by decide : step^[10] 402 = 2))⟩
private theorem exists_844 :
    ∃ t : ℕ, step^[t] (2 * (162 * 844 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 273778 = 3045) (by decide : step^[15] 3045 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_845 :
    ∃ t : ℕ, step^[t] (2 * (162 * 845 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 274102 = 146354) (by decide : step^[15] 146354 = 6514)) (by decide : step^[15] 6514 = 3482)) (by decide : step^[15] 3482 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_846 :
    ∃ t : ℕ, step^[t] (2 * (162 * 846 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 274426 = 1172230) (by decide : step^[15] 1172230 = 26079)) (by decide : step^[15] 26079 = 668402)) (by decide : step^[15] 668402 = 713771)) (by decide : step^[15] 713771 = 15879)) (by decide : step^[15] 15879 = 706)) (by decide : step^[15] 706 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_847 :
    ∃ t : ℕ, step^[t] (2 * (162 * 847 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 274750 = 586799) (by decide : step^[15] 586799 = 1253254)) (by decide : step^[15] 1253254 = 1338322)) (by decide : step^[15] 1338322 = 714579)) (by decide : step^[15] 714579 = 763079)) (by decide : step^[15] 763079 = 67906)) (by decide : step^[15] 67906 = 36260)) (by decide : step^[15] 36260 = 1613)) (by decide : step^[15] 1613 = 20686)) (by decide : step^[15] 20686 = 22092)) (by decide : step^[15] 22092 = 11798)) (by decide : step^[15] 11798 = 262)) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_848 :
    ∃ t : ℕ, step^[t] (2 * (162 * 848 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 275074 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_849 :
    ∃ t : ℕ, step^[t] (2 * (162 * 849 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 275398 = 24514) (by decide : step^[15] 24514 = 13091)) (by decide : step^[15] 13091 = 6990)) (by decide : step^[15] 6990 = 3734)) (by decide : step^[15] 3734 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_850 :
    ∃ t : ℕ, step^[t] (2 * (162 * 850 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 275722 = 6134) (by decide : step^[15] 6134 = 1638)) (by decide : step^[15] 1638 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_851 :
    ∃ t : ℕ, step^[t] (2 * (162 * 851 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 276046 = 589570) (by decide : step^[15] 589570 = 39350)) (by decide : step^[15] 39350 = 3502)) (by decide : step^[15] 3502 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_852 :
    ∃ t : ℕ, step^[t] (2 * (162 * 852 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 276370 = 6148) (by decide : step^[15] 6148 = 273)) (by decide : step^[15] 273 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_853 :
    ∃ t : ℕ, step^[t] (2 * (162 * 853 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 276694 = 73869) (by decide : step^[15] 73869 = 157767)) (by decide : step^[15] 157767 = 168476)) (by decide : step^[15] 168476 = 44978)) (by decide : step^[15] 44978 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_854 :
    ∃ t : ℕ, step^[t] (2 * (162 * 854 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 277018 = 513) (by decide : step^[15] 513 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_855 :
    ∃ t : ℕ, step^[t] (2 * (162 * 855 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 277342 = 296170) (by decide : step^[15] 296170 = 6590)) (by decide : step^[15] 6590 = 586)) (by decide : step^[15] 586 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_856 :
    ∃ t : ℕ, step^[t] (2 * (162 * 856 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 277666 = 6177) (by decide : step^[15] 6177 = 550)) (by decide : step^[15] 550 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_857 :
    ∃ t : ℕ, step^[t] (2 * (162 * 857 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 277990 = 24738) (by decide : step^[15] 24738 = 1102)) (by decide : step^[15] 1102 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_858 :
    ∃ t : ℕ, step^[t] (2 * (162 * 858 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 278314 = 3096) (by decide : step^[15] 3096 = 1655)) (by decide : step^[15] 1655 = 84886)) (by decide : step^[15] 84886 = 22666)) (by decide : step^[15] 22666 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_859 :
    ∃ t : ℕ, step^[t] (2 * (162 * 859 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 278638 = 595106) (by decide : step^[15] 595106 = 635506)) (by decide : step^[15] 635506 = 339322)) (by decide : step^[15] 339322 = 15098)) (by decide : step^[15] 15098 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_860 :
    ∃ t : ℕ, step^[t] (2 * (162 * 860 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 278962 = 24826) (by decide : step^[15] 24826 = 26518)) (by decide : step^[15] 26518 = 590)) (by decide : step^[15] 590 = 634)) (by decide : step^[15] 634 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_861 :
    ∃ t : ℕ, step^[t] (2 * (162 * 861 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 279286 = 74561) (by decide : step^[15] 74561 = 276)) (by decide : step^[15] 276 = 3554)) (by decide : step^[15] 3554 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_862 :
    ∃ t : ℕ, step^[t] (2 * (162 * 862 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 279610 = 12442) (by decide : step^[15] 12442 = 554)) (by decide : step^[8] 554 = 2))⟩
private theorem exists_863 :
    ∃ t : ℕ, step^[t] (2 * (162 * 863 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 279934 = 298935) (by decide : step^[15] 298935 = 638450)) (by decide : step^[15] 638450 = 1183)) (by decide : step^[15] 1183 = 5057)) (by decide : step^[15] 5057 = 112)) (by decide : step^[15] 112 = 2914)) (by decide : step^[15] 2914 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_864 :
    ∃ t : ℕ, step^[t] (2 * (162 * 864 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 280258 = 149642) (by decide : step^[15] 149642 = 278)) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_865 :
    ∃ t : ℕ, step^[t] (2 * (162 * 865 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 280582 = 6242) (by decide : step^[15] 6242 = 278)) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_866 :
    ∃ t : ℕ, step^[t] (2 * (162 * 866 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 280906 = 24998) (by decide : step^[15] 24998 = 4450)) (by decide : step^[15] 4450 = 598)) (by decide : step^[15] 598 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_867 :
    ∃ t : ℕ, step^[t] (2 * (162 * 867 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 281230 = 300320) (by decide : step^[15] 300320 = 6682)) (by decide : step^[15] 6682 = 149)) (by decide : step^[15] 149 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_868 :
    ∃ t : ℕ, step^[t] (2 * (162 * 868 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 281554 = 150333) (by decide : step^[15] 150333 = 80270)) (by decide : step^[15] 80270 = 42862)) (by decide : step^[15] 42862 = 7630)) (by decide : step^[15] 7630 = 8150)) (by decide : step^[15] 8150 = 4353)) (by decide : step^[15] 4353 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_869 :
    ∃ t : ℕ, step^[t] (2 * (162 * 869 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 281878 = 12542) (by decide : step^[15] 12542 = 26790)) (by decide : step^[15] 26790 = 57226)) (by decide : step^[15] 57226 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_870 :
    ∃ t : ℕ, step^[t] (2 * (162 * 870 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 282202 = 261) (by decide : step^[15] 261 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_871 :
    ∃ t : ℕ, step^[t] (2 * (162 * 871 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 282526 = 25142) (by decide : step^[15] 25142 = 53702)) (by decide : step^[15] 53702 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_872 :
    ∃ t : ℕ, step^[t] (2 * (162 * 872 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 282850 = 6298) (by decide : step^[15] 6298 = 562)) (by decide : step^[15] 562 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_873 :
    ∃ t : ℕ, step^[t] (2 * (162 * 873 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 283174 = 604798) (by decide : step^[15] 604798 = 2583394)) (by decide : step^[15] 2583394 = 1197)) (by decide : step^[15] 1197 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_874 :
    ∃ t : ℕ, step^[t] (2 * (162 * 874 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 283498 = 12615) (by decide : step^[15] 12615 = 26945)) (by decide : step^[15] 26945 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_875 :
    ∃ t : ℕ, step^[t] (2 * (162 * 875 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 283822 = 25258) (by decide : step^[15] 25258 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_876 :
    ∃ t : ℕ, step^[t] (2 * (162 * 876 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 284146 = 6321) (by decide : step^[15] 6321 = 3382)) (by decide : step^[15] 3382 = 3614)) (by decide : step^[15] 3614 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_877 :
    ∃ t : ℕ, step^[t] (2 * (162 * 877 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 284470 = 12657) (by decide : step^[15] 12657 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_878 :
    ∃ t : ℕ, step^[t] (2 * (162 * 878 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 284794 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_879 :
    ∃ t : ℕ, step^[t] (2 * (162 * 879 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 285118 = 25372) (by decide : step^[15] 25372 = 1694)) (by decide : step^[15] 1694 = 75)) (by decide : step^[7] 75 = 2))⟩
private theorem exists_880 :
    ∃ t : ℕ, step^[t] (2 * (162 * 880 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 285442 = 6350) (by decide : step^[15] 6350 = 6783)) (by decide : step^[15] 6783 = 28977)) (by decide : step^[15] 28977 = 15478)) (by decide : step^[15] 15478 = 344)) (by decide : step^[15] 344 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_881 :
    ∃ t : ℕ, step^[t] (2 * (162 * 881 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 285766 = 50866) (by decide : step^[15] 50866 = 2266)) (by decide : step^[15] 2266 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_882 :
    ∃ t : ℕ, step^[t] (2 * (162 * 882 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 286090 = 6370) (by decide : step^[15] 6370 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_883 :
    ∃ t : ℕ, step^[t] (2 * (162 * 883 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 286414 = 611711) (by decide : step^[15] 611711 = 31355018)) (by decide : step^[15] 31355018 = 116261)) (by decide : step^[15] 116261 = 5174)) (by decide : step^[15] 5174 = 460)) (by decide : step^[15] 460 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_884 :
    ∃ t : ℕ, step^[t] (2 * (162 * 884 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 286738 = 12758) (by decide : step^[15] 12758 = 6814)) (by decide : step^[15] 6814 = 606)) (by decide : step^[15] 606 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_885 :
    ∃ t : ℕ, step^[t] (2 * (162 * 885 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 287062 = 6386) (by decide : step^[15] 6386 = 1706)) (by decide : step^[7] 1706 = 2))⟩
private theorem exists_886 :
    ∃ t : ℕ, step^[t] (2 * (162 * 886 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 287386 = 25575) (by decide : step^[15] 25575 = 189)) (by decide : step^[15] 189 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_887 :
    ∃ t : ℕ, step^[t] (2 * (162 * 887 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 287710 = 307239) (by decide : step^[15] 307239 = 328094)) (by decide : step^[15] 328094 = 700730)) (by decide : step^[15] 700730 = 15590)) (by decide : step^[15] 15590 = 694)) (by decide : step^[15] 694 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_888 :
    ∃ t : ℕ, step^[t] (2 * (162 * 888 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 288034 = 38450) (by decide : step^[15] 38450 = 41066)) (by decide : step^[15] 41066 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_889 :
    ∃ t : ℕ, step^[t] (2 * (162 * 889 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 288358 = 2138) (by decide : step^[13] 2138 = 2))⟩
private theorem exists_890 :
    ∃ t : ℕ, step^[t] (2 * (162 * 890 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 288682 = 2141) (by decide : step^[15] 2141 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_891 :
    ∃ t : ℕ, step^[t] (2 * (162 * 891 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 289006 = 1071) (by decide : step^[15] 1071 = 2290)) (by decide : step^[15] 2290 = 612)) (by decide : step^[15] 612 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_892 :
    ∃ t : ℕ, step^[t] (2 * (162 * 892 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 289330 = 308974) (by decide : step^[15] 308974 = 1145)) (by decide : step^[15] 1145 = 612)) (by decide : step^[15] 612 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_893 :
    ∃ t : ℕ, step^[t] (2 * (162 * 893 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 289654 = 77330) (by decide : step^[15] 77330 = 41291)) (by decide : step^[15] 41291 = 1838)) (by decide : step^[15] 1838 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_894 :
    ∃ t : ℕ, step^[t] (2 * (162 * 894 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 289978 = 25810) (by decide : step^[15] 25810 = 27566)) (by decide : step^[15] 27566 = 2453)) (by decide : step^[15] 2453 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_895 :
    ∃ t : ℕ, step^[t] (2 * (162 * 895 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 290302 = 1240028) (by decide : step^[15] 1240028 = 165524)) (by decide : step^[15] 165524 = 353519)) (by decide : step^[15] 353519 = 1510055)) (by decide : step^[15] 1510055 = 1612545)) (by decide : step^[15] 1612545 = 17937)) (by decide : step^[15] 17937 = 66)) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_896 :
    ∃ t : ℕ, step^[t] (2 * (162 * 896 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 290626 = 6466) (by decide : step^[15] 6466 = 3455)) (by decide : step^[15] 3455 = 177146)) (by decide : step^[15] 177146 = 378350)) (by decide : step^[15] 378350 = 202018)) (by decide : step^[15] 202018 = 4494)) (by decide : step^[15] 4494 = 2402)) (by decide : step^[15] 2402 = 1294)) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_897 :
    ∃ t : ℕ, step^[t] (2 * (162 * 897 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 290950 = 25892) (by decide : step^[15] 25892 = 13826)) (by decide : step^[15] 13826 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_898 :
    ∃ t : ℕ, step^[t] (2 * (162 * 898 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 291274 = 19442) (by decide : step^[15] 19442 = 432)) (by decide : step^[15] 432 = 231)) (by decide : step^[15] 231 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_899 :
    ∃ t : ℕ, step^[t] (2 * (162 * 899 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 291598 = 540) (by decide : step^[15] 540 = 72)) (by decide : step^[15] 72 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_900 :
    ∃ t : ℕ, step^[t] (2 * (162 * 900 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 291922 = 311738) (by decide : step^[15] 311738 = 55484)) (by decide : step^[15] 55484 = 1422034)) (by decide : step^[15] 1422034 = 63274)) (by decide : step^[15] 63274 = 706)) (by decide : step^[15] 706 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩

private theorem block_751_775 (i : ℕ) (hlo : 751 ≤ i) (hhi : i ≤ 775) :
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 750 < i → i ≤ 900 → ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

def H2 : Prop := ∀ i : ℕ, 900 < i → ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 751 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 900
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
