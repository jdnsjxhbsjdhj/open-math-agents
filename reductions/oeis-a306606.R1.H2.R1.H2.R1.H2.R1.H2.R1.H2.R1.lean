import OMAReductions.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306606.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a306606

private theorem exists_901 (h0 : 0 < 901) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (901 : ℤ) :=
  ⟨1, 5, (-3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_902 (h0 : 0 < 902) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (902 : ℤ) :=
  ⟨1, 5, (-4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_903 (h0 : 0 < 903) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (903 : ℤ) :=
  ⟨12, 5, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_904 (h0 : 0 < 904) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (904 : ℤ) :=
  ⟨1, 5, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_905 (h0 : 0 < 905) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (905 : ℤ) :=
  ⟨2, 5, (-4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_906 (h0 : 0 < 906) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (906 : ℤ) :=
  ⟨11, 7, (1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_907 (h0 : 0 < 907) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (907 : ℤ) :=
  ⟨2, 5, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_908 (h0 : 0 < 908) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (908 : ℤ) :=
  ⟨1, 7, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_909 (h0 : 0 < 909) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (909 : ℤ) :=
  ⟨3, 5, (-3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_910 (h0 : 0 < 910) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (910 : ℤ) :=
  ⟨1, 5, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_911 (h0 : 0 < 911) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (911 : ℤ) :=
  ⟨2, 7, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_912 (h0 : 0 < 912) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (912 : ℤ) :=
  ⟨3, 5, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_913 (h0 : 0 < 913) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (913 : ℤ) :=
  ⟨2, 5, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_914 (h0 : 0 < 914) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (914 : ℤ) :=
  ⟨9, 7, (-2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_915 (h0 : 0 < 915) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (915 : ℤ) :=
  ⟨9, 7, (0 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_916 (h0 : 0 < 916) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (916 : ℤ) :=
  ⟨3, 7, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_917 (h0 : 0 < 917) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (917 : ℤ) :=
  ⟨1, 6, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_918 (h0 : 0 < 918) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (918 : ℤ) :=
  ⟨3, 5, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_919 (h0 : 0 < 919) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (919 : ℤ) :=
  ⟨4, 5, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_920 (h0 : 0 < 920) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (920 : ℤ) :=
  ⟨2, 6, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_921 (h0 : 0 < 921) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (921 : ℤ) :=
  ⟨7, 4, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_922 (h0 : 0 < 922) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (922 : ℤ) :=
  ⟨6, 7, (-1 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_923 (h0 : 0 < 923) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (923 : ℤ) :=
  ⟨4, 7, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_924 (h0 : 0 < 924) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (924 : ℤ) :=
  ⟨16, 6, (-3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_925 (h0 : 0 < 925) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (925 : ℤ) :=
  ⟨3, 6, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_926 (h0 : 0 < 926) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (926 : ℤ) :=
  ⟨1, 6, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_927 (h0 : 0 < 927) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (927 : ℤ) :=
  ⟨6, 6, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_928 (h0 : 0 < 928) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (928 : ℤ) :=
  ⟨1, 6, (4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_929 (h0 : 0 < 929) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (929 : ℤ) :=
  ⟨1, 7, (3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_930 (h0 : 0 < 930) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (930 : ℤ) :=
  ⟨11, 7, (2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_931 (h0 : 0 < 931) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (931 : ℤ) :=
  ⟨1, 7, (3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_932 (h0 : 0 < 932) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (932 : ℤ) :=
  ⟨1, 7, (-2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_933 (h0 : 0 < 933) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (933 : ℤ) :=
  ⟨10, 7, (-2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_934 (h0 : 0 < 934) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (934 : ℤ) :=
  ⟨1, 6, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_935 (h0 : 0 < 935) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (935 : ℤ) :=
  ⟨1, 0, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_936 (h0 : 0 < 936) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (936 : ℤ) :=
  ⟨1, 1, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_937 (h0 : 0 < 937) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (937 : ℤ) :=
  ⟨1, 7, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_938 (h0 : 0 < 938) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (938 : ℤ) :=
  ⟨2, 0, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_939 (h0 : 0 < 939) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (939 : ℤ) :=
  ⟨2, 1, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_940 (h0 : 0 < 940) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (940 : ℤ) :=
  ⟨2, 7, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_941 (h0 : 0 < 941) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (941 : ℤ) :=
  ⟨1, 6, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_942 (h0 : 0 < 942) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (942 : ℤ) :=
  ⟨3, 6, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_943 (h0 : 0 < 943) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (943 : ℤ) :=
  ⟨3, 0, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_944 (h0 : 0 < 944) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (944 : ℤ) :=
  ⟨1, 2, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_945 (h0 : 0 < 945) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (945 : ℤ) :=
  ⟨3, 7, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_946 (h0 : 0 < 946) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (946 : ℤ) :=
  ⟨4, 7, (3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_947 (h0 : 0 < 947) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (947 : ℤ) :=
  ⟨2, 2, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_948 (h0 : 0 < 948) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (948 : ℤ) :=
  ⟨19, 6, (3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_949 (h0 : 0 < 949) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (949 : ℤ) :=
  ⟨3, 6, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_950 (h0 : 0 < 950) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (950 : ℤ) :=
  ⟨4, 0, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_951 (h0 : 0 < 951) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (951 : ℤ) :=
  ⟨4, 1, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_952 (h0 : 0 < 952) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (952 : ℤ) :=
  ⟨1, 5, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_953 (h0 : 0 < 953) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (953 : ℤ) :=
  ⟨5, 7, (3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_954 (h0 : 0 < 954) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (954 : ℤ) :=
  ⟨9, 6, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_955 (h0 : 0 < 955) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (955 : ℤ) :=
  ⟨1, 6, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_956 (h0 : 0 < 956) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (956 : ℤ) :=
  ⟨4, 6, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_957 (h0 : 0 < 957) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (957 : ℤ) :=
  ⟨13, 7, (-1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_958 (h0 : 0 < 958) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (958 : ℤ) :=
  ⟨2, 6, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_959 (h0 : 0 < 959) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (959 : ℤ) :=
  ⟨4, 2, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_960 (h0 : 0 < 960) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (960 : ℤ) :=
  ⟨3, 5, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_961 (h0 : 0 < 961) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (961 : ℤ) :=
  ⟨5, 7, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_962 (h0 : 0 < 962) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (962 : ℤ) :=
  ⟨11, 7, (-2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_963 (h0 : 0 < 963) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (963 : ℤ) :=
  ⟨3, 6, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_964 (h0 : 0 < 964) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (964 : ℤ) :=
  ⟨6, 7, (3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_965 (h0 : 0 < 965) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (965 : ℤ) :=
  ⟨1, 0, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_966 (h0 : 0 < 966) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (966 : ℤ) :=
  ⟨1, 1, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_967 (h0 : 0 < 967) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (967 : ℤ) :=
  ⟨4, 5, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_968 (h0 : 0 < 968) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (968 : ℤ) :=
  ⟨2, 0, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_969 (h0 : 0 < 969) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (969 : ℤ) :=
  ⟨1, 0, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_970 (h0 : 0 < 970) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (970 : ℤ) :=
  ⟨1, 0, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_971 (h0 : 0 < 971) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (971 : ℤ) :=
  ⟨1, 1, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_972 (h0 : 0 < 972) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (972 : ℤ) :=
  ⟨2, 0, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_973 (h0 : 0 < 973) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (973 : ℤ) :=
  ⟨1, 0, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_974 (h0 : 0 < 974) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (974 : ℤ) :=
  ⟨1, 1, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_975 (h0 : 0 < 975) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (975 : ℤ) :=
  ⟨20, 4, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_976 (h0 : 0 < 976) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (976 : ℤ) :=
  ⟨1, 6, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_977 (h0 : 0 < 977) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (977 : ℤ) :=
  ⟨2, 1, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_978 (h0 : 0 < 978) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (978 : ℤ) :=
  ⟨1, 2, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_979 (h0 : 0 < 979) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (979 : ℤ) :=
  ⟨1, 2, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_980 (h0 : 0 < 980) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (980 : ℤ) :=
  ⟨4, 0, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_981 (h0 : 0 < 981) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (981 : ℤ) :=
  ⟨2, 2, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_982 (h0 : 0 < 982) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (982 : ℤ) :=
  ⟨1, 2, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_983 (h0 : 0 < 983) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (983 : ℤ) :=
  ⟨7, 0, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_984 (h0 : 0 < 984) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (984 : ℤ) :=
  ⟨3, 6, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_985 (h0 : 0 < 985) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (985 : ℤ) :=
  ⟨2, 2, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_986 (h0 : 0 < 986) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (986 : ℤ) :=
  ⟨3, 2, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_987 (h0 : 0 < 987) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (987 : ℤ) :=
  ⟨3, 2, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_988 (h0 : 0 < 988) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (988 : ℤ) :=
  ⟨4, 0, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_989 (h0 : 0 < 989) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (989 : ℤ) :=
  ⟨4, 1, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_990 (h0 : 0 < 990) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (990 : ℤ) :=
  ⟨3, 2, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_991 (h0 : 0 < 991) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (991 : ℤ) :=
  ⟨4, 6, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_992 (h0 : 0 < 992) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (992 : ℤ) :=
  ⟨7, 2, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_993 (h0 : 0 < 993) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (993 : ℤ) :=
  ⟨4, 2, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_994 (h0 : 0 < 994) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (994 : ℤ) :=
  ⟨1, 0, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_995 (h0 : 0 < 995) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (995 : ℤ) :=
  ⟨1, 1, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_996 (h0 : 0 < 996) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (996 : ℤ) :=
  ⟨19, 6, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_997 (h0 : 0 < 997) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (997 : ℤ) :=
  ⟨2, 0, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_998 (h0 : 0 < 998) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (998 : ℤ) :=
  ⟨1, 5, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_999 (h0 : 0 < 999) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (999 : ℤ) :=
  ⟨8, 1, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1000 (h0 : 0 < 1000) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1000 : ℤ) :=
  ⟨1, 5, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1001 (h0 : 0 < 1001) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1001 : ℤ) :=
  ⟨1, 3, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1002 (h0 : 0 < 1002) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1002 : ℤ) :=
  ⟨3, 0, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1003 (h0 : 0 < 1003) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1003 : ℤ) :=
  ⟨1, 2, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1004 (h0 : 0 < 1004) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1004 : ℤ) :=
  ⟨2, 3, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1005 (h0 : 0 < 1005) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1005 : ℤ) :=
  ⟨1, 3, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1006 (h0 : 0 < 1006) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1006 : ℤ) :=
  ⟨1, 3, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1007 (h0 : 0 < 1007) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1007 : ℤ) :=
  ⟨8, 2, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1008 (h0 : 0 < 1008) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1008 : ℤ) :=
  ⟨2, 3, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1009 (h0 : 0 < 1009) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1009 : ℤ) :=
  ⟨1, 3, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1010 (h0 : 0 < 1010) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1010 : ℤ) :=
  ⟨1, 7, (-3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1011 (h0 : 0 < 1011) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1011 : ℤ) :=
  ⟨3, 2, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1012 (h0 : 0 < 1012) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1012 : ℤ) :=
  ⟨1, 7, (-3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1013 (h0 : 0 < 1013) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1013 : ℤ) :=
  ⟨2, 7, (-3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1014 (h0 : 0 < 1014) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1014 : ℤ) :=
  ⟨3, 3, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1015 (h0 : 0 < 1015) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1015 : ℤ) :=
  ⟨2, 7, (-3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1016 (h0 : 0 < 1016) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1016 : ℤ) :=
  ⟨4, 3, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1017 (h0 : 0 < 1017) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1017 : ℤ) :=
  ⟨3, 3, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1018 (h0 : 0 < 1018) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1018 : ℤ) :=
  ⟨1, 0, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1019 (h0 : 0 < 1019) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1019 : ℤ) :=
  ⟨1, 1, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1020 (h0 : 0 < 1020) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1020 : ℤ) :=
  ⟨3, 7, (-3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1021 (h0 : 0 < 1021) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1021 : ℤ) :=
  ⟨2, 0, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1022 (h0 : 0 < 1022) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1022 : ℤ) :=
  ⟨2, 1, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1023 (h0 : 0 < 1023) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1023 : ℤ) :=
  ⟨21, 0, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1024 (h0 : 0 < 1024) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1024 : ℤ) :=
  ⟨1, 6, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1025 (h0 : 0 < 1025) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1025 : ℤ) :=
  ⟨4, 7, (-3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1026 (h0 : 0 < 1026) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1026 : ℤ) :=
  ⟨3, 0, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1027 (h0 : 0 < 1027) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1027 : ℤ) :=
  ⟨1, 2, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1028 (h0 : 0 < 1028) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1028 : ℤ) :=
  ⟨8, 0, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1029 (h0 : 0 < 1029) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1029 : ℤ) :=
  ⟨5, 3, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1030 (h0 : 0 < 1030) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1030 : ℤ) :=
  ⟨1, 3, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1031 (h0 : 0 < 1031) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1031 : ℤ) :=
  ⟨10, 7, (-2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1032 (h0 : 0 < 1032) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1032 : ℤ) :=
  ⟨3, 6, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1033 (h0 : 0 < 1033) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1033 : ℤ) :=
  ⟨2, 3, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1034 (h0 : 0 < 1034) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1034 : ℤ) :=
  ⟨4, 1, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1035 (h0 : 0 < 1035) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1035 : ℤ) :=
  ⟨1, 4, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1036 (h0 : 0 < 1036) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1036 : ℤ) :=
  ⟨1, 6, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1037 (h0 : 0 < 1037) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1037 : ℤ) :=
  ⟨8, 1, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1038 (h0 : 0 < 1038) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1038 : ℤ) :=
  ⟨2, 4, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1039 (h0 : 0 < 1039) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1039 : ℤ) :=
  ⟨2, 6, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1040 (h0 : 0 < 1040) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1040 : ℤ) :=
  ⟨6, 3, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1041 (h0 : 0 < 1041) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1041 : ℤ) :=
  ⟨6, 3, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1042 (h0 : 0 < 1042) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1042 : ℤ) :=
  ⟨4, 2, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1043 (h0 : 0 < 1043) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1043 : ℤ) :=
  ⟨3, 4, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1044 (h0 : 0 < 1044) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1044 : ℤ) :=
  ⟨3, 6, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1045 (h0 : 0 < 1045) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1045 : ℤ) :=
  ⟨4, 3, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1046 (h0 : 0 < 1046) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1046 : ℤ) :=
  ⟨7, 5, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1047 (h0 : 0 < 1047) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1047 : ℤ) :=
  ⟨6, 7, (-3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1048 (h0 : 0 < 1048) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1048 : ℤ) :=
  ⟨5, 6, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1049 (h0 : 0 < 1049) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1049 : ℤ) :=
  ⟨7, 3, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1050 (h0 : 0 < 1050) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1050 : ℤ) :=
  ⟨4, 4, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
  · exact exists_963 h0
  · exact exists_964 h0
  · exact exists_965 h0
  · exact exists_966 h0
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
  · exact exists_970 h0
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
  · exact exists_988 h0
  · exact exists_989 h0
  · exact exists_990 h0
  · exact exists_991 h0
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
  · exact exists_995 h0
  · exact exists_996 h0
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
  · exact exists_1013 h0
  · exact exists_1014 h0
  · exact exists_1015 h0
  · exact exists_1016 h0
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0
  · exact exists_1020 h0
  · exact exists_1021 h0
  · exact exists_1022 h0
  · exact exists_1023 h0
  · exact exists_1024 h0
  · exact exists_1025 h0
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
  · exact exists_1030 h0
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
  · exact exists_1034 h0
  · exact exists_1035 h0
  · exact exists_1036 h0
  · exact exists_1037 h0
  · exact exists_1038 h0
  · exact exists_1039 h0
  · exact exists_1040 h0
  · exact exists_1041 h0
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
  · exact exists_1046 h0
  · exact exists_1047 h0
  · exact exists_1048 h0
  · exact exists_1049 h0
  · exact exists_1050 h0

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0
  exact block_1026_1050 n h1026 hN h0

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → 0 < n → ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

def H2 : Prop := ∀ n : ℕ, 1050 < n → 0 < n → ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
