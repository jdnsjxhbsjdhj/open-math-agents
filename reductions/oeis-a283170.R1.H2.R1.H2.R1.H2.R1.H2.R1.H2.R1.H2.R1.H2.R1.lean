import OMAReductions.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283170.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 (hc : ¬ (16 ∣ 901)) : ∃ a t b s : ℤ, 10 * (901 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (hc : ¬ (16 ∣ 902)) : ∃ a t b s : ℤ, 10 * (902 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-7 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (hc : ¬ (16 ∣ 903)) : ∃ a t b s : ℤ, 10 * (903 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-47 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 (hc : ¬ (16 ∣ 904)) : ∃ a t b s : ℤ, 10 * (904 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-8 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (hc : ¬ (16 ∣ 905)) : ∃ a t b s : ℤ, 10 * (905 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-6 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (hc : ¬ (16 ∣ 906)) : ∃ a t b s : ℤ, 10 * (906 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (hc : ¬ (16 ∣ 907)) : ∃ a t b s : ℤ, 10 * (907 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-6 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (hc : ¬ (16 ∣ 908)) : ∃ a t b s : ℤ, 10 * (908 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-58 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (hc : ¬ (16 ∣ 909)) : ∃ a t b s : ℤ, 10 * (909 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (hc : ¬ (16 ∣ 910)) : ∃ a t b s : ℤ, 10 * (910 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (hc : ¬ (16 ∣ 911)) : ∃ a t b s : ℤ, 10 * (911 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-4 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (hc : ¬ (16 ∣ 912)) : ∃ a t b s : ℤ, 10 * (912 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_913 (hc : ¬ (16 ∣ 913)) : ∃ a t b s : ℤ, 10 * (913 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-4 : ℤ), (48 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (hc : ¬ (16 ∣ 914)) : ∃ a t b s : ℤ, 10 * (914 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-7 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (hc : ¬ (16 ∣ 915)) : ∃ a t b s : ℤ, 10 * (915 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (hc : ¬ (16 ∣ 916)) : ∃ a t b s : ℤ, 10 * (916 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-8 : ℤ), (22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (hc : ¬ (16 ∣ 917)) : ∃ a t b s : ℤ, 10 * (917 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-6 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (hc : ¬ (16 ∣ 918)) : ∃ a t b s : ℤ, 10 * (918 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (hc : ¬ (16 ∣ 919)) : ∃ a t b s : ℤ, 10 * (919 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-7 : ℤ), (47 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (hc : ¬ (16 ∣ 920)) : ∃ a t b s : ℤ, 10 * (920 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-88 : ℤ), (-2 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (hc : ¬ (16 ∣ 921)) : ∃ a t b s : ℤ, 10 * (921 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-4 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (hc : ¬ (16 ∣ 922)) : ∃ a t b s : ℤ, 10 * (922 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-5 : ℤ), (45 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (hc : ¬ (16 ∣ 923)) : ∃ a t b s : ℤ, 10 * (923 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (hc : ¬ (16 ∣ 924)) : ∃ a t b s : ℤ, 10 * (924 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-62 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (hc : ¬ (16 ∣ 925)) : ∃ a t b s : ℤ, 10 * (925 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (0 : ℤ), (-40 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 (hc : ¬ (16 ∣ 926)) : ∃ a t b s : ℤ, 10 * (926 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-7 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (hc : ¬ (16 ∣ 927)) : ∃ a t b s : ℤ, 10 * (927 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (hc : ¬ (16 ∣ 928)) : ∃ a t b s : ℤ, 10 * (928 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_929 (hc : ¬ (16 ∣ 929)) : ∃ a t b s : ℤ, 10 * (929 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (hc : ¬ (16 ∣ 930)) : ∃ a t b s : ℤ, 10 * (930 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (hc : ¬ (16 ∣ 931)) : ∃ a t b s : ℤ, 10 * (931 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-6 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (hc : ¬ (16 ∣ 932)) : ∃ a t b s : ℤ, 10 * (932 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (0 : ℤ), (-70 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (hc : ¬ (16 ∣ 933)) : ∃ a t b s : ℤ, 10 * (933 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-48 : ℤ), (-7 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (hc : ¬ (16 ∣ 934)) : ∃ a t b s : ℤ, 10 * (934 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-67 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (hc : ¬ (16 ∣ 935)) : ∃ a t b s : ℤ, 10 * (935 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-6 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (hc : ¬ (16 ∣ 936)) : ∃ a t b s : ℤ, 10 * (936 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-8 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (hc : ¬ (16 ∣ 937)) : ∃ a t b s : ℤ, 10 * (937 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (hc : ¬ (16 ∣ 938)) : ∃ a t b s : ℤ, 10 * (938 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-5 : ℤ), (45 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (hc : ¬ (16 ∣ 939)) : ∃ a t b s : ℤ, 10 * (939 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-53 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 (hc : ¬ (16 ∣ 940)) : ∃ a t b s : ℤ, 10 * (940 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-62 : ℤ), (-2 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (hc : ¬ (16 ∣ 941)) : ∃ a t b s : ℤ, 10 * (941 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-6 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (hc : ¬ (16 ∣ 942)) : ∃ a t b s : ℤ, 10 * (942 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-7 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (hc : ¬ (16 ∣ 943)) : ∃ a t b s : ℤ, 10 * (943 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-6 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 (hc : ¬ (16 ∣ 944)) : ∃ a t b s : ℤ, 10 * (944 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_945 (hc : ¬ (16 ∣ 945)) : ∃ a t b s : ℤ, 10 * (945 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (-4 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (hc : ¬ (16 ∣ 946)) : ∃ a t b s : ℤ, 10 * (946 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-53 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (hc : ¬ (16 ∣ 947)) : ∃ a t b s : ℤ, 10 * (947 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-6 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 (hc : ¬ (16 ∣ 948)) : ∃ a t b s : ℤ, 10 * (948 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-58 : ℤ), (-4 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (hc : ¬ (16 ∣ 949)) : ∃ a t b s : ℤ, 10 * (949 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-52 : ℤ), (-7 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (hc : ¬ (16 ∣ 950)) : ∃ a t b s : ℤ, 10 * (950 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-7 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (hc : ¬ (16 ∣ 951)) : ∃ a t b s : ℤ, 10 * (951 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-47 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (hc : ¬ (16 ∣ 952)) : ∃ a t b s : ℤ, 10 * (952 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-68 : ℤ), (-2 : ℤ), (-28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (hc : ¬ (16 ∣ 953)) : ∃ a t b s : ℤ, 10 * (953 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-4 : ℤ), (-52 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (hc : ¬ (16 ∣ 954)) : ∃ a t b s : ℤ, 10 * (954 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (hc : ¬ (16 ∣ 955)) : ∃ a t b s : ℤ, 10 * (955 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (hc : ¬ (16 ∣ 956)) : ∃ a t b s : ℤ, 10 * (956 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-62 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (hc : ¬ (16 ∣ 957)) : ∃ a t b s : ℤ, 10 * (957 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-4 : ℤ), (-52 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 (hc : ¬ (16 ∣ 958)) : ∃ a t b s : ℤ, 10 * (958 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-47 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (hc : ¬ (16 ∣ 959)) : ∃ a t b s : ℤ, 10 * (959 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-6 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (hc : ¬ (16 ∣ 960)) : ∃ a t b s : ℤ, 10 * (960 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_961 (hc : ¬ (16 ∣ 961)) : ∃ a t b s : ℤ, 10 * (961 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-6 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (hc : ¬ (16 ∣ 962)) : ∃ a t b s : ℤ, 10 * (962 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-47 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (hc : ¬ (16 ∣ 963)) : ∃ a t b s : ℤ, 10 * (963 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-6 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (hc : ¬ (16 ∣ 964)) : ∃ a t b s : ℤ, 10 * (964 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-8 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (hc : ¬ (16 ∣ 965)) : ∃ a t b s : ℤ, 10 * (965 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-4 : ℤ), (48 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (hc : ¬ (16 ∣ 966)) : ∃ a t b s : ℤ, 10 * (966 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-7 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (hc : ¬ (16 ∣ 967)) : ∃ a t b s : ℤ, 10 * (967 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-6 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (hc : ¬ (16 ∣ 968)) : ∃ a t b s : ℤ, 10 * (968 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-72 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (hc : ¬ (16 ∣ 969)) : ∃ a t b s : ℤ, 10 * (969 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-53 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 (hc : ¬ (16 ∣ 970)) : ∃ a t b s : ℤ, 10 * (970 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-7 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (hc : ¬ (16 ∣ 971)) : ∃ a t b s : ℤ, 10 * (971 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (hc : ¬ (16 ∣ 972)) : ∃ a t b s : ℤ, 10 * (972 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-62 : ℤ), (-6 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (hc : ¬ (16 ∣ 973)) : ∃ a t b s : ℤ, 10 * (973 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-6 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (hc : ¬ (16 ∣ 974)) : ∃ a t b s : ℤ, 10 * (974 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (hc : ¬ (16 ∣ 975)) : ∃ a t b s : ℤ, 10 * (975 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-7 : ℤ), (57 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 (hc : ¬ (16 ∣ 976)) : ∃ a t b s : ℤ, 10 * (976 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_977 (hc : ¬ (16 ∣ 977)) : ∃ a t b s : ℤ, 10 * (977 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (hc : ¬ (16 ∣ 978)) : ∃ a t b s : ℤ, 10 * (978 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-7 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (hc : ¬ (16 ∣ 979)) : ∃ a t b s : ℤ, 10 * (979 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-6 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 (hc : ¬ (16 ∣ 980)) : ∃ a t b s : ℤ, 10 * (980 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-82 : ℤ), (-6 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (hc : ¬ (16 ∣ 981)) : ∃ a t b s : ℤ, 10 * (981 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-47 : ℤ), (-4 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (hc : ¬ (16 ∣ 982)) : ∃ a t b s : ℤ, 10 * (982 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-57 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (hc : ¬ (16 ∣ 983)) : ∃ a t b s : ℤ, 10 * (983 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-6 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (hc : ¬ (16 ∣ 984)) : ∃ a t b s : ℤ, 10 * (984 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-92 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (hc : ¬ (16 ∣ 985)) : ∃ a t b s : ℤ, 10 * (985 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (hc : ¬ (16 ∣ 986)) : ∃ a t b s : ℤ, 10 * (986 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-7 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (hc : ¬ (16 ∣ 987)) : ∃ a t b s : ℤ, 10 * (987 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (-2 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 (hc : ¬ (16 ∣ 988)) : ∃ a t b s : ℤ, 10 * (988 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-78 : ℤ), (0 : ℤ), (-50 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (hc : ¬ (16 ∣ 989)) : ∃ a t b s : ℤ, 10 * (989 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-57 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (hc : ¬ (16 ∣ 990)) : ∃ a t b s : ℤ, 10 * (990 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-57 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (hc : ¬ (16 ∣ 991)) : ∃ a t b s : ℤ, 10 * (991 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-6 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (hc : ¬ (16 ∣ 992)) : ∃ a t b s : ℤ, 10 * (992 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_993 (hc : ¬ (16 ∣ 993)) : ∃ a t b s : ℤ, 10 * (993 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-52 : ℤ), (-7 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (hc : ¬ (16 ∣ 994)) : ∃ a t b s : ℤ, 10 * (994 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-5 : ℤ), (45 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (hc : ¬ (16 ∣ 995)) : ∃ a t b s : ℤ, 10 * (995 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-53 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (hc : ¬ (16 ∣ 996)) : ∃ a t b s : ℤ, 10 * (996 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-8 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (hc : ¬ (16 ∣ 997)) : ∃ a t b s : ℤ, 10 * (997 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-6 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (hc : ¬ (16 ∣ 998)) : ∃ a t b s : ℤ, 10 * (998 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-7 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (hc : ¬ (16 ∣ 999)) : ∃ a t b s : ℤ, 10 * (999 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-2 : ℤ), (-58 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (hc : ¬ (16 ∣ 1000)) : ∃ a t b s : ℤ, 10 * (1000 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (hc : ¬ (16 ∣ 1001)) : ∃ a t b s : ℤ, 10 * (1001 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (hc : ¬ (16 ∣ 1002)) : ∃ a t b s : ℤ, 10 * (1002 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (hc : ¬ (16 ∣ 1003)) : ∃ a t b s : ℤ, 10 * (1003 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (hc : ¬ (16 ∣ 1004)) : ∃ a t b s : ℤ, 10 * (1004 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-82 : ℤ), (-4 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (hc : ¬ (16 ∣ 1005)) : ∃ a t b s : ℤ, 10 * (1005 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (hc : ¬ (16 ∣ 1006)) : ∃ a t b s : ℤ, 10 * (1006 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-7 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (hc : ¬ (16 ∣ 1007)) : ∃ a t b s : ℤ, 10 * (1007 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-47 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (hc : ¬ (16 ∣ 1008)) : ∃ a t b s : ℤ, 10 * (1008 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_1009 (hc : ¬ (16 ∣ 1009)) : ∃ a t b s : ℤ, 10 * (1009 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (hc : ¬ (16 ∣ 1010)) : ∃ a t b s : ℤ, 10 * (1010 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (hc : ¬ (16 ∣ 1011)) : ∃ a t b s : ℤ, 10 * (1011 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (hc : ¬ (16 ∣ 1012)) : ∃ a t b s : ℤ, 10 * (1012 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (hc : ¬ (16 ∣ 1013)) : ∃ a t b s : ℤ, 10 * (1013 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hc : ¬ (16 ∣ 1014)) : ∃ a t b s : ℤ, 10 * (1014 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-47 : ℤ), (-1 : ℤ), (-37 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (hc : ¬ (16 ∣ 1015)) : ∃ a t b s : ℤ, 10 * (1015 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (hc : ¬ (16 ∣ 1016)) : ∃ a t b s : ℤ, 10 * (1016 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (-2 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (hc : ¬ (16 ∣ 1017)) : ∃ a t b s : ℤ, 10 * (1017 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-6 : ℤ), (48 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (hc : ¬ (16 ∣ 1018)) : ∃ a t b s : ℤ, 10 * (1018 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (hc : ¬ (16 ∣ 1019)) : ∃ a t b s : ℤ, 10 * (1019 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hc : ¬ (16 ∣ 1020)) : ∃ a t b s : ℤ, 10 * (1020 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (hc : ¬ (16 ∣ 1021)) : ∃ a t b s : ℤ, 10 * (1021 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-47 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hc : ¬ (16 ∣ 1022)) : ∃ a t b s : ℤ, 10 * (1022 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-7 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (hc : ¬ (16 ∣ 1023)) : ∃ a t b s : ℤ, 10 * (1023 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (hc : ¬ (16 ∣ 1024)) : ∃ a t b s : ℤ, 10 * (1024 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_1025 (hc : ¬ (16 ∣ 1025)) : ∃ a t b s : ℤ, 10 * (1025 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (hc : ¬ (16 ∣ 1026)) : ∃ a t b s : ℤ, 10 * (1026 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (hc : ¬ (16 ∣ 1027)) : ∃ a t b s : ℤ, 10 * (1027 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-53 : ℤ), (0 : ℤ), (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (hc : ¬ (16 ∣ 1028)) : ∃ a t b s : ℤ, 10 * (1028 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-8 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (hc : ¬ (16 ∣ 1029)) : ∃ a t b s : ℤ, 10 * (1029 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (hc : ¬ (16 ∣ 1030)) : ∃ a t b s : ℤ, 10 * (1030 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-5 : ℤ), (45 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (hc : ¬ (16 ∣ 1031)) : ∃ a t b s : ℤ, 10 * (1031 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-78 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hc : ¬ (16 ∣ 1032)) : ∃ a t b s : ℤ, 10 * (1032 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (hc : ¬ (16 ∣ 1033)) : ∃ a t b s : ℤ, 10 * (1033 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-6 : ℤ), (48 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hc : ¬ (16 ∣ 1034)) : ∃ a t b s : ℤ, 10 * (1034 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (hc : ¬ (16 ∣ 1035)) : ∃ a t b s : ℤ, 10 * (1035 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (hc : ¬ (16 ∣ 1036)) : ∃ a t b s : ℤ, 10 * (1036 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (hc : ¬ (16 ∣ 1037)) : ∃ a t b s : ℤ, 10 * (1037 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (0 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (hc : ¬ (16 ∣ 1038)) : ∃ a t b s : ℤ, 10 * (1038 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (hc : ¬ (16 ∣ 1039)) : ∃ a t b s : ℤ, 10 * (1039 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hc : ¬ (16 ∣ 1040)) : ∃ a t b s : ℤ, 10 * (1040 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_1041 (hc : ¬ (16 ∣ 1041)) : ∃ a t b s : ℤ, 10 * (1041 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-20 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (hc : ¬ (16 ∣ 1042)) : ∃ a t b s : ℤ, 10 * (1042 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (hc : ¬ (16 ∣ 1043)) : ∃ a t b s : ℤ, 10 * (1043 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (-4 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (hc : ¬ (16 ∣ 1044)) : ∃ a t b s : ℤ, 10 * (1044 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (hc : ¬ (16 ∣ 1045)) : ∃ a t b s : ℤ, 10 * (1045 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-20 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (hc : ¬ (16 ∣ 1046)) : ∃ a t b s : ℤ, 10 * (1046 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-57 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (hc : ¬ (16 ∣ 1047)) : ∃ a t b s : ℤ, 10 * (1047 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (hc : ¬ (16 ∣ 1048)) : ∃ a t b s : ℤ, 10 * (1048 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-20 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (hc : ¬ (16 ∣ 1049)) : ∃ a t b s : ℤ, 10 * (1049 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-20 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hc : ¬ (16 ∣ 1050)) : ∃ a t b s : ℤ, 10 * (1050 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-10 : ℤ), (-10 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

def H2 : Prop := ∀ n : ℕ, 1050 < n → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
