import OMAReductions.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230107.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a230107

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_901 (h3 : 300 < 901) (hr : 901 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 901) :
    ∃ m : ℕ, 0 < m ∧ m < 901 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 901 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_902 (h3 : 300 < 902) (hr : 902 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 902) :
    ∃ m : ℕ, 0 < m ∧ m < 902 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 902 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_903 (h3 : 300 < 903) (hr : 903 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 903) :
    ∃ m : ℕ, 0 < m ∧ m < 903 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 903 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_904 (h3 : 300 < 904) (hr : 904 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 904) :
    ∃ m : ℕ, 0 < m ∧ m < 904 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 904 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_905 (h3 : 300 < 905) (hr : 905 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 905) :
    ∃ m : ℕ, 0 < m ∧ m < 905 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 905 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_906 (h3 : 300 < 906) (hr : 906 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 906) :
    ∃ m : ℕ, 0 < m ∧ m < 906 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 906 = step^[j] m :=
  absurd (show step 885 = 906 by decide) (hs 885)
private theorem exists_907 (h3 : 300 < 907) (hr : 907 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 907) :
    ∃ m : ℕ, 0 < m ∧ m < 907 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 907 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_908 (h3 : 300 < 908) (hr : 908 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 908) :
    ∃ m : ℕ, 0 < m ∧ m < 908 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 908 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_909 (h3 : 300 < 909) (hr : 909 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 909) :
    ∃ m : ℕ, 0 < m ∧ m < 909 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 909 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_910 (h3 : 300 < 910) (hr : 910 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 910) :
    ∃ m : ℕ, 0 < m ∧ m < 910 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 910 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_911 (h3 : 300 < 911) (hr : 911 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 911) :
    ∃ m : ℕ, 0 < m ∧ m < 911 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 911 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_912 (h3 : 300 < 912) (hr : 912 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 912) :
    ∃ m : ℕ, 0 < m ∧ m < 912 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 912 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_913 (h3 : 300 < 913) (hr : 913 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 913) :
    ∃ m : ℕ, 0 < m ∧ m < 913 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 913 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_914 (h3 : 300 < 914) (hr : 914 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 914) :
    ∃ m : ℕ, 0 < m ∧ m < 914 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 914 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_915 (h3 : 300 < 915) (hr : 915 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 915) :
    ∃ m : ℕ, 0 < m ∧ m < 915 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 915 = step^[j] m :=
  absurd (show step 894 = 915 by decide) (hs 894)
private theorem exists_916 (h3 : 300 < 916) (hr : 916 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 916) :
    ∃ m : ℕ, 0 < m ∧ m < 916 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 916 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_917 (h3 : 300 < 917) (hr : 917 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 917) :
    ∃ m : ℕ, 0 < m ∧ m < 917 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 917 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_918 (h3 : 300 < 918) (hr : 918 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 918) :
    ∃ m : ℕ, 0 < m ∧ m < 918 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 918 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_919 (h3 : 300 < 919) (hr : 919 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 919) :
    ∃ m : ℕ, 0 < m ∧ m < 919 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 919 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_920 (h3 : 300 < 920) (hr : 920 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 920) :
    ∃ m : ℕ, 0 < m ∧ m < 920 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 920 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_921 (h3 : 300 < 921) (hr : 921 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 921) :
    ∃ m : ℕ, 0 < m ∧ m < 921 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 921 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_922 (h3 : 300 < 922) (hr : 922 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 922) :
    ∃ m : ℕ, 0 < m ∧ m < 922 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 922 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_923 (h3 : 300 < 923) (hr : 923 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 923) :
    ∃ m : ℕ, 0 < m ∧ m < 923 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 923 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_924 (h3 : 300 < 924) (hr : 924 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 924) :
    ∃ m : ℕ, 0 < m ∧ m < 924 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 924 = step^[j] m :=
  absurd (show step 912 = 924 by decide) (hs 912)
private theorem exists_925 (h3 : 300 < 925) (hr : 925 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 925) :
    ∃ m : ℕ, 0 < m ∧ m < 925 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 925 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_926 (h3 : 300 < 926) (hr : 926 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 926) :
    ∃ m : ℕ, 0 < m ∧ m < 926 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 926 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_927 (h3 : 300 < 927) (hr : 927 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 927) :
    ∃ m : ℕ, 0 < m ∧ m < 927 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 927 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_928 (h3 : 300 < 928) (hr : 928 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 928) :
    ∃ m : ℕ, 0 < m ∧ m < 928 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 928 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_929 (h3 : 300 < 929) (hr : 929 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 929) :
    ∃ m : ℕ, 0 < m ∧ m < 929 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 929 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_930 (h3 : 300 < 930) (hr : 930 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 930) :
    ∃ m : ℕ, 0 < m ∧ m < 930 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 930 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_931 (h3 : 300 < 931) (hr : 931 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 931) :
    ∃ m : ℕ, 0 < m ∧ m < 931 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 931 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_932 (h3 : 300 < 932) (hr : 932 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 932) :
    ∃ m : ℕ, 0 < m ∧ m < 932 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 932 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_933 (h3 : 300 < 933) (hr : 933 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 933) :
    ∃ m : ℕ, 0 < m ∧ m < 933 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 933 = step^[j] m :=
  absurd (show step 921 = 933 by decide) (hs 921)
private theorem exists_934 (h3 : 300 < 934) (hr : 934 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 934) :
    ∃ m : ℕ, 0 < m ∧ m < 934 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 934 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_935 (h3 : 300 < 935) (hr : 935 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 935) :
    ∃ m : ℕ, 0 < m ∧ m < 935 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 935 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_936 (h3 : 300 < 936) (hr : 936 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 936) :
    ∃ m : ℕ, 0 < m ∧ m < 936 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 936 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_937 (h3 : 300 < 937) (hr : 937 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 937) :
    ∃ m : ℕ, 0 < m ∧ m < 937 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 937 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_938 (h3 : 300 < 938) (hr : 938 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 938) :
    ∃ m : ℕ, 0 < m ∧ m < 938 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 938 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_939 (h3 : 300 < 939) (hr : 939 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 939) :
    ∃ m : ℕ, 0 < m ∧ m < 939 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 939 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_940 (h3 : 300 < 940) (hr : 940 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 940) :
    ∃ m : ℕ, 0 < m ∧ m < 940 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 940 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_941 (h3 : 300 < 941) (hr : 941 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 941) :
    ∃ m : ℕ, 0 < m ∧ m < 941 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 941 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_942 (h3 : 300 < 942) (hr : 942 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 942) :
    ∃ m : ℕ, 0 < m ∧ m < 942 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 942 = step^[j] m :=
  absurd (show step 930 = 942 by decide) (hs 930)
private theorem exists_943 (h3 : 300 < 943) (hr : 943 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 943) :
    ∃ m : ℕ, 0 < m ∧ m < 943 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 943 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_944 (h3 : 300 < 944) (hr : 944 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 944) :
    ∃ m : ℕ, 0 < m ∧ m < 944 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 944 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_945 (h3 : 300 < 945) (hr : 945 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 945) :
    ∃ m : ℕ, 0 < m ∧ m < 945 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 945 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_946 (h3 : 300 < 946) (hr : 946 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 946) :
    ∃ m : ℕ, 0 < m ∧ m < 946 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 946 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_947 (h3 : 300 < 947) (hr : 947 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 947) :
    ∃ m : ℕ, 0 < m ∧ m < 947 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 947 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_948 (h3 : 300 < 948) (hr : 948 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 948) :
    ∃ m : ℕ, 0 < m ∧ m < 948 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 948 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_949 (h3 : 300 < 949) (hr : 949 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 949) :
    ∃ m : ℕ, 0 < m ∧ m < 949 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 949 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_950 (h3 : 300 < 950) (hr : 950 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 950) :
    ∃ m : ℕ, 0 < m ∧ m < 950 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 950 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_951 (h3 : 300 < 951) (hr : 951 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 951) :
    ∃ m : ℕ, 0 < m ∧ m < 951 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 951 = step^[j] m :=
  by
  refine ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, 4, 83, ?_⟩
  exact ((by decide : step^[4] 951 = 1014)).trans ((step_trans (step_trans (step_trans (by decide : step^[15] 3 = 114) (by decide : step^[15] 114 = 237)) (step_trans (by decide : step^[15] 237 = 420) (by decide : step^[15] 420 = 624))) (step_trans (by decide : step^[15] 624 = 870) (by decide : step^[8] 870 = 1014)))).symm
private theorem exists_952 (h3 : 300 < 952) (hr : 952 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 952) :
    ∃ m : ℕ, 0 < m ∧ m < 952 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 952 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_953 (h3 : 300 < 953) (hr : 953 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 953) :
    ∃ m : ℕ, 0 < m ∧ m < 953 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 953 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_954 (h3 : 300 < 954) (hr : 954 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 954) :
    ∃ m : ℕ, 0 < m ∧ m < 954 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 954 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_955 (h3 : 300 < 955) (hr : 955 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 955) :
    ∃ m : ℕ, 0 < m ∧ m < 955 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 955 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_956 (h3 : 300 < 956) (hr : 956 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 956) :
    ∃ m : ℕ, 0 < m ∧ m < 956 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 956 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_957 (h3 : 300 < 957) (hr : 957 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 957) :
    ∃ m : ℕ, 0 < m ∧ m < 957 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 957 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_958 (h3 : 300 < 958) (hr : 958 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 958) :
    ∃ m : ℕ, 0 < m ∧ m < 958 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 958 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_959 (h3 : 300 < 959) (hr : 959 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 959) :
    ∃ m : ℕ, 0 < m ∧ m < 959 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 959 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_960 (h3 : 300 < 960) (hr : 960 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 960) :
    ∃ m : ℕ, 0 < m ∧ m < 960 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 960 = step^[j] m :=
  absurd (show step 939 = 960 by decide) (hs 939)
private theorem exists_961 (h3 : 300 < 961) (hr : 961 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 961) :
    ∃ m : ℕ, 0 < m ∧ m < 961 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 961 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_962 (h3 : 300 < 962) (hr : 962 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 962) :
    ∃ m : ℕ, 0 < m ∧ m < 962 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 962 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_963 (h3 : 300 < 963) (hr : 963 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 963) :
    ∃ m : ℕ, 0 < m ∧ m < 963 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 963 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_964 (h3 : 300 < 964) (hr : 964 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 964) :
    ∃ m : ℕ, 0 < m ∧ m < 964 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 964 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_965 (h3 : 300 < 965) (hr : 965 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 965) :
    ∃ m : ℕ, 0 < m ∧ m < 965 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 965 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_966 (h3 : 300 < 966) (hr : 966 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 966) :
    ∃ m : ℕ, 0 < m ∧ m < 966 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 966 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_967 (h3 : 300 < 967) (hr : 967 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 967) :
    ∃ m : ℕ, 0 < m ∧ m < 967 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 967 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_968 (h3 : 300 < 968) (hr : 968 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 968) :
    ∃ m : ℕ, 0 < m ∧ m < 968 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 968 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_969 (h3 : 300 < 969) (hr : 969 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 969) :
    ∃ m : ℕ, 0 < m ∧ m < 969 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 969 = step^[j] m :=
  absurd (show step 948 = 969 by decide) (hs 948)
private theorem exists_970 (h3 : 300 < 970) (hr : 970 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 970) :
    ∃ m : ℕ, 0 < m ∧ m < 970 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 970 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_971 (h3 : 300 < 971) (hr : 971 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 971) :
    ∃ m : ℕ, 0 < m ∧ m < 971 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 971 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_972 (h3 : 300 < 972) (hr : 972 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 972) :
    ∃ m : ℕ, 0 < m ∧ m < 972 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 972 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_973 (h3 : 300 < 973) (hr : 973 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 973) :
    ∃ m : ℕ, 0 < m ∧ m < 973 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 973 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_974 (h3 : 300 < 974) (hr : 974 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 974) :
    ∃ m : ℕ, 0 < m ∧ m < 974 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 974 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_975 (h3 : 300 < 975) (hr : 975 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 975) :
    ∃ m : ℕ, 0 < m ∧ m < 975 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 975 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_976 (h3 : 300 < 976) (hr : 976 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 976) :
    ∃ m : ℕ, 0 < m ∧ m < 976 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 976 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_977 (h3 : 300 < 977) (hr : 977 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 977) :
    ∃ m : ℕ, 0 < m ∧ m < 977 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 977 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_978 (h3 : 300 < 978) (hr : 978 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 978) :
    ∃ m : ℕ, 0 < m ∧ m < 978 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 978 = step^[j] m :=
  absurd (show step 957 = 978 by decide) (hs 957)
private theorem exists_979 (h3 : 300 < 979) (hr : 979 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 979) :
    ∃ m : ℕ, 0 < m ∧ m < 979 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 979 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_980 (h3 : 300 < 980) (hr : 980 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 980) :
    ∃ m : ℕ, 0 < m ∧ m < 980 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 980 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_981 (h3 : 300 < 981) (hr : 981 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 981) :
    ∃ m : ℕ, 0 < m ∧ m < 981 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 981 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_982 (h3 : 300 < 982) (hr : 982 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 982) :
    ∃ m : ℕ, 0 < m ∧ m < 982 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 982 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_983 (h3 : 300 < 983) (hr : 983 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 983) :
    ∃ m : ℕ, 0 < m ∧ m < 983 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 983 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_984 (h3 : 300 < 984) (hr : 984 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 984) :
    ∃ m : ℕ, 0 < m ∧ m < 984 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 984 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_985 (h3 : 300 < 985) (hr : 985 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 985) :
    ∃ m : ℕ, 0 < m ∧ m < 985 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 985 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_986 (h3 : 300 < 986) (hr : 986 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 986) :
    ∃ m : ℕ, 0 < m ∧ m < 986 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 986 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_987 (h3 : 300 < 987) (hr : 987 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 987) :
    ∃ m : ℕ, 0 < m ∧ m < 987 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 987 = step^[j] m :=
  absurd (show step 966 = 987 by decide) (hs 966)
private theorem exists_988 (h3 : 300 < 988) (hr : 988 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 988) :
    ∃ m : ℕ, 0 < m ∧ m < 988 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 988 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_989 (h3 : 300 < 989) (hr : 989 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 989) :
    ∃ m : ℕ, 0 < m ∧ m < 989 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 989 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_990 (h3 : 300 < 990) (hr : 990 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 990) :
    ∃ m : ℕ, 0 < m ∧ m < 990 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 990 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_991 (h3 : 300 < 991) (hr : 991 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 991) :
    ∃ m : ℕ, 0 < m ∧ m < 991 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 991 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_992 (h3 : 300 < 992) (hr : 992 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 992) :
    ∃ m : ℕ, 0 < m ∧ m < 992 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 992 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_993 (h3 : 300 < 993) (hr : 993 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 993) :
    ∃ m : ℕ, 0 < m ∧ m < 993 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 993 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_994 (h3 : 300 < 994) (hr : 994 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 994) :
    ∃ m : ℕ, 0 < m ∧ m < 994 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 994 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_995 (h3 : 300 < 995) (hr : 995 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 995) :
    ∃ m : ℕ, 0 < m ∧ m < 995 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 995 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_996 (h3 : 300 < 996) (hr : 996 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 996) :
    ∃ m : ℕ, 0 < m ∧ m < 996 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 996 = step^[j] m :=
  absurd (show step 975 = 996 by decide) (hs 975)
private theorem exists_997 (h3 : 300 < 997) (hr : 997 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 997) :
    ∃ m : ℕ, 0 < m ∧ m < 997 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 997 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_998 (h3 : 300 < 998) (hr : 998 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 998) :
    ∃ m : ℕ, 0 < m ∧ m < 998 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 998 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_999 (h3 : 300 < 999) (hr : 999 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 999) :
    ∃ m : ℕ, 0 < m ∧ m < 999 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 999 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1000 (h3 : 300 < 1000) (hr : 1000 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1000) :
    ∃ m : ℕ, 0 < m ∧ m < 1000 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1000 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1001 (h3 : 300 < 1001) (hr : 1001 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1001) :
    ∃ m : ℕ, 0 < m ∧ m < 1001 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1001 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1002 (h3 : 300 < 1002) (hr : 1002 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1002) :
    ∃ m : ℕ, 0 < m ∧ m < 1002 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1002 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1003 (h3 : 300 < 1003) (hr : 1003 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1003) :
    ∃ m : ℕ, 0 < m ∧ m < 1003 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1003 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1004 (h3 : 300 < 1004) (hr : 1004 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1004) :
    ∃ m : ℕ, 0 < m ∧ m < 1004 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1004 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1005 (h3 : 300 < 1005) (hr : 1005 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1005) :
    ∃ m : ℕ, 0 < m ∧ m < 1005 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1005 = step^[j] m :=
  absurd (show step 984 = 1005 by decide) (hs 984)
private theorem exists_1006 (h3 : 300 < 1006) (hr : 1006 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1006) :
    ∃ m : ℕ, 0 < m ∧ m < 1006 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1006 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1007 (h3 : 300 < 1007) (hr : 1007 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1007) :
    ∃ m : ℕ, 0 < m ∧ m < 1007 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1007 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1008 (h3 : 300 < 1008) (hr : 1008 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1008) :
    ∃ m : ℕ, 0 < m ∧ m < 1008 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1008 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1009 (h3 : 300 < 1009) (hr : 1009 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1009) :
    ∃ m : ℕ, 0 < m ∧ m < 1009 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1009 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1010 (h3 : 300 < 1010) (hr : 1010 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1010) :
    ∃ m : ℕ, 0 < m ∧ m < 1010 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1010 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1011 (h3 : 300 < 1011) (hr : 1011 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1011) :
    ∃ m : ℕ, 0 < m ∧ m < 1011 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1011 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1012 (h3 : 300 < 1012) (hr : 1012 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1012) :
    ∃ m : ℕ, 0 < m ∧ m < 1012 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1012 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1013 (h3 : 300 < 1013) (hr : 1013 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1013) :
    ∃ m : ℕ, 0 < m ∧ m < 1013 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1013 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1014 (h3 : 300 < 1014) (hr : 1014 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1014) :
    ∃ m : ℕ, 0 < m ∧ m < 1014 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1014 = step^[j] m :=
  absurd (show step 993 = 1014 by decide) (hs 993)
private theorem exists_1015 (h3 : 300 < 1015) (hr : 1015 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1015) :
    ∃ m : ℕ, 0 < m ∧ m < 1015 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1015 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1016 (h3 : 300 < 1016) (hr : 1016 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1016) :
    ∃ m : ℕ, 0 < m ∧ m < 1016 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1016 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1017 (h3 : 300 < 1017) (hr : 1017 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1017) :
    ∃ m : ℕ, 0 < m ∧ m < 1017 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1017 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1018 (h3 : 300 < 1018) (hr : 1018 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1018) :
    ∃ m : ℕ, 0 < m ∧ m < 1018 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1018 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1019 (h3 : 300 < 1019) (hr : 1019 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1019) :
    ∃ m : ℕ, 0 < m ∧ m < 1019 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1019 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1020 (h3 : 300 < 1020) (hr : 1020 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1020) :
    ∃ m : ℕ, 0 < m ∧ m < 1020 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1020 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1021 (h3 : 300 < 1021) (hr : 1021 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1021) :
    ∃ m : ℕ, 0 < m ∧ m < 1021 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1021 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1022 (h3 : 300 < 1022) (hr : 1022 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1022) :
    ∃ m : ℕ, 0 < m ∧ m < 1022 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1022 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1023 (h3 : 300 < 1023) (hr : 1023 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1023) :
    ∃ m : ℕ, 0 < m ∧ m < 1023 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1023 = step^[j] m :=
  absurd (show step 1020 = 1023 by decide) (hs 1020)
private theorem exists_1024 (h3 : 300 < 1024) (hr : 1024 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1024) :
    ∃ m : ℕ, 0 < m ∧ m < 1024 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1024 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1025 (h3 : 300 < 1025) (hr : 1025 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1025) :
    ∃ m : ℕ, 0 < m ∧ m < 1025 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1025 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1026 (h3 : 300 < 1026) (hr : 1026 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1026) :
    ∃ m : ℕ, 0 < m ∧ m < 1026 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1026 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1027 (h3 : 300 < 1027) (hr : 1027 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1027) :
    ∃ m : ℕ, 0 < m ∧ m < 1027 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1027 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1028 (h3 : 300 < 1028) (hr : 1028 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1028) :
    ∃ m : ℕ, 0 < m ∧ m < 1028 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1028 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1029 (h3 : 300 < 1029) (hr : 1029 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1029) :
    ∃ m : ℕ, 0 < m ∧ m < 1029 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1029 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1030 (h3 : 300 < 1030) (hr : 1030 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1030) :
    ∃ m : ℕ, 0 < m ∧ m < 1030 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1030 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1031 (h3 : 300 < 1031) (hr : 1031 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1031) :
    ∃ m : ℕ, 0 < m ∧ m < 1031 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1031 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1032 (h3 : 300 < 1032) (hr : 1032 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1032) :
    ∃ m : ℕ, 0 < m ∧ m < 1032 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1032 = step^[j] m :=
  by
  refine ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, 7, 94, ?_⟩
  exact ((by decide : step^[7] 1032 = 1110)).trans ((step_trans (step_trans (step_trans (by decide : step^[15] 3 = 114) (by decide : step^[15] 114 = 237)) (step_trans (by decide : step^[15] 237 = 420) (by decide : step^[15] 420 = 624))) (step_trans (step_trans (by decide : step^[15] 624 = 870) (by decide : step^[15] 870 = 1074)) (by decide : step^[4] 1074 = 1110)))).symm
private theorem exists_1033 (h3 : 300 < 1033) (hr : 1033 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1033) :
    ∃ m : ℕ, 0 < m ∧ m < 1033 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1033 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1034 (h3 : 300 < 1034) (hr : 1034 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1034) :
    ∃ m : ℕ, 0 < m ∧ m < 1034 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1034 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1035 (h3 : 300 < 1035) (hr : 1035 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1035) :
    ∃ m : ℕ, 0 < m ∧ m < 1035 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1035 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1036 (h3 : 300 < 1036) (hr : 1036 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1036) :
    ∃ m : ℕ, 0 < m ∧ m < 1036 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1036 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1037 (h3 : 300 < 1037) (hr : 1037 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1037) :
    ∃ m : ℕ, 0 < m ∧ m < 1037 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1037 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1038 (h3 : 300 < 1038) (hr : 1038 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1038) :
    ∃ m : ℕ, 0 < m ∧ m < 1038 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1038 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1039 (h3 : 300 < 1039) (hr : 1039 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1039) :
    ∃ m : ℕ, 0 < m ∧ m < 1039 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1039 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1040 (h3 : 300 < 1040) (hr : 1040 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1040) :
    ∃ m : ℕ, 0 < m ∧ m < 1040 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1040 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1041 (h3 : 300 < 1041) (hr : 1041 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1041) :
    ∃ m : ℕ, 0 < m ∧ m < 1041 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1041 = step^[j] m :=
  absurd (show step 1029 = 1041 by decide) (hs 1029)
private theorem exists_1042 (h3 : 300 < 1042) (hr : 1042 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1042) :
    ∃ m : ℕ, 0 < m ∧ m < 1042 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1042 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1043 (h3 : 300 < 1043) (hr : 1043 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1043) :
    ∃ m : ℕ, 0 < m ∧ m < 1043 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1043 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1044 (h3 : 300 < 1044) (hr : 1044 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1044) :
    ∃ m : ℕ, 0 < m ∧ m < 1044 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1044 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1045 (h3 : 300 < 1045) (hr : 1045 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1045) :
    ∃ m : ℕ, 0 < m ∧ m < 1045 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1045 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1046 (h3 : 300 < 1046) (hr : 1046 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1046) :
    ∃ m : ℕ, 0 < m ∧ m < 1046 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1046 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1047 (h3 : 300 < 1047) (hr : 1047 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1047) :
    ∃ m : ℕ, 0 < m ∧ m < 1047 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1047 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1048 (h3 : 300 < 1048) (hr : 1048 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1048) :
    ∃ m : ℕ, 0 < m ∧ m < 1048 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1048 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1049 (h3 : 300 < 1049) (hr : 1049 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1049) :
    ∃ m : ℕ, 0 < m ∧ m < 1049 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1049 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1050 (h3 : 300 < 1050) (hr : 1050 % 9 = 6) (hs : ∀ y : ℕ, step y ≠ 1050) :
    ∃ m : ℕ, 0 < m ∧ m < 1050 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1050 = step^[j] m :=
  absurd (show step 1038 = 1050 by decide) (hs 1038)

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_901 (by omega) h0 h1
  · exact exists_902 (by omega) h0 h1
  · exact exists_903 (by omega) h0 h1
  · exact exists_904 (by omega) h0 h1
  · exact exists_905 (by omega) h0 h1
  · exact exists_906 (by omega) h0 h1
  · exact exists_907 (by omega) h0 h1
  · exact exists_908 (by omega) h0 h1
  · exact exists_909 (by omega) h0 h1
  · exact exists_910 (by omega) h0 h1
  · exact exists_911 (by omega) h0 h1
  · exact exists_912 (by omega) h0 h1
  · exact exists_913 (by omega) h0 h1
  · exact exists_914 (by omega) h0 h1
  · exact exists_915 (by omega) h0 h1
  · exact exists_916 (by omega) h0 h1
  · exact exists_917 (by omega) h0 h1
  · exact exists_918 (by omega) h0 h1
  · exact exists_919 (by omega) h0 h1
  · exact exists_920 (by omega) h0 h1
  · exact exists_921 (by omega) h0 h1
  · exact exists_922 (by omega) h0 h1
  · exact exists_923 (by omega) h0 h1
  · exact exists_924 (by omega) h0 h1
  · exact exists_925 (by omega) h0 h1
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_926 (by omega) h0 h1
  · exact exists_927 (by omega) h0 h1
  · exact exists_928 (by omega) h0 h1
  · exact exists_929 (by omega) h0 h1
  · exact exists_930 (by omega) h0 h1
  · exact exists_931 (by omega) h0 h1
  · exact exists_932 (by omega) h0 h1
  · exact exists_933 (by omega) h0 h1
  · exact exists_934 (by omega) h0 h1
  · exact exists_935 (by omega) h0 h1
  · exact exists_936 (by omega) h0 h1
  · exact exists_937 (by omega) h0 h1
  · exact exists_938 (by omega) h0 h1
  · exact exists_939 (by omega) h0 h1
  · exact exists_940 (by omega) h0 h1
  · exact exists_941 (by omega) h0 h1
  · exact exists_942 (by omega) h0 h1
  · exact exists_943 (by omega) h0 h1
  · exact exists_944 (by omega) h0 h1
  · exact exists_945 (by omega) h0 h1
  · exact exists_946 (by omega) h0 h1
  · exact exists_947 (by omega) h0 h1
  · exact exists_948 (by omega) h0 h1
  · exact exists_949 (by omega) h0 h1
  · exact exists_950 (by omega) h0 h1
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_951 (by omega) h0 h1
  · exact exists_952 (by omega) h0 h1
  · exact exists_953 (by omega) h0 h1
  · exact exists_954 (by omega) h0 h1
  · exact exists_955 (by omega) h0 h1
  · exact exists_956 (by omega) h0 h1
  · exact exists_957 (by omega) h0 h1
  · exact exists_958 (by omega) h0 h1
  · exact exists_959 (by omega) h0 h1
  · exact exists_960 (by omega) h0 h1
  · exact exists_961 (by omega) h0 h1
  · exact exists_962 (by omega) h0 h1
  · exact exists_963 (by omega) h0 h1
  · exact exists_964 (by omega) h0 h1
  · exact exists_965 (by omega) h0 h1
  · exact exists_966 (by omega) h0 h1
  · exact exists_967 (by omega) h0 h1
  · exact exists_968 (by omega) h0 h1
  · exact exists_969 (by omega) h0 h1
  · exact exists_970 (by omega) h0 h1
  · exact exists_971 (by omega) h0 h1
  · exact exists_972 (by omega) h0 h1
  · exact exists_973 (by omega) h0 h1
  · exact exists_974 (by omega) h0 h1
  · exact exists_975 (by omega) h0 h1
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_976 (by omega) h0 h1
  · exact exists_977 (by omega) h0 h1
  · exact exists_978 (by omega) h0 h1
  · exact exists_979 (by omega) h0 h1
  · exact exists_980 (by omega) h0 h1
  · exact exists_981 (by omega) h0 h1
  · exact exists_982 (by omega) h0 h1
  · exact exists_983 (by omega) h0 h1
  · exact exists_984 (by omega) h0 h1
  · exact exists_985 (by omega) h0 h1
  · exact exists_986 (by omega) h0 h1
  · exact exists_987 (by omega) h0 h1
  · exact exists_988 (by omega) h0 h1
  · exact exists_989 (by omega) h0 h1
  · exact exists_990 (by omega) h0 h1
  · exact exists_991 (by omega) h0 h1
  · exact exists_992 (by omega) h0 h1
  · exact exists_993 (by omega) h0 h1
  · exact exists_994 (by omega) h0 h1
  · exact exists_995 (by omega) h0 h1
  · exact exists_996 (by omega) h0 h1
  · exact exists_997 (by omega) h0 h1
  · exact exists_998 (by omega) h0 h1
  · exact exists_999 (by omega) h0 h1
  · exact exists_1000 (by omega) h0 h1
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_1001 (by omega) h0 h1
  · exact exists_1002 (by omega) h0 h1
  · exact exists_1003 (by omega) h0 h1
  · exact exists_1004 (by omega) h0 h1
  · exact exists_1005 (by omega) h0 h1
  · exact exists_1006 (by omega) h0 h1
  · exact exists_1007 (by omega) h0 h1
  · exact exists_1008 (by omega) h0 h1
  · exact exists_1009 (by omega) h0 h1
  · exact exists_1010 (by omega) h0 h1
  · exact exists_1011 (by omega) h0 h1
  · exact exists_1012 (by omega) h0 h1
  · exact exists_1013 (by omega) h0 h1
  · exact exists_1014 (by omega) h0 h1
  · exact exists_1015 (by omega) h0 h1
  · exact exists_1016 (by omega) h0 h1
  · exact exists_1017 (by omega) h0 h1
  · exact exists_1018 (by omega) h0 h1
  · exact exists_1019 (by omega) h0 h1
  · exact exists_1020 (by omega) h0 h1
  · exact exists_1021 (by omega) h0 h1
  · exact exists_1022 (by omega) h0 h1
  · exact exists_1023 (by omega) h0 h1
  · exact exists_1024 (by omega) h0 h1
  · exact exists_1025 (by omega) h0 h1
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_1026 (by omega) h0 h1
  · exact exists_1027 (by omega) h0 h1
  · exact exists_1028 (by omega) h0 h1
  · exact exists_1029 (by omega) h0 h1
  · exact exists_1030 (by omega) h0 h1
  · exact exists_1031 (by omega) h0 h1
  · exact exists_1032 (by omega) h0 h1
  · exact exists_1033 (by omega) h0 h1
  · exact exists_1034 (by omega) h0 h1
  · exact exists_1035 (by omega) h0 h1
  · exact exists_1036 (by omega) h0 h1
  · exact exists_1037 (by omega) h0 h1
  · exact exists_1038 (by omega) h0 h1
  · exact exists_1039 (by omega) h0 h1
  · exact exists_1040 (by omega) h0 h1
  · exact exists_1041 (by omega) h0 h1
  · exact exists_1042 (by omega) h0 h1
  · exact exists_1043 (by omega) h0 h1
  · exact exists_1044 (by omega) h0 h1
  · exact exists_1045 (by omega) h0 h1
  · exact exists_1046 (by omega) h0 h1
  · exact exists_1047 (by omega) h0 h1
  · exact exists_1048 (by omega) h0 h1
  · exact exists_1049 (by omega) h0 h1
  · exact exists_1050 (by omega) h0 h1

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : n % 9 = 6) (h1 : ∀ y : ℕ, step y ≠ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926) h0 h1
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0 h1
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0 h1
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0 h1
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0 h1
  exact block_1026_1050 n h1026 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → n % 9 = 6 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

def H2 : Prop := ∀ n : ℕ, 1050 < n → n % 9 = 6 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
