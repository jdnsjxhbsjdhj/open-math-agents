import OMAReductions.R_oeis_a230107_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230107.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a230107_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a230107

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_901 (hr : 901 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 901)) :
    ∃ m : ℕ, 0 < m ∧ m < 901 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 901 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_902 (hr : 902 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 902)) :
    ∃ m : ℕ, 0 < m ∧ m < 902 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 902 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_903 (hr : 903 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 903)) :
    ∃ m : ℕ, 0 < m ∧ m < 903 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 903 = step^[j] m :=
  absurd (show step 879 = 903 by decide) (hs 879)
private theorem exists_904 (hr : 904 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 904)) :
    ∃ m : ℕ, 0 < m ∧ m < 904 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 904 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_905 (hr : 905 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 905)) :
    ∃ m : ℕ, 0 < m ∧ m < 905 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 905 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_906 (hr : 906 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 906)) :
    ∃ m : ℕ, 0 < m ∧ m < 906 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 906 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_907 (hr : 907 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 907)) :
    ∃ m : ℕ, 0 < m ∧ m < 907 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 907 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_908 (hr : 908 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 908)) :
    ∃ m : ℕ, 0 < m ∧ m < 908 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 908 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_909 (hr : 909 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 909)) :
    ∃ m : ℕ, 0 < m ∧ m < 909 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 909 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_910 (hr : 910 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 910)) :
    ∃ m : ℕ, 0 < m ∧ m < 910 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 910 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_911 (hr : 911 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 911)) :
    ∃ m : ℕ, 0 < m ∧ m < 911 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 911 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_912 (hr : 912 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 912)) :
    ∃ m : ℕ, 0 < m ∧ m < 912 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 912 = step^[j] m :=
  absurd (show step 888 = 912 by decide) (hs 888)
private theorem exists_913 (hr : 913 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 913)) :
    ∃ m : ℕ, 0 < m ∧ m < 913 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 913 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_914 (hr : 914 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 914)) :
    ∃ m : ℕ, 0 < m ∧ m < 914 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 914 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_915 (hr : 915 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 915)) :
    ∃ m : ℕ, 0 < m ∧ m < 915 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 915 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_916 (hr : 916 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 916)) :
    ∃ m : ℕ, 0 < m ∧ m < 916 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 916 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_917 (hr : 917 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 917)) :
    ∃ m : ℕ, 0 < m ∧ m < 917 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 917 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_918 (hr : 918 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 918)) :
    ∃ m : ℕ, 0 < m ∧ m < 918 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 918 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_919 (hr : 919 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 919)) :
    ∃ m : ℕ, 0 < m ∧ m < 919 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 919 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_920 (hr : 920 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 920)) :
    ∃ m : ℕ, 0 < m ∧ m < 920 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 920 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_921 (hr : 921 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 921)) :
    ∃ m : ℕ, 0 < m ∧ m < 921 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 921 = step^[j] m :=
  absurd (show step 897 = 921 by decide) (hs 897)
private theorem exists_922 (hr : 922 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 922)) :
    ∃ m : ℕ, 0 < m ∧ m < 922 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 922 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_923 (hr : 923 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 923)) :
    ∃ m : ℕ, 0 < m ∧ m < 923 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 923 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_924 (hr : 924 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 924)) :
    ∃ m : ℕ, 0 < m ∧ m < 924 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 924 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_925 (hr : 925 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 925)) :
    ∃ m : ℕ, 0 < m ∧ m < 925 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 925 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_926 (hr : 926 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 926)) :
    ∃ m : ℕ, 0 < m ∧ m < 926 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 926 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_927 (hr : 927 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 927)) :
    ∃ m : ℕ, 0 < m ∧ m < 927 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 927 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_928 (hr : 928 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 928)) :
    ∃ m : ℕ, 0 < m ∧ m < 928 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 928 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_929 (hr : 929 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 929)) :
    ∃ m : ℕ, 0 < m ∧ m < 929 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 929 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_930 (hr : 930 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 930)) :
    ∃ m : ℕ, 0 < m ∧ m < 930 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 930 = step^[j] m :=
  absurd (show step 915 = 930 by decide) (hs 915)
private theorem exists_931 (hr : 931 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 931)) :
    ∃ m : ℕ, 0 < m ∧ m < 931 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 931 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_932 (hr : 932 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 932)) :
    ∃ m : ℕ, 0 < m ∧ m < 932 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 932 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_933 (hr : 933 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 933)) :
    ∃ m : ℕ, 0 < m ∧ m < 933 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 933 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_934 (hr : 934 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 934)) :
    ∃ m : ℕ, 0 < m ∧ m < 934 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 934 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_935 (hr : 935 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 935)) :
    ∃ m : ℕ, 0 < m ∧ m < 935 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 935 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_936 (hr : 936 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 936)) :
    ∃ m : ℕ, 0 < m ∧ m < 936 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 936 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_937 (hr : 937 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 937)) :
    ∃ m : ℕ, 0 < m ∧ m < 937 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 937 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_938 (hr : 938 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 938)) :
    ∃ m : ℕ, 0 < m ∧ m < 938 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 938 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_939 (hr : 939 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 939)) :
    ∃ m : ℕ, 0 < m ∧ m < 939 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 939 = step^[j] m :=
  absurd (show step 924 = 939 by decide) (hs 924)
private theorem exists_940 (hr : 940 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 940)) :
    ∃ m : ℕ, 0 < m ∧ m < 940 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 940 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_941 (hr : 941 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 941)) :
    ∃ m : ℕ, 0 < m ∧ m < 941 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 941 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_942 (hr : 942 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 942)) :
    ∃ m : ℕ, 0 < m ∧ m < 942 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 942 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_943 (hr : 943 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 943)) :
    ∃ m : ℕ, 0 < m ∧ m < 943 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 943 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_944 (hr : 944 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 944)) :
    ∃ m : ℕ, 0 < m ∧ m < 944 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 944 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_945 (hr : 945 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 945)) :
    ∃ m : ℕ, 0 < m ∧ m < 945 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 945 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_946 (hr : 946 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 946)) :
    ∃ m : ℕ, 0 < m ∧ m < 946 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 946 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_947 (hr : 947 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 947)) :
    ∃ m : ℕ, 0 < m ∧ m < 947 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 947 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_948 (hr : 948 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 948)) :
    ∃ m : ℕ, 0 < m ∧ m < 948 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 948 = step^[j] m :=
  absurd (show step 933 = 948 by decide) (hs 933)
private theorem exists_949 (hr : 949 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 949)) :
    ∃ m : ℕ, 0 < m ∧ m < 949 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 949 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_950 (hr : 950 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 950)) :
    ∃ m : ℕ, 0 < m ∧ m < 950 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 950 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_951 (hr : 951 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 951)) :
    ∃ m : ℕ, 0 < m ∧ m < 951 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 951 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_952 (hr : 952 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 952)) :
    ∃ m : ℕ, 0 < m ∧ m < 952 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 952 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_953 (hr : 953 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 953)) :
    ∃ m : ℕ, 0 < m ∧ m < 953 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 953 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_954 (hr : 954 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 954)) :
    ∃ m : ℕ, 0 < m ∧ m < 954 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 954 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_955 (hr : 955 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 955)) :
    ∃ m : ℕ, 0 < m ∧ m < 955 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 955 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_956 (hr : 956 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 956)) :
    ∃ m : ℕ, 0 < m ∧ m < 956 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 956 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_957 (hr : 957 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 957)) :
    ∃ m : ℕ, 0 < m ∧ m < 957 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 957 = step^[j] m :=
  absurd (show step 942 = 957 by decide) (hs 942)
private theorem exists_958 (hr : 958 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 958)) :
    ∃ m : ℕ, 0 < m ∧ m < 958 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 958 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_959 (hr : 959 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 959)) :
    ∃ m : ℕ, 0 < m ∧ m < 959 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 959 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_960 (hr : 960 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 960)) :
    ∃ m : ℕ, 0 < m ∧ m < 960 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 960 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_961 (hr : 961 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 961)) :
    ∃ m : ℕ, 0 < m ∧ m < 961 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 961 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_962 (hr : 962 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 962)) :
    ∃ m : ℕ, 0 < m ∧ m < 962 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 962 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_963 (hr : 963 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 963)) :
    ∃ m : ℕ, 0 < m ∧ m < 963 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 963 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_964 (hr : 964 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 964)) :
    ∃ m : ℕ, 0 < m ∧ m < 964 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 964 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_965 (hr : 965 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 965)) :
    ∃ m : ℕ, 0 < m ∧ m < 965 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 965 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_966 (hr : 966 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 966)) :
    ∃ m : ℕ, 0 < m ∧ m < 966 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 966 = step^[j] m :=
  absurd (show step 951 = 966 by decide) (hs 951)
private theorem exists_967 (hr : 967 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 967)) :
    ∃ m : ℕ, 0 < m ∧ m < 967 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 967 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_968 (hr : 968 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 968)) :
    ∃ m : ℕ, 0 < m ∧ m < 968 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 968 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_969 (hr : 969 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 969)) :
    ∃ m : ℕ, 0 < m ∧ m < 969 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 969 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_970 (hr : 970 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 970)) :
    ∃ m : ℕ, 0 < m ∧ m < 970 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 970 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_971 (hr : 971 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 971)) :
    ∃ m : ℕ, 0 < m ∧ m < 971 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 971 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_972 (hr : 972 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 972)) :
    ∃ m : ℕ, 0 < m ∧ m < 972 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 972 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_973 (hr : 973 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 973)) :
    ∃ m : ℕ, 0 < m ∧ m < 973 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 973 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_974 (hr : 974 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 974)) :
    ∃ m : ℕ, 0 < m ∧ m < 974 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 974 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_975 (hr : 975 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 975)) :
    ∃ m : ℕ, 0 < m ∧ m < 975 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 975 = step^[j] m :=
  absurd (show step 960 = 975 by decide) (hs 960)
private theorem exists_976 (hr : 976 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 976)) :
    ∃ m : ℕ, 0 < m ∧ m < 976 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 976 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_977 (hr : 977 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 977)) :
    ∃ m : ℕ, 0 < m ∧ m < 977 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 977 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_978 (hr : 978 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 978)) :
    ∃ m : ℕ, 0 < m ∧ m < 978 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 978 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_979 (hr : 979 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 979)) :
    ∃ m : ℕ, 0 < m ∧ m < 979 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 979 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_980 (hr : 980 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 980)) :
    ∃ m : ℕ, 0 < m ∧ m < 980 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 980 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_981 (hr : 981 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 981)) :
    ∃ m : ℕ, 0 < m ∧ m < 981 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 981 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_982 (hr : 982 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 982)) :
    ∃ m : ℕ, 0 < m ∧ m < 982 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 982 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_983 (hr : 983 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 983)) :
    ∃ m : ℕ, 0 < m ∧ m < 983 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 983 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_984 (hr : 984 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 984)) :
    ∃ m : ℕ, 0 < m ∧ m < 984 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 984 = step^[j] m :=
  by
  refine ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, 3, 83, ?_⟩
  exact ((by decide : step^[3] 984 = 1014)).trans ((step_trans (step_trans (step_trans (by decide : step^[15] 3 = 114) (by decide : step^[15] 114 = 237)) (step_trans (by decide : step^[15] 237 = 420) (by decide : step^[15] 420 = 624))) (step_trans (by decide : step^[15] 624 = 870) (by decide : step^[8] 870 = 1014)))).symm
private theorem exists_985 (hr : 985 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 985)) :
    ∃ m : ℕ, 0 < m ∧ m < 985 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 985 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_986 (hr : 986 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 986)) :
    ∃ m : ℕ, 0 < m ∧ m < 986 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 986 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_987 (hr : 987 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 987)) :
    ∃ m : ℕ, 0 < m ∧ m < 987 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 987 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_988 (hr : 988 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 988)) :
    ∃ m : ℕ, 0 < m ∧ m < 988 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 988 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_989 (hr : 989 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 989)) :
    ∃ m : ℕ, 0 < m ∧ m < 989 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 989 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_990 (hr : 990 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 990)) :
    ∃ m : ℕ, 0 < m ∧ m < 990 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 990 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_991 (hr : 991 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 991)) :
    ∃ m : ℕ, 0 < m ∧ m < 991 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 991 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_992 (hr : 992 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 992)) :
    ∃ m : ℕ, 0 < m ∧ m < 992 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 992 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_993 (hr : 993 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 993)) :
    ∃ m : ℕ, 0 < m ∧ m < 993 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 993 = step^[j] m :=
  absurd (show step 969 = 993 by decide) (hs 969)
private theorem exists_994 (hr : 994 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 994)) :
    ∃ m : ℕ, 0 < m ∧ m < 994 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 994 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_995 (hr : 995 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 995)) :
    ∃ m : ℕ, 0 < m ∧ m < 995 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 995 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_996 (hr : 996 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 996)) :
    ∃ m : ℕ, 0 < m ∧ m < 996 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 996 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_997 (hr : 997 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 997)) :
    ∃ m : ℕ, 0 < m ∧ m < 997 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 997 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_998 (hr : 998 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 998)) :
    ∃ m : ℕ, 0 < m ∧ m < 998 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 998 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_999 (hr : 999 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 999)) :
    ∃ m : ℕ, 0 < m ∧ m < 999 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 999 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1000 (hr : 1000 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1000)) :
    ∃ m : ℕ, 0 < m ∧ m < 1000 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1000 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1001 (hr : 1001 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1001)) :
    ∃ m : ℕ, 0 < m ∧ m < 1001 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1001 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1002 (hr : 1002 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1002)) :
    ∃ m : ℕ, 0 < m ∧ m < 1002 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1002 = step^[j] m :=
  absurd (show step 978 = 1002 by decide) (hs 978)
private theorem exists_1003 (hr : 1003 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1003)) :
    ∃ m : ℕ, 0 < m ∧ m < 1003 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1003 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1004 (hr : 1004 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1004)) :
    ∃ m : ℕ, 0 < m ∧ m < 1004 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1004 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1005 (hr : 1005 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1005)) :
    ∃ m : ℕ, 0 < m ∧ m < 1005 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1005 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1006 (hr : 1006 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1006)) :
    ∃ m : ℕ, 0 < m ∧ m < 1006 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1006 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1007 (hr : 1007 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1007)) :
    ∃ m : ℕ, 0 < m ∧ m < 1007 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1007 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1008 (hr : 1008 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1008)) :
    ∃ m : ℕ, 0 < m ∧ m < 1008 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1008 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1009 (hr : 1009 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1009)) :
    ∃ m : ℕ, 0 < m ∧ m < 1009 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1009 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1010 (hr : 1010 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1010)) :
    ∃ m : ℕ, 0 < m ∧ m < 1010 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1010 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1011 (hr : 1011 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1011)) :
    ∃ m : ℕ, 0 < m ∧ m < 1011 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1011 = step^[j] m :=
  absurd (show step 987 = 1011 by decide) (hs 987)
private theorem exists_1012 (hr : 1012 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1012)) :
    ∃ m : ℕ, 0 < m ∧ m < 1012 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1012 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1013 (hr : 1013 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1013)) :
    ∃ m : ℕ, 0 < m ∧ m < 1013 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1013 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1014 (hr : 1014 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1014)) :
    ∃ m : ℕ, 0 < m ∧ m < 1014 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1014 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1015 (hr : 1015 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1015)) :
    ∃ m : ℕ, 0 < m ∧ m < 1015 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1015 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1016 (hr : 1016 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1016)) :
    ∃ m : ℕ, 0 < m ∧ m < 1016 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1016 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1017 (hr : 1017 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1017)) :
    ∃ m : ℕ, 0 < m ∧ m < 1017 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1017 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1018 (hr : 1018 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1018)) :
    ∃ m : ℕ, 0 < m ∧ m < 1018 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1018 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1019 (hr : 1019 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1019)) :
    ∃ m : ℕ, 0 < m ∧ m < 1019 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1019 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1020 (hr : 1020 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1020)) :
    ∃ m : ℕ, 0 < m ∧ m < 1020 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1020 = step^[j] m :=
  absurd (show step 996 = 1020 by decide) (hs 996)
private theorem exists_1021 (hr : 1021 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1021)) :
    ∃ m : ℕ, 0 < m ∧ m < 1021 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1021 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1022 (hr : 1022 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1022)) :
    ∃ m : ℕ, 0 < m ∧ m < 1022 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1022 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1023 (hr : 1023 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1023)) :
    ∃ m : ℕ, 0 < m ∧ m < 1023 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1023 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1024 (hr : 1024 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1024)) :
    ∃ m : ℕ, 0 < m ∧ m < 1024 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1024 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1025 (hr : 1025 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1025)) :
    ∃ m : ℕ, 0 < m ∧ m < 1025 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1025 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1026 (hr : 1026 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1026)) :
    ∃ m : ℕ, 0 < m ∧ m < 1026 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1026 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1027 (hr : 1027 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1027)) :
    ∃ m : ℕ, 0 < m ∧ m < 1027 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1027 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1028 (hr : 1028 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1028)) :
    ∃ m : ℕ, 0 < m ∧ m < 1028 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1028 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1029 (hr : 1029 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1029)) :
    ∃ m : ℕ, 0 < m ∧ m < 1029 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1029 = step^[j] m :=
  absurd (show step 1023 = 1029 by decide) (hs 1023)
private theorem exists_1030 (hr : 1030 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1030)) :
    ∃ m : ℕ, 0 < m ∧ m < 1030 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1030 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1031 (hr : 1031 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1031)) :
    ∃ m : ℕ, 0 < m ∧ m < 1031 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1031 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1032 (hr : 1032 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1032)) :
    ∃ m : ℕ, 0 < m ∧ m < 1032 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1032 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1033 (hr : 1033 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1033)) :
    ∃ m : ℕ, 0 < m ∧ m < 1033 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1033 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1034 (hr : 1034 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1034)) :
    ∃ m : ℕ, 0 < m ∧ m < 1034 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1034 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1035 (hr : 1035 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1035)) :
    ∃ m : ℕ, 0 < m ∧ m < 1035 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1035 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1036 (hr : 1036 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1036)) :
    ∃ m : ℕ, 0 < m ∧ m < 1036 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1036 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1037 (hr : 1037 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1037)) :
    ∃ m : ℕ, 0 < m ∧ m < 1037 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1037 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1038 (hr : 1038 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1038)) :
    ∃ m : ℕ, 0 < m ∧ m < 1038 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1038 = step^[j] m :=
  absurd (show step 1032 = 1038 by decide) (hs 1032)
private theorem exists_1039 (hr : 1039 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1039)) :
    ∃ m : ℕ, 0 < m ∧ m < 1039 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1039 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1040 (hr : 1040 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1040)) :
    ∃ m : ℕ, 0 < m ∧ m < 1040 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1040 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1041 (hr : 1041 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1041)) :
    ∃ m : ℕ, 0 < m ∧ m < 1041 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1041 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1042 (hr : 1042 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1042)) :
    ∃ m : ℕ, 0 < m ∧ m < 1042 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1042 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1043 (hr : 1043 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1043)) :
    ∃ m : ℕ, 0 < m ∧ m < 1043 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1043 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1044 (hr : 1044 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1044)) :
    ∃ m : ℕ, 0 < m ∧ m < 1044 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1044 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1045 (hr : 1045 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1045)) :
    ∃ m : ℕ, 0 < m ∧ m < 1045 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1045 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1046 (hr : 1046 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1046)) :
    ∃ m : ℕ, 0 < m ∧ m < 1046 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1046 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1047 (hr : 1047 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1047)) :
    ∃ m : ℕ, 0 < m ∧ m < 1047 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1047 = step^[j] m :=
  absurd (show step 1041 = 1047 by decide) (hs 1041)
private theorem exists_1048 (hr : 1048 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1048)) :
    ∃ m : ℕ, 0 < m ∧ m < 1048 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1048 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1049 (hr : 1049 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1049)) :
    ∃ m : ℕ, 0 < m ∧ m < 1049 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1049 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_1050 (hr : 1050 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 1050)) :
    ∃ m : ℕ, 0 < m ∧ m < 1050 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 1050 = step^[j] m :=
  absurd hr (by decide)

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_901 h0 h1
  · exact exists_902 h0 h1
  · exact exists_903 h0 h1
  · exact exists_904 h0 h1
  · exact exists_905 h0 h1
  · exact exists_906 h0 h1
  · exact exists_907 h0 h1
  · exact exists_908 h0 h1
  · exact exists_909 h0 h1
  · exact exists_910 h0 h1
  · exact exists_911 h0 h1
  · exact exists_912 h0 h1
  · exact exists_913 h0 h1
  · exact exists_914 h0 h1
  · exact exists_915 h0 h1
  · exact exists_916 h0 h1
  · exact exists_917 h0 h1
  · exact exists_918 h0 h1
  · exact exists_919 h0 h1
  · exact exists_920 h0 h1
  · exact exists_921 h0 h1
  · exact exists_922 h0 h1
  · exact exists_923 h0 h1
  · exact exists_924 h0 h1
  · exact exists_925 h0 h1
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_926 h0 h1
  · exact exists_927 h0 h1
  · exact exists_928 h0 h1
  · exact exists_929 h0 h1
  · exact exists_930 h0 h1
  · exact exists_931 h0 h1
  · exact exists_932 h0 h1
  · exact exists_933 h0 h1
  · exact exists_934 h0 h1
  · exact exists_935 h0 h1
  · exact exists_936 h0 h1
  · exact exists_937 h0 h1
  · exact exists_938 h0 h1
  · exact exists_939 h0 h1
  · exact exists_940 h0 h1
  · exact exists_941 h0 h1
  · exact exists_942 h0 h1
  · exact exists_943 h0 h1
  · exact exists_944 h0 h1
  · exact exists_945 h0 h1
  · exact exists_946 h0 h1
  · exact exists_947 h0 h1
  · exact exists_948 h0 h1
  · exact exists_949 h0 h1
  · exact exists_950 h0 h1
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_951 h0 h1
  · exact exists_952 h0 h1
  · exact exists_953 h0 h1
  · exact exists_954 h0 h1
  · exact exists_955 h0 h1
  · exact exists_956 h0 h1
  · exact exists_957 h0 h1
  · exact exists_958 h0 h1
  · exact exists_959 h0 h1
  · exact exists_960 h0 h1
  · exact exists_961 h0 h1
  · exact exists_962 h0 h1
  · exact exists_963 h0 h1
  · exact exists_964 h0 h1
  · exact exists_965 h0 h1
  · exact exists_966 h0 h1
  · exact exists_967 h0 h1
  · exact exists_968 h0 h1
  · exact exists_969 h0 h1
  · exact exists_970 h0 h1
  · exact exists_971 h0 h1
  · exact exists_972 h0 h1
  · exact exists_973 h0 h1
  · exact exists_974 h0 h1
  · exact exists_975 h0 h1
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_976 h0 h1
  · exact exists_977 h0 h1
  · exact exists_978 h0 h1
  · exact exists_979 h0 h1
  · exact exists_980 h0 h1
  · exact exists_981 h0 h1
  · exact exists_982 h0 h1
  · exact exists_983 h0 h1
  · exact exists_984 h0 h1
  · exact exists_985 h0 h1
  · exact exists_986 h0 h1
  · exact exists_987 h0 h1
  · exact exists_988 h0 h1
  · exact exists_989 h0 h1
  · exact exists_990 h0 h1
  · exact exists_991 h0 h1
  · exact exists_992 h0 h1
  · exact exists_993 h0 h1
  · exact exists_994 h0 h1
  · exact exists_995 h0 h1
  · exact exists_996 h0 h1
  · exact exists_997 h0 h1
  · exact exists_998 h0 h1
  · exact exists_999 h0 h1
  · exact exists_1000 h0 h1
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_1001 h0 h1
  · exact exists_1002 h0 h1
  · exact exists_1003 h0 h1
  · exact exists_1004 h0 h1
  · exact exists_1005 h0 h1
  · exact exists_1006 h0 h1
  · exact exists_1007 h0 h1
  · exact exists_1008 h0 h1
  · exact exists_1009 h0 h1
  · exact exists_1010 h0 h1
  · exact exists_1011 h0 h1
  · exact exists_1012 h0 h1
  · exact exists_1013 h0 h1
  · exact exists_1014 h0 h1
  · exact exists_1015 h0 h1
  · exact exists_1016 h0 h1
  · exact exists_1017 h0 h1
  · exact exists_1018 h0 h1
  · exact exists_1019 h0 h1
  · exact exists_1020 h0 h1
  · exact exists_1021 h0 h1
  · exact exists_1022 h0 h1
  · exact exists_1023 h0 h1
  · exact exists_1024 h0 h1
  · exact exists_1025 h0 h1
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_1026 h0 h1
  · exact exists_1027 h0 h1
  · exact exists_1028 h0 h1
  · exact exists_1029 h0 h1
  · exact exists_1030 h0 h1
  · exact exists_1031 h0 h1
  · exact exists_1032 h0 h1
  · exact exists_1033 h0 h1
  · exact exists_1034 h0 h1
  · exact exists_1035 h0 h1
  · exact exists_1036 h0 h1
  · exact exists_1037 h0 h1
  · exact exists_1038 h0 h1
  · exact exists_1039 h0 h1
  · exact exists_1040 h0 h1
  · exact exists_1041 h0 h1
  · exact exists_1042 h0 h1
  · exact exists_1043 h0 h1
  · exact exists_1044 h0 h1
  · exact exists_1045 h0 h1
  · exact exists_1046 h0 h1
  · exact exists_1047 h0 h1
  · exact exists_1048 h0 h1
  · exact exists_1049 h0 h1
  · exact exists_1050 h0 h1

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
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

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → n % 9 = 3 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

def H2 : Prop := ∀ n : ℕ, 1050 < n → n % 9 = 3 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a230107_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a230107_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
