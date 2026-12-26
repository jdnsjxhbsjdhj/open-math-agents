import OMAReductions.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232463.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 901 ∧ q ≤ 901 ∧
      901 + Nat.primeCounting q = p + q :=
  ⟨887, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_902 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 902 ∧ q ≤ 902 ∧
      902 + Nat.primeCounting q = p + q :=
  ⟨883, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_903 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 903 ∧ q ≤ 903 ∧
      903 + Nat.primeCounting q = p + q :=
  ⟨883, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_904 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 904 ∧ q ≤ 904 ∧
      904 + Nat.primeCounting q = p + q :=
  ⟨853, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 71 = 20 by decide +kernel]⟩
private theorem exists_905 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 905 ∧ q ≤ 905 ∧
      905 + Nat.primeCounting q = p + q :=
  ⟨877, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_906 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 906 ∧ q ≤ 906 ∧
      906 + Nat.primeCounting q = p + q :=
  ⟨887, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_907 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 907 ∧ q ≤ 907 ∧
      907 + Nat.primeCounting q = p + q :=
  ⟨887, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_908 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 908 ∧ q ≤ 908 ∧
      908 + Nat.primeCounting q = p + q :=
  ⟨907, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_909 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 909 ∧ q ≤ 909 ∧
      909 + Nat.primeCounting q = p + q :=
  ⟨907, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_910 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 910 ∧ q ≤ 910 ∧
      910 + Nat.primeCounting q = p + q :=
  ⟨907, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_911 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 911 ∧ q ≤ 911 ∧
      911 + Nat.primeCounting q = p + q :=
  ⟨883, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_912 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 912 ∧ q ≤ 912 ∧
      912 + Nat.primeCounting q = p + q :=
  ⟨911, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_913 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 913 ∧ q ≤ 913 ∧
      913 + Nat.primeCounting q = p + q :=
  ⟨911, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_914 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 914 ∧ q ≤ 914 ∧
      914 + Nat.primeCounting q = p + q :=
  ⟨911, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_915 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 915 ∧ q ≤ 915 ∧
      915 + Nat.primeCounting q = p + q :=
  ⟨887, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_916 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 916 ∧ q ≤ 916 ∧
      916 + Nat.primeCounting q = p + q :=
  ⟨887, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_917 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 917 ∧ q ≤ 917 ∧
      917 + Nat.primeCounting q = p + q :=
  ⟨911, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_918 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 918 ∧ q ≤ 918 ∧
      918 + Nat.primeCounting q = p + q :=
  ⟨911, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_919 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 919 ∧ q ≤ 919 ∧
      919 + Nat.primeCounting q = p + q :=
  ⟨887, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 47 = 15 by decide +kernel]⟩
private theorem exists_920 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 920 ∧ q ≤ 920 ∧
      920 + Nat.primeCounting q = p + q :=
  ⟨919, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_921 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 921 ∧ q ≤ 921 ∧
      921 + Nat.primeCounting q = p + q :=
  ⟨919, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_922 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 922 ∧ q ≤ 922 ∧
      922 + Nat.primeCounting q = p + q :=
  ⟨919, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_923 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 923 ∧ q ≤ 923 ∧
      923 + Nat.primeCounting q = p + q :=
  ⟨881, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 59 = 17 by decide +kernel]⟩
private theorem exists_924 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 924 ∧ q ≤ 924 ∧
      924 + Nat.primeCounting q = p + q :=
  ⟨887, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 53 = 16 by decide +kernel]⟩
private theorem exists_925 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 925 ∧ q ≤ 925 ∧
      925 + Nat.primeCounting q = p + q :=
  ⟨919, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_926 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 926 ∧ q ≤ 926 ∧
      926 + Nat.primeCounting q = p + q :=
  ⟨919, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_927 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 927 ∧ q ≤ 927 ∧
      927 + Nat.primeCounting q = p + q :=
  ⟨907, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_928 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 928 ∧ q ≤ 928 ∧
      928 + Nat.primeCounting q = p + q :=
  ⟨877, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 71 = 20 by decide +kernel]⟩
private theorem exists_929 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 929 ∧ q ≤ 929 ∧
      929 + Nat.primeCounting q = p + q :=
  ⟨919, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_930 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 930 ∧ q ≤ 930 ∧
      930 + Nat.primeCounting q = p + q :=
  ⟨929, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_931 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 931 ∧ q ≤ 931 ∧
      931 + Nat.primeCounting q = p + q :=
  ⟨929, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_932 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 932 ∧ q ≤ 932 ∧
      932 + Nat.primeCounting q = p + q :=
  ⟨929, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_933 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 933 ∧ q ≤ 933 ∧
      933 + Nat.primeCounting q = p + q :=
  ⟨919, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_934 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 934 ∧ q ≤ 934 ∧
      934 + Nat.primeCounting q = p + q :=
  ⟨883, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 71 = 20 by decide +kernel]⟩
private theorem exists_935 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 935 ∧ q ≤ 935 ∧
      935 + Nat.primeCounting q = p + q :=
  ⟨929, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_936 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 936 ∧ q ≤ 936 ∧
      936 + Nat.primeCounting q = p + q :=
  ⟨929, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_937 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 937 ∧ q ≤ 937 ∧
      937 + Nat.primeCounting q = p + q :=
  ⟨877, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 83 = 23 by decide +kernel]⟩
private theorem exists_938 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 938 ∧ q ≤ 938 ∧
      938 + Nat.primeCounting q = p + q :=
  ⟨937, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_939 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 939 ∧ q ≤ 939 ∧
      939 + Nat.primeCounting q = p + q :=
  ⟨937, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_940 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 940 ∧ q ≤ 940 ∧
      940 + Nat.primeCounting q = p + q :=
  ⟨937, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_941 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 941 ∧ q ≤ 941 ∧
      941 + Nat.primeCounting q = p + q :=
  ⟨881, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 83 = 23 by decide +kernel]⟩
private theorem exists_942 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 942 ∧ q ≤ 942 ∧
      942 + Nat.primeCounting q = p + q :=
  ⟨941, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_943 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 943 ∧ q ≤ 943 ∧
      943 + Nat.primeCounting q = p + q :=
  ⟨941, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_944 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 944 ∧ q ≤ 944 ∧
      944 + Nat.primeCounting q = p + q :=
  ⟨941, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_945 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 945 ∧ q ≤ 945 ∧
      945 + Nat.primeCounting q = p + q :=
  ⟨797, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 191 = 43 by decide +kernel]⟩
private theorem exists_946 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 946 ∧ q ≤ 946 ∧
      946 + Nat.primeCounting q = p + q :=
  ⟨881, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 89 = 24 by decide +kernel]⟩
private theorem exists_947 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 947 ∧ q ≤ 947 ∧
      947 + Nat.primeCounting q = p + q :=
  ⟨941, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_948 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 948 ∧ q ≤ 948 ∧
      948 + Nat.primeCounting q = p + q :=
  ⟨947, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_949 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 949 ∧ q ≤ 949 ∧
      949 + Nat.primeCounting q = p + q :=
  ⟨947, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_950 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 950 ∧ q ≤ 950 ∧
      950 + Nat.primeCounting q = p + q :=
  ⟨947, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_951 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 951 ∧ q ≤ 951 ∧
      951 + Nat.primeCounting q = p + q :=
  ⟨941, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_952 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 952 ∧ q ≤ 952 ∧
      952 + Nat.primeCounting q = p + q :=
  ⟨941, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_953 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 953 ∧ q ≤ 953 ∧
      953 + Nat.primeCounting q = p + q :=
  ⟨947, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_954 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 954 ∧ q ≤ 954 ∧
      954 + Nat.primeCounting q = p + q :=
  ⟨953, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_955 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 955 ∧ q ≤ 955 ∧
      955 + Nat.primeCounting q = p + q :=
  ⟨953, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_956 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 956 ∧ q ≤ 956 ∧
      956 + Nat.primeCounting q = p + q :=
  ⟨953, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_957 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 957 ∧ q ≤ 957 ∧
      957 + Nat.primeCounting q = p + q :=
  ⟨947, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_958 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 958 ∧ q ≤ 958 ∧
      958 + Nat.primeCounting q = p + q :=
  ⟨947, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_959 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 959 ∧ q ≤ 959 ∧
      959 + Nat.primeCounting q = p + q :=
  ⟨953, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_960 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 960 ∧ q ≤ 960 ∧
      960 + Nat.primeCounting q = p + q :=
  ⟨953, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_961 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 961 ∧ q ≤ 961 ∧
      961 + Nat.primeCounting q = p + q :=
  ⟨947, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_962 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 962 ∧ q ≤ 962 ∧
      962 + Nat.primeCounting q = p + q :=
  ⟨937, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 37 = 12 by decide +kernel]⟩
private theorem exists_963 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 963 ∧ q ≤ 963 ∧
      963 + Nat.primeCounting q = p + q :=
  ⟨953, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_964 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 964 ∧ q ≤ 964 ∧
      964 + Nat.primeCounting q = p + q :=
  ⟨953, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_965 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 965 ∧ q ≤ 965 ∧
      965 + Nat.primeCounting q = p + q :=
  ⟨937, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_966 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 966 ∧ q ≤ 966 ∧
      966 + Nat.primeCounting q = p + q :=
  ⟨947, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_967 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 967 ∧ q ≤ 967 ∧
      967 + Nat.primeCounting q = p + q :=
  ⟨953, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_968 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 968 ∧ q ≤ 968 ∧
      968 + Nat.primeCounting q = p + q :=
  ⟨967, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_969 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 969 ∧ q ≤ 969 ∧
      969 + Nat.primeCounting q = p + q :=
  ⟨967, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_970 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 970 ∧ q ≤ 970 ∧
      970 + Nat.primeCounting q = p + q :=
  ⟨967, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_971 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 971 ∧ q ≤ 971 ∧
      971 + Nat.primeCounting q = p + q :=
  ⟨929, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 59 = 17 by decide +kernel]⟩
private theorem exists_972 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 972 ∧ q ≤ 972 ∧
      972 + Nat.primeCounting q = p + q :=
  ⟨971, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_973 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 973 ∧ q ≤ 973 ∧
      973 + Nat.primeCounting q = p + q :=
  ⟨971, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_974 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 974 ∧ q ≤ 974 ∧
      974 + Nat.primeCounting q = p + q :=
  ⟨971, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_975 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 975 ∧ q ≤ 975 ∧
      975 + Nat.primeCounting q = p + q :=
  ⟨947, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_976 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 976 ∧ q ≤ 976 ∧
      976 + Nat.primeCounting q = p + q :=
  ⟨947, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_977 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 977 ∧ q ≤ 977 ∧
      977 + Nat.primeCounting q = p + q :=
  ⟨971, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_978 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 978 ∧ q ≤ 978 ∧
      978 + Nat.primeCounting q = p + q :=
  ⟨977, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_979 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 979 ∧ q ≤ 979 ∧
      979 + Nat.primeCounting q = p + q :=
  ⟨977, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_980 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 980 ∧ q ≤ 980 ∧
      980 + Nat.primeCounting q = p + q :=
  ⟨977, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_981 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 981 ∧ q ≤ 981 ∧
      981 + Nat.primeCounting q = p + q :=
  ⟨971, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_982 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 982 ∧ q ≤ 982 ∧
      982 + Nat.primeCounting q = p + q :=
  ⟨971, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_983 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 983 ∧ q ≤ 983 ∧
      983 + Nat.primeCounting q = p + q :=
  ⟨977, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_984 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 984 ∧ q ≤ 984 ∧
      984 + Nat.primeCounting q = p + q :=
  ⟨983, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_985 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 985 ∧ q ≤ 985 ∧
      985 + Nat.primeCounting q = p + q :=
  ⟨983, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_986 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 986 ∧ q ≤ 986 ∧
      986 + Nat.primeCounting q = p + q :=
  ⟨983, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_987 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 987 ∧ q ≤ 987 ∧
      987 + Nat.primeCounting q = p + q :=
  ⟨977, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_988 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 988 ∧ q ≤ 988 ∧
      988 + Nat.primeCounting q = p + q :=
  ⟨977, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_989 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 989 ∧ q ≤ 989 ∧
      989 + Nat.primeCounting q = p + q :=
  ⟨983, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_990 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 990 ∧ q ≤ 990 ∧
      990 + Nat.primeCounting q = p + q :=
  ⟨983, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_991 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 991 ∧ q ≤ 991 ∧
      991 + Nat.primeCounting q = p + q :=
  ⟨977, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_992 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 992 ∧ q ≤ 992 ∧
      992 + Nat.primeCounting q = p + q :=
  ⟨991, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_993 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 993 ∧ q ≤ 993 ∧
      993 + Nat.primeCounting q = p + q :=
  ⟨991, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_994 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 994 ∧ q ≤ 994 ∧
      994 + Nat.primeCounting q = p + q :=
  ⟨991, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_995 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 995 ∧ q ≤ 995 ∧
      995 + Nat.primeCounting q = p + q :=
  ⟨967, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_996 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 996 ∧ q ≤ 996 ∧
      996 + Nat.primeCounting q = p + q :=
  ⟨977, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_997 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 997 ∧ q ≤ 997 ∧
      997 + Nat.primeCounting q = p + q :=
  ⟨991, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_998 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 998 ∧ q ≤ 998 ∧
      998 + Nat.primeCounting q = p + q :=
  ⟨997, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_999 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 999 ∧ q ≤ 999 ∧
      999 + Nat.primeCounting q = p + q :=
  ⟨997, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1000 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1000 ∧ q ≤ 1000 ∧
      1000 + Nat.primeCounting q = p + q :=
  ⟨997, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1001 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1001 ∧ q ≤ 1001 ∧
      1001 + Nat.primeCounting q = p + q :=
  ⟨991, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1002 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1002 ∧ q ≤ 1002 ∧
      1002 + Nat.primeCounting q = p + q :=
  ⟨991, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1003 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1003 ∧ q ≤ 1003 ∧
      1003 + Nat.primeCounting q = p + q :=
  ⟨997, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1004 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1004 ∧ q ≤ 1004 ∧
      1004 + Nat.primeCounting q = p + q :=
  ⟨997, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1005 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1005 ∧ q ≤ 1005 ∧
      1005 + Nat.primeCounting q = p + q :=
  ⟨991, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_1006 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1006 ∧ q ≤ 1006 ∧
      1006 + Nat.primeCounting q = p + q :=
  ⟨977, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_1007 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1007 ∧ q ≤ 1007 ∧
      1007 + Nat.primeCounting q = p + q :=
  ⟨997, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1008 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1008 ∧ q ≤ 1008 ∧
      1008 + Nat.primeCounting q = p + q :=
  ⟨997, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1009 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1009 ∧ q ≤ 1009 ∧
      1009 + Nat.primeCounting q = p + q :=
  ⟨977, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 47 = 15 by decide +kernel]⟩
private theorem exists_1010 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1010 ∧ q ≤ 1010 ∧
      1010 + Nat.primeCounting q = p + q :=
  ⟨1009, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1011 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1011 ∧ q ≤ 1011 ∧
      1011 + Nat.primeCounting q = p + q :=
  ⟨1009, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1012 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1012 ∧ q ≤ 1012 ∧
      1012 + Nat.primeCounting q = p + q :=
  ⟨1009, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1013 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1013 ∧ q ≤ 1013 ∧
      1013 + Nat.primeCounting q = p + q :=
  ⟨971, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 59 = 17 by decide +kernel]⟩
private theorem exists_1014 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1014 ∧ q ≤ 1014 ∧
      1014 + Nat.primeCounting q = p + q :=
  ⟨1013, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1015 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1015 ∧ q ≤ 1015 ∧
      1015 + Nat.primeCounting q = p + q :=
  ⟨1013, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1016 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1016 ∧ q ≤ 1016 ∧
      1016 + Nat.primeCounting q = p + q :=
  ⟨1013, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1017 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1017 ∧ q ≤ 1017 ∧
      1017 + Nat.primeCounting q = p + q :=
  ⟨997, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_1018 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1018 ∧ q ≤ 1018 ∧
      1018 + Nat.primeCounting q = p + q :=
  ⟨967, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 71 = 20 by decide +kernel]⟩
private theorem exists_1019 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1019 ∧ q ≤ 1019 ∧
      1019 + Nat.primeCounting q = p + q :=
  ⟨1013, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1020 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1020 ∧ q ≤ 1020 ∧
      1020 + Nat.primeCounting q = p + q :=
  ⟨1019, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1021 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1021 ∧ q ≤ 1021 ∧
      1021 + Nat.primeCounting q = p + q :=
  ⟨1019, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1022 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1022 ∧ q ≤ 1022 ∧
      1022 + Nat.primeCounting q = p + q :=
  ⟨1021, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1023 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1023 ∧ q ≤ 1023 ∧
      1023 + Nat.primeCounting q = p + q :=
  ⟨1021, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1024 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1024 ∧ q ≤ 1024 ∧
      1024 + Nat.primeCounting q = p + q :=
  ⟨1021, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1025 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1025 ∧ q ≤ 1025 ∧
      1025 + Nat.primeCounting q = p + q :=
  ⟨1019, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1026 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1026 ∧ q ≤ 1026 ∧
      1026 + Nat.primeCounting q = p + q :=
  ⟨1019, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1027 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1027 ∧ q ≤ 1027 ∧
      1027 + Nat.primeCounting q = p + q :=
  ⟨1021, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1028 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1028 ∧ q ≤ 1028 ∧
      1028 + Nat.primeCounting q = p + q :=
  ⟨1021, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1029 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1029 ∧ q ≤ 1029 ∧
      1029 + Nat.primeCounting q = p + q :=
  ⟨1019, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1030 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1030 ∧ q ≤ 1030 ∧
      1030 + Nat.primeCounting q = p + q :=
  ⟨1019, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1031 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1031 ∧ q ≤ 1031 ∧
      1031 + Nat.primeCounting q = p + q :=
  ⟨1021, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1032 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1032 ∧ q ≤ 1032 ∧
      1032 + Nat.primeCounting q = p + q :=
  ⟨1031, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1033 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1033 ∧ q ≤ 1033 ∧
      1033 + Nat.primeCounting q = p + q :=
  ⟨1031, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1034 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1034 ∧ q ≤ 1034 ∧
      1034 + Nat.primeCounting q = p + q :=
  ⟨1033, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1035 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1035 ∧ q ≤ 1035 ∧
      1035 + Nat.primeCounting q = p + q :=
  ⟨1033, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1036 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1036 ∧ q ≤ 1036 ∧
      1036 + Nat.primeCounting q = p + q :=
  ⟨1033, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1037 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1037 ∧ q ≤ 1037 ∧
      1037 + Nat.primeCounting q = p + q :=
  ⟨1031, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1038 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1038 ∧ q ≤ 1038 ∧
      1038 + Nat.primeCounting q = p + q :=
  ⟨1031, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1039 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1039 ∧ q ≤ 1039 ∧
      1039 + Nat.primeCounting q = p + q :=
  ⟨1033, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1040 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1040 ∧ q ≤ 1040 ∧
      1040 + Nat.primeCounting q = p + q :=
  ⟨1039, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1041 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1041 ∧ q ≤ 1041 ∧
      1041 + Nat.primeCounting q = p + q :=
  ⟨1039, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1042 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1042 ∧ q ≤ 1042 ∧
      1042 + Nat.primeCounting q = p + q :=
  ⟨1039, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1043 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1043 ∧ q ≤ 1043 ∧
      1043 + Nat.primeCounting q = p + q :=
  ⟨1033, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1044 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1044 ∧ q ≤ 1044 ∧
      1044 + Nat.primeCounting q = p + q :=
  ⟨1033, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1045 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1045 ∧ q ≤ 1045 ∧
      1045 + Nat.primeCounting q = p + q :=
  ⟨1039, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1046 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1046 ∧ q ≤ 1046 ∧
      1046 + Nat.primeCounting q = p + q :=
  ⟨1039, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1047 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1047 ∧ q ≤ 1047 ∧
      1047 + Nat.primeCounting q = p + q :=
  ⟨1033, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_1048 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1048 ∧ q ≤ 1048 ∧
      1048 + Nat.primeCounting q = p + q :=
  ⟨1019, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_1049 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1049 ∧ q ≤ 1049 ∧
      1049 + Nat.primeCounting q = p + q :=
  ⟨1039, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1050 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1050 ∧ q ≤ 1050 ∧
      1050 + Nat.primeCounting q = p + q :=
  ⟨1049, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  interval_cases n
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  interval_cases n
  · exact exists_926
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  interval_cases n
  · exact exists_951
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
  · exact exists_956
  · exact exists_957
  · exact exists_958
  · exact exists_959
  · exact exists_960
  · exact exists_961
  · exact exists_962
  · exact exists_963
  · exact exists_964
  · exact exists_965
  · exact exists_966
  · exact exists_967
  · exact exists_968
  · exact exists_969
  · exact exists_970
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  interval_cases n
  · exact exists_976
  · exact exists_977
  · exact exists_978
  · exact exists_979
  · exact exists_980
  · exact exists_981
  · exact exists_982
  · exact exists_983
  · exact exists_984
  · exact exists_985
  · exact exists_986
  · exact exists_987
  · exact exists_988
  · exact exists_989
  · exact exists_990
  · exact exists_991
  · exact exists_992
  · exact exists_993
  · exact exists_994
  · exact exists_995
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  interval_cases n
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  interval_cases n
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q

def H2 : Prop := ∀ n : ℕ, 1050 < n → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
