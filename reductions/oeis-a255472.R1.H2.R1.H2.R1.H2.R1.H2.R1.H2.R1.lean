import OMAReductions.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a255472.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a255472

private theorem exists_901 :
    3 < 901 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 901 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1789, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_902 :
    3 < 902 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 902 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1787, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_903 :
    3 < 903 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 903 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1801, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_904 :
    3 < 904 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 904 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1801, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_905 :
    3 < 905 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 905 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 1787, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_906 :
    3 < 906 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 906 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1801, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_907 :
    3 < 907 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 907 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1801, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_908 :
    3 < 908 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 908 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1811, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_909 :
    3 < 909 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 909 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1811, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_910 :
    3 < 910 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 910 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 1789, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_911 :
    3 < 911 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 911 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1811, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_912 :
    3 < 912 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 912 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1811, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_913 :
    3 < 913 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 913 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 1789, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_914 :
    3 < 914 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 914 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1823, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_915 :
    3 < 915 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 915 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1823, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_916 :
    3 < 916 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 916 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 1801, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_917 :
    3 < 917 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 917 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1823, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_918 :
    3 < 918 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 918 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1831, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_919 :
    3 < 919 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 919 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1831, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_920 :
    3 < 920 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 920 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1823, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_921 :
    3 < 921 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 921 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1831, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_922 :
    3 < 922 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 922 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1831, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_923 :
    3 < 923 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 923 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 1823, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_924 :
    3 < 924 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 924 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1831, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_925 :
    3 < 925 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 925 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 1789, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_926 :
    3 < 926 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 926 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1847, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_927 :
    3 < 927 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 927 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1847, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_928 :
    3 < 928 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 928 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨67, 1789, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_929 :
    3 < 929 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 929 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1847, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_930 :
    3 < 930 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 930 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1847, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_931 :
    3 < 931 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 931 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 1831, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_932 :
    3 < 932 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 932 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1861, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_933 :
    3 < 933 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 933 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1861, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_934 :
    3 < 934 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 934 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1861, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_935 :
    3 < 935 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 935 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1867, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_936 :
    3 < 936 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 936 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1867, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_937 :
    3 < 937 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 937 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1871, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_938 :
    3 < 938 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 938 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1873, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_939 :
    3 < 939 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 939 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1873, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_940 :
    3 < 940 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 940 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1873, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_941 :
    3 < 941 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 941 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1877, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_942 :
    3 < 942 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 942 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1879, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_943 :
    3 < 943 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 943 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1879, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_944 :
    3 < 944 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 944 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1877, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_945 :
    3 < 945 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 945 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1879, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_946 :
    3 < 946 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 946 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1879, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_947 :
    3 < 947 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 947 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1889, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_948 :
    3 < 948 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 948 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1889, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_949 :
    3 < 949 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 949 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 1867, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_950 :
    3 < 950 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 950 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1889, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_951 :
    3 < 951 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 951 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1889, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_952 :
    3 < 952 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 952 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1901, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_953 :
    3 < 953 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 953 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1901, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_954 :
    3 < 954 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 954 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1901, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_955 :
    3 < 955 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 955 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1907, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_956 :
    3 < 956 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 956 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1907, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_957 :
    3 < 957 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 957 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1907, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_958 :
    3 < 958 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 958 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 1879, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_959 :
    3 < 959 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 959 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1913, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_960 :
    3 < 960 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 960 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1913, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_961 :
    3 < 961 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 961 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 1861, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_962 :
    3 < 962 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 962 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1913, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_963 :
    3 < 963 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 963 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1913, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_964 :
    3 < 964 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 964 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 1867, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_965 :
    3 < 965 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 965 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1913, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_966 :
    3 < 966 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 966 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 1901, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_967 :
    3 < 967 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 967 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 1873, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_968 :
    3 < 968 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 968 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1931, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_969 :
    3 < 969 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 969 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1933, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_970 :
    3 < 970 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 970 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1933, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_971 :
    3 < 971 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 971 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1931, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_972 :
    3 < 972 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 972 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1933, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_973 :
    3 < 973 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 973 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1933, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_974 :
    3 < 974 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 974 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1931, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_975 :
    3 < 975 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 975 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1933, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_976 :
    3 < 976 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 976 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨73, 1879, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_977 :
    3 < 977 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 977 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1949, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_978 :
    3 < 978 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 978 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1951, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_979 :
    3 < 979 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 979 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1951, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_980 :
    3 < 980 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 980 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1949, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_981 :
    3 < 981 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 981 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1951, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_982 :
    3 < 982 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 982 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1951, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_983 :
    3 < 983 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 983 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1949, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_984 :
    3 < 984 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 984 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1951, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_985 :
    3 < 985 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 985 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 1933, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_986 :
    3 < 986 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 986 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 1949, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_987 :
    3 < 987 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 987 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 1951, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_988 :
    3 < 988 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 988 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1973, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_989 :
    3 < 989 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 989 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1973, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_990 :
    3 < 990 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 990 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1973, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_991 :
    3 < 991 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 991 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 1951, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_992 :
    3 < 992 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 992 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1979, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_993 :
    3 < 993 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 993 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1979, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_994 :
    3 < 994 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 994 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 1951, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_995 :
    3 < 995 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 995 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1987, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_996 :
    3 < 996 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 996 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1987, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_997 :
    3 < 997 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 997 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1987, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_998 :
    3 < 998 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 998 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1993, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_999 :
    3 < 999 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 999 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1993, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1000 :
    3 < 1000 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1000 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1997, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1001 :
    3 < 1001 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1001 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1997, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1002 :
    3 < 1002 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1002 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1999, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1003 :
    3 < 1003 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1003 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1999, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1004 :
    3 < 1004 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1004 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2003, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1005 :
    3 < 1005 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1005 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2003, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1006 :
    3 < 1006 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1006 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1999, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1007 :
    3 < 1007 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1007 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2011, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1008 :
    3 < 1008 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1008 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2011, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1009 :
    3 < 1009 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1009 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2011, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1010 :
    3 < 1010 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1010 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2003, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1011 :
    3 < 1011 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1011 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2017, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1012 :
    3 < 1012 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1012 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2017, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1013 :
    3 < 1013 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1013 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2003, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1014 :
    3 < 1014 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1014 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2017, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1015 :
    3 < 1015 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1015 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2017, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1016 :
    3 < 1016 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1016 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2027, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1017 :
    3 < 1017 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1017 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2029, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1018 :
    3 < 1018 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1018 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2029, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1019 :
    3 < 1019 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1019 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2027, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1020 :
    3 < 1020 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1020 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2029, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1021 :
    3 < 1021 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1021 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2029, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1022 :
    3 < 1022 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1022 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2039, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1023 :
    3 < 1023 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1023 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2039, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1024 :
    3 < 1024 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1024 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2017, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1025 :
    3 < 1025 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1025 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2039, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1026 :
    3 < 1026 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1026 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2039, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1027 :
    3 < 1027 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1027 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 2017, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1028 :
    3 < 1028 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1028 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2039, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1029 :
    3 < 1029 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1029 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2053, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1030 :
    3 < 1030 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1030 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2053, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1031 :
    3 < 1031 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1031 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2039, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1032 :
    3 < 1032 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1032 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2053, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1033 :
    3 < 1033 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1033 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2063, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1034 :
    3 < 1034 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1034 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2063, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1035 :
    3 < 1035 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1035 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2063, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1036 :
    3 < 1036 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1036 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 2011, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1037 :
    3 < 1037 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1037 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2069, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1038 :
    3 < 1038 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1038 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2069, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1039 :
    3 < 1039 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1039 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 2017, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1040 :
    3 < 1040 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1040 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2069, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1041 :
    3 < 1041 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1041 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2069, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1042 :
    3 < 1042 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1042 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2081, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1043 :
    3 < 1043 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1043 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2083, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1044 :
    3 < 1044 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1044 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2083, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1045 :
    3 < 1045 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1045 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2083, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1046 :
    3 < 1046 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1046 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2087, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1047 :
    3 < 1047 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1047 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2089, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1048 :
    3 < 1048 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1048 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2089, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1049 :
    3 < 1049 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1049 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2087, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1050 :
    3 < 1050 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1050 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2089, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926)
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951)
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976)
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001)
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026)
  exact block_1026_1050 n h1026 hN

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → 3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

def H2 : Prop := ∀ n : ℕ, 1050 < n → 3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
