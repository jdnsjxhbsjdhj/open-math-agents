import OMAReductions.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303393.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a303393

private theorem exists_901 (_h5 : ¬ 5 ∣ 4 * 901 + 1) :
    ∃ i j m : ℕ, 901 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_902 (_h5 : ¬ 5 ∣ 4 * 902 + 1) :
    ∃ i j m : ℕ, 902 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 900, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 60, by norm_num⟩
private theorem exists_903 (_h5 : ¬ 5 ∣ 4 * 903 + 1) :
    ∃ i j m : ℕ, 903 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 897, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 58, by norm_num⟩
private theorem exists_904 (_h5 : ¬ 5 ∣ 4 * 904 + 1) :
    ∃ i j m : ℕ, 904 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 902, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 60, by norm_num⟩
private theorem exists_905 (_h5 : ¬ 5 ∣ 4 * 905 + 1) :
    ∃ i j m : ℕ, 905 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 903, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨42, 43, by norm_num⟩
private theorem exists_906 (_h5 : ¬ 5 ∣ 4 * 906 + 1) :
    ∃ i j m : ℕ, 906 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_907 (_h5 : ¬ 5 ∣ 4 * 907 + 1) :
    ∃ i j m : ℕ, 907 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 781, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 55, by norm_num⟩
private theorem exists_908 (_h5 : ¬ 5 ∣ 4 * 908 + 1) :
    ∃ i j m : ℕ, 908 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 906, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 60, by norm_num⟩
private theorem exists_909 (_h5 : ¬ 5 ∣ 4 * 909 + 1) :
    ∃ i j m : ℕ, 909 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 903, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨42, 43, by norm_num⟩
private theorem exists_910 (_h5 : ¬ 5 ∣ 4 * 910 + 1) :
    ∃ i j m : ℕ, 910 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 904, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨41, 44, by norm_num⟩
private theorem exists_911 (_h5 : ¬ 5 ∣ 4 * 911 + 1) :
    ∃ i j m : ℕ, 911 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_912 (_h5 : ¬ 5 ∣ 4 * 912 + 1) :
    ∃ i j m : ℕ, 912 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 906, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 60, by norm_num⟩
private theorem exists_913 (_h5 : ¬ 5 ∣ 4 * 913 + 1) :
    ∃ i j m : ℕ, 913 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 911, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 54, by norm_num⟩
private theorem exists_914 (_h5 : ¬ 5 ∣ 4 * 914 + 1) :
    ∃ i j m : ℕ, 914 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 912, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 60, by norm_num⟩
private theorem exists_915 (_h5 : ¬ 5 ∣ 4 * 915 + 1) :
    ∃ i j m : ℕ, 915 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 913, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 58, by norm_num⟩
private theorem exists_916 (_h5 : ¬ 5 ∣ 4 * 916 + 1) :
    ∃ i j m : ℕ, 916 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_917 (_h5 : ¬ 5 ∣ 4 * 917 + 1) :
    ∃ i j m : ℕ, 917 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 911, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 54, by norm_num⟩
private theorem exists_918 (_h5 : ¬ 5 ∣ 4 * 918 + 1) :
    ∃ i j m : ℕ, 918 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 916, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 56, by norm_num⟩
private theorem exists_919 (_h5 : ¬ 5 ∣ 4 * 919 + 1) :
    ∃ i j m : ℕ, 919 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 913, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 58, by norm_num⟩
private theorem exists_920 (_h5 : ¬ 5 ∣ 4 * 920 + 1) :
    ∃ i j m : ℕ, 920 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 918, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨37, 48, by norm_num⟩
private theorem exists_921 (_h5 : ¬ 5 ∣ 4 * 921 + 1) :
    ∃ i j m : ℕ, 921 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_922 (_h5 : ¬ 5 ∣ 4 * 922 + 1) :
    ∃ i j m : ℕ, 922 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 920, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 60, by norm_num⟩
private theorem exists_923 (_h5 : ¬ 5 ∣ 4 * 923 + 1) :
    ∃ i j m : ℕ, 923 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 897, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 58, by norm_num⟩
private theorem exists_924 (_h5 : ¬ 5 ∣ 4 * 924 + 1) :
    ∃ i j m : ℕ, 924 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 918, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨37, 48, by norm_num⟩
private theorem exists_925 (_h5 : ¬ 5 ∣ 4 * 925 + 1) :
    ∃ i j m : ℕ, 925 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 919, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 59, by norm_num⟩
private theorem exists_926 (_h5 : ¬ 5 ∣ 4 * 926 + 1) :
    ∃ i j m : ℕ, 926 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_927 (_h5 : ¬ 5 ∣ 4 * 927 + 1) :
    ∃ i j m : ℕ, 927 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 925, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨26, 55, by norm_num⟩
private theorem exists_928 (_h5 : ¬ 5 ∣ 4 * 928 + 1) :
    ∃ i j m : ℕ, 928 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 902, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 60, by norm_num⟩
private theorem exists_929 (_h5 : ¬ 5 ∣ 4 * 929 + 1) :
    ∃ i j m : ℕ, 929 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 927, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨30, 53, by norm_num⟩
private theorem exists_930 (_h5 : ¬ 5 ∣ 4 * 930 + 1) :
    ∃ i j m : ℕ, 930 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 924, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨36, 49, by norm_num⟩
private theorem exists_931 (_h5 : ¬ 5 ∣ 4 * 931 + 1) :
    ∃ i j m : ℕ, 931 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_932 (_h5 : ¬ 5 ∣ 4 * 932 + 1) :
    ∃ i j m : ℕ, 932 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 930, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 61, by norm_num⟩
private theorem exists_933 (_h5 : ¬ 5 ∣ 4 * 933 + 1) :
    ∃ i j m : ℕ, 933 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 931, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 61, by norm_num⟩
private theorem exists_934 (_h5 : ¬ 5 ∣ 4 * 934 + 1) :
    ∃ i j m : ℕ, 934 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 808, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 52, by norm_num⟩
private theorem exists_935 (_h5 : ¬ 5 ∣ 4 * 935 + 1) :
    ∃ i j m : ℕ, 935 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 933, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 57, by norm_num⟩
private theorem exists_936 (_h5 : ¬ 5 ∣ 4 * 936 + 1) :
    ∃ i j m : ℕ, 936 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_937 (_h5 : ¬ 5 ∣ 4 * 937 + 1) :
    ∃ i j m : ℕ, 937 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 931, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 61, by norm_num⟩
private theorem exists_938 (_h5 : ¬ 5 ∣ 4 * 938 + 1) :
    ∃ i j m : ℕ, 938 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 912, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 60, by norm_num⟩
private theorem exists_939 (_h5 : ¬ 5 ∣ 4 * 939 + 1) :
    ∃ i j m : ℕ, 939 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 933, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 57, by norm_num⟩
private theorem exists_940 (_h5 : ¬ 5 ∣ 4 * 940 + 1) :
    ∃ i j m : ℕ, 940 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 934, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 61, by norm_num⟩
private theorem exists_941 (_h5 : ¬ 5 ∣ 4 * 941 + 1) :
    ∃ i j m : ℕ, 941 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_942 (_h5 : ¬ 5 ∣ 4 * 942 + 1) :
    ∃ i j m : ℕ, 942 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 940, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 56, by norm_num⟩
private theorem exists_943 (_h5 : ¬ 5 ∣ 4 * 943 + 1) :
    ∃ i j m : ℕ, 943 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨1, 1, 933, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 57, by norm_num⟩
private theorem exists_944 (_h5 : ¬ 5 ∣ 4 * 944 + 1) :
    ∃ i j m : ℕ, 944 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 942, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 60, by norm_num⟩
private theorem exists_945 (_h5 : ¬ 5 ∣ 4 * 945 + 1) :
    ∃ i j m : ℕ, 945 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 939, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 61, by norm_num⟩
private theorem exists_946 (_h5 : ¬ 5 ∣ 4 * 946 + 1) :
    ∃ i j m : ℕ, 946 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_947 (_h5 : ¬ 5 ∣ 4 * 947 + 1) :
    ∃ i j m : ℕ, 947 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 821, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 57, by norm_num⟩
private theorem exists_948 (_h5 : ¬ 5 ∣ 4 * 948 + 1) :
    ∃ i j m : ℕ, 948 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 946, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 61, by norm_num⟩
private theorem exists_949 (_h5 : ¬ 5 ∣ 4 * 949 + 1) :
    ∃ i j m : ℕ, 949 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 947, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨42, 45, by norm_num⟩
private theorem exists_950 (_h5 : ¬ 5 ∣ 4 * 950 + 1) :
    ∃ i j m : ℕ, 950 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 948, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨33, 52, by norm_num⟩
private theorem exists_951 (_h5 : ¬ 5 ∣ 4 * 951 + 1) :
    ∃ i j m : ℕ, 951 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_952 (_h5 : ¬ 5 ∣ 4 * 952 + 1) :
    ∃ i j m : ℕ, 952 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 946, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 61, by norm_num⟩
private theorem exists_953 (_h5 : ¬ 5 ∣ 4 * 953 + 1) :
    ∃ i j m : ℕ, 953 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 951, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 59, by norm_num⟩
private theorem exists_954 (_h5 : ¬ 5 ∣ 4 * 954 + 1) :
    ∃ i j m : ℕ, 954 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 952, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨28, 55, by norm_num⟩
private theorem exists_955 (_h5 : ¬ 5 ∣ 4 * 955 + 1) :
    ∃ i j m : ℕ, 955 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 949, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨41, 46, by norm_num⟩
private theorem exists_956 (_h5 : ¬ 5 ∣ 4 * 956 + 1) :
    ∃ i j m : ℕ, 956 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_957 (_h5 : ¬ 5 ∣ 4 * 957 + 1) :
    ∃ i j m : ℕ, 957 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 955, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 61, by norm_num⟩
private theorem exists_958 (_h5 : ¬ 5 ∣ 4 * 958 + 1) :
    ∃ i j m : ℕ, 958 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 956, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 60, by norm_num⟩
private theorem exists_959 (_h5 : ¬ 5 ∣ 4 * 959 + 1) :
    ∃ i j m : ℕ, 959 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 933, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 57, by norm_num⟩
private theorem exists_960 (_h5 : ¬ 5 ∣ 4 * 960 + 1) :
    ∃ i j m : ℕ, 960 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 958, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨32, 53, by norm_num⟩
private theorem exists_961 (_h5 : ¬ 5 ∣ 4 * 961 + 1) :
    ∃ i j m : ℕ, 961 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_962 (_h5 : ¬ 5 ∣ 4 * 962 + 1) :
    ∃ i j m : ℕ, 962 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 956, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 60, by norm_num⟩
private theorem exists_963 (_h5 : ¬ 5 ∣ 4 * 963 + 1) :
    ∃ i j m : ℕ, 963 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 961, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 62, by norm_num⟩
private theorem exists_964 (_h5 : ¬ 5 ∣ 4 * 964 + 1) :
    ∃ i j m : ℕ, 964 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 958, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨32, 53, by norm_num⟩
private theorem exists_965 (_h5 : ¬ 5 ∣ 4 * 965 + 1) :
    ∃ i j m : ℕ, 965 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 963, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 62, by norm_num⟩
private theorem exists_966 (_h5 : ¬ 5 ∣ 4 * 966 + 1) :
    ∃ i j m : ℕ, 966 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_967 (_h5 : ¬ 5 ∣ 4 * 967 + 1) :
    ∃ i j m : ℕ, 967 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 961, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 62, by norm_num⟩
private theorem exists_968 (_h5 : ¬ 5 ∣ 4 * 968 + 1) :
    ∃ i j m : ℕ, 968 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 966, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 61, by norm_num⟩
private theorem exists_969 (_h5 : ¬ 5 ∣ 4 * 969 + 1) :
    ∃ i j m : ℕ, 969 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 967, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 62, by norm_num⟩
private theorem exists_970 (_h5 : ¬ 5 ∣ 4 * 970 + 1) :
    ∃ i j m : ℕ, 970 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 4, 344, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 36, by norm_num⟩
private theorem exists_971 (_h5 : ¬ 5 ∣ 4 * 971 + 1) :
    ∃ i j m : ℕ, 971 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_972 (_h5 : ¬ 5 ∣ 4 * 972 + 1) :
    ∃ i j m : ℕ, 972 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 970, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 59, by norm_num⟩
private theorem exists_973 (_h5 : ¬ 5 ∣ 4 * 973 + 1) :
    ∃ i j m : ℕ, 973 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 967, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 62, by norm_num⟩
private theorem exists_974 (_h5 : ¬ 5 ∣ 4 * 974 + 1) :
    ∃ i j m : ℕ, 974 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 972, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 60, by norm_num⟩
private theorem exists_975 (_h5 : ¬ 5 ∣ 4 * 975 + 1) :
    ∃ i j m : ℕ, 975 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 973, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 62, by norm_num⟩
private theorem exists_976 (_h5 : ¬ 5 ∣ 4 * 976 + 1) :
    ∃ i j m : ℕ, 976 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_977 (_h5 : ¬ 5 ∣ 4 * 977 + 1) :
    ∃ i j m : ℕ, 977 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 951, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 59, by norm_num⟩
private theorem exists_978 (_h5 : ¬ 5 ∣ 4 * 978 + 1) :
    ∃ i j m : ℕ, 978 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 972, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 60, by norm_num⟩
private theorem exists_979 (_h5 : ¬ 5 ∣ 4 * 979 + 1) :
    ∃ i j m : ℕ, 979 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 973, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 62, by norm_num⟩
private theorem exists_980 (_h5 : ¬ 5 ∣ 4 * 980 + 1) :
    ∃ i j m : ℕ, 980 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 974, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨36, 51, by norm_num⟩
private theorem exists_981 (_h5 : ¬ 5 ∣ 4 * 981 + 1) :
    ∃ i j m : ℕ, 981 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_982 (_h5 : ¬ 5 ∣ 4 * 982 + 1) :
    ∃ i j m : ℕ, 982 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 956, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 60, by norm_num⟩
private theorem exists_983 (_h5 : ¬ 5 ∣ 4 * 983 + 1) :
    ∃ i j m : ℕ, 983 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 981, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 62, by norm_num⟩
private theorem exists_984 (_h5 : ¬ 5 ∣ 4 * 984 + 1) :
    ∃ i j m : ℕ, 984 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 982, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨35, 52, by norm_num⟩
private theorem exists_985 (_h5 : ¬ 5 ∣ 4 * 985 + 1) :
    ∃ i j m : ℕ, 985 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 979, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 61, by norm_num⟩
private theorem exists_986 (_h5 : ¬ 5 ∣ 4 * 986 + 1) :
    ∃ i j m : ℕ, 986 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_987 (_h5 : ¬ 5 ∣ 4 * 987 + 1) :
    ∃ i j m : ℕ, 987 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 981, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 62, by norm_num⟩
private theorem exists_988 (_h5 : ¬ 5 ∣ 4 * 988 + 1) :
    ∃ i j m : ℕ, 988 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 982, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨35, 52, by norm_num⟩
private theorem exists_989 (_h5 : ¬ 5 ∣ 4 * 989 + 1) :
    ∃ i j m : ℕ, 989 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 963, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 62, by norm_num⟩
private theorem exists_990 (_h5 : ¬ 5 ∣ 4 * 990 + 1) :
    ∃ i j m : ℕ, 990 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 864, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨39, 44, by norm_num⟩
private theorem exists_991 (_h5 : ¬ 5 ∣ 4 * 991 + 1) :
    ∃ i j m : ℕ, 991 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_992 (_h5 : ¬ 5 ∣ 4 * 992 + 1) :
    ∃ i j m : ℕ, 992 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 990, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨19, 60, by norm_num⟩
private theorem exists_993 (_h5 : ¬ 5 ∣ 4 * 993 + 1) :
    ∃ i j m : ℕ, 993 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 991, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 62, by norm_num⟩
private theorem exists_994 (_h5 : ¬ 5 ∣ 4 * 994 + 1) :
    ∃ i j m : ℕ, 994 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 992, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 63, by norm_num⟩
private theorem exists_995 (_h5 : ¬ 5 ∣ 4 * 995 + 1) :
    ∃ i j m : ℕ, 995 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 993, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 63, by norm_num⟩
private theorem exists_996 (_h5 : ¬ 5 ∣ 4 * 996 + 1) :
    ∃ i j m : ℕ, 996 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_997 (_h5 : ¬ 5 ∣ 4 * 997 + 1) :
    ∃ i j m : ℕ, 997 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 991, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 62, by norm_num⟩
private theorem exists_998 (_h5 : ¬ 5 ∣ 4 * 998 + 1) :
    ∃ i j m : ℕ, 998 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 996, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 63, by norm_num⟩
private theorem exists_999 (_h5 : ¬ 5 ∣ 4 * 999 + 1) :
    ∃ i j m : ℕ, 999 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 997, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 58, by norm_num⟩
private theorem exists_1000 (_h5 : ¬ 5 ∣ 4 * 1000 + 1) :
    ∃ i j m : ℕ, 1000 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 994, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨16, 61, by norm_num⟩
private theorem exists_1001 (_h5 : ¬ 5 ∣ 4 * 1001 + 1) :
    ∃ i j m : ℕ, 1001 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1002 (_h5 : ¬ 5 ∣ 4 * 1002 + 1) :
    ∃ i j m : ℕ, 1002 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1000, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨40, 49, by norm_num⟩
private theorem exists_1003 (_h5 : ¬ 5 ∣ 4 * 1003 + 1) :
    ∃ i j m : ℕ, 1003 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1001, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 63, by norm_num⟩
private theorem exists_1004 (_h5 : ¬ 5 ∣ 4 * 1004 + 1) :
    ∃ i j m : ℕ, 1004 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 4, 378, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 37, by norm_num⟩
private theorem exists_1005 (_h5 : ¬ 5 ∣ 4 * 1005 + 1) :
    ∃ i j m : ℕ, 1005 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1003, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 62, by norm_num⟩
private theorem exists_1006 (_h5 : ¬ 5 ∣ 4 * 1006 + 1) :
    ∃ i j m : ℕ, 1006 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1007 (_h5 : ¬ 5 ∣ 4 * 1007 + 1) :
    ∃ i j m : ℕ, 1007 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1005, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨39, 50, by norm_num⟩
private theorem exists_1008 (_h5 : ¬ 5 ∣ 4 * 1008 + 1) :
    ∃ i j m : ℕ, 1008 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 982, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨35, 52, by norm_num⟩
private theorem exists_1009 (_h5 : ¬ 5 ∣ 4 * 1009 + 1) :
    ∃ i j m : ℕ, 1009 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1003, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 62, by norm_num⟩
private theorem exists_1010 (_h5 : ¬ 5 ∣ 4 * 1010 + 1) :
    ∃ i j m : ℕ, 1010 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1008, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 63, by norm_num⟩
private theorem exists_1011 (_h5 : ¬ 5 ∣ 4 * 1011 + 1) :
    ∃ i j m : ℕ, 1011 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1012 (_h5 : ¬ 5 ∣ 4 * 1012 + 1) :
    ∃ i j m : ℕ, 1012 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1010, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨21, 60, by norm_num⟩
private theorem exists_1013 (_h5 : ¬ 5 ∣ 4 * 1013 + 1) :
    ∃ i j m : ℕ, 1013 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1011, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 61, by norm_num⟩
private theorem exists_1014 (_h5 : ¬ 5 ∣ 4 * 1014 + 1) :
    ∃ i j m : ℕ, 1014 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1012, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨32, 55, by norm_num⟩
private theorem exists_1015 (_h5 : ¬ 5 ∣ 4 * 1015 + 1) :
    ∃ i j m : ℕ, 1015 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 889, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨34, 49, by norm_num⟩
private theorem exists_1016 (_h5 : ¬ 5 ∣ 4 * 1016 + 1) :
    ∃ i j m : ℕ, 1016 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1017 (_h5 : ¬ 5 ∣ 4 * 1017 + 1) :
    ∃ i j m : ℕ, 1017 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1011, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 61, by norm_num⟩
private theorem exists_1018 (_h5 : ¬ 5 ∣ 4 * 1018 + 1) :
    ∃ i j m : ℕ, 1018 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1012, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨32, 55, by norm_num⟩
private theorem exists_1019 (_h5 : ¬ 5 ∣ 4 * 1019 + 1) :
    ∃ i j m : ℕ, 1019 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1017, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 63, by norm_num⟩
private theorem exists_1020 (_h5 : ¬ 5 ∣ 4 * 1020 + 1) :
    ∃ i j m : ℕ, 1020 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1018, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨37, 52, by norm_num⟩
private theorem exists_1021 (_h5 : ¬ 5 ∣ 4 * 1021 + 1) :
    ∃ i j m : ℕ, 1021 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1022 (_h5 : ¬ 5 ∣ 4 * 1022 + 1) :
    ∃ i j m : ℕ, 1022 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 996, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 63, by norm_num⟩
private theorem exists_1023 (_h5 : ¬ 5 ∣ 4 * 1023 + 1) :
    ∃ i j m : ℕ, 1023 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1017, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 63, by norm_num⟩
private theorem exists_1024 (_h5 : ¬ 5 ∣ 4 * 1024 + 1) :
    ∃ i j m : ℕ, 1024 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1018, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨37, 52, by norm_num⟩
private theorem exists_1025 (_h5 : ¬ 5 ∣ 4 * 1025 + 1) :
    ∃ i j m : ℕ, 1025 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1023, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 58, by norm_num⟩
private theorem exists_1026 (_h5 : ¬ 5 ∣ 4 * 1026 + 1) :
    ∃ i j m : ℕ, 1026 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1027 (_h5 : ¬ 5 ∣ 4 * 1027 + 1) :
    ∃ i j m : ℕ, 1027 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1001, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 63, by norm_num⟩
private theorem exists_1028 (_h5 : ¬ 5 ∣ 4 * 1028 + 1) :
    ∃ i j m : ℕ, 1028 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1026, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 64, by norm_num⟩
private theorem exists_1029 (_h5 : ¬ 5 ∣ 4 * 1029 + 1) :
    ∃ i j m : ℕ, 1029 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1023, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 58, by norm_num⟩
private theorem exists_1030 (_h5 : ¬ 5 ∣ 4 * 1030 + 1) :
    ∃ i j m : ℕ, 1030 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1028, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 63, by norm_num⟩
private theorem exists_1031 (_h5 : ¬ 5 ∣ 4 * 1031 + 1) :
    ∃ i j m : ℕ, 1031 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1032 (_h5 : ¬ 5 ∣ 4 * 1032 + 1) :
    ∃ i j m : ℕ, 1032 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1030, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 64, by norm_num⟩
private theorem exists_1033 (_h5 : ¬ 5 ∣ 4 * 1033 + 1) :
    ∃ i j m : ℕ, 1033 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 4, 407, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 30, by norm_num⟩
private theorem exists_1034 (_h5 : ¬ 5 ∣ 4 * 1034 + 1) :
    ∃ i j m : ℕ, 1034 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1032, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 60, by norm_num⟩
private theorem exists_1035 (_h5 : ¬ 5 ∣ 4 * 1035 + 1) :
    ∃ i j m : ℕ, 1035 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1033, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 62, by norm_num⟩
private theorem exists_1036 (_h5 : ¬ 5 ∣ 4 * 1036 + 1) :
    ∃ i j m : ℕ, 1036 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1037 (_h5 : ¬ 5 ∣ 4 * 1037 + 1) :
    ∃ i j m : ℕ, 1037 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1035, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨35, 54, by norm_num⟩
private theorem exists_1038 (_h5 : ¬ 5 ∣ 4 * 1038 + 1) :
    ∃ i j m : ℕ, 1038 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1036, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 64, by norm_num⟩
private theorem exists_1039 (_h5 : ¬ 5 ∣ 4 * 1039 + 1) :
    ∃ i j m : ℕ, 1039 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1037, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨30, 57, by norm_num⟩
private theorem exists_1040 (_h5 : ¬ 5 ∣ 4 * 1040 + 1) :
    ∃ i j m : ℕ, 1040 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1038, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨43, 48, by norm_num⟩
private theorem exists_1041 (_h5 : ¬ 5 ∣ 4 * 1041 + 1) :
    ∃ i j m : ℕ, 1041 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1042 (_h5 : ¬ 5 ∣ 4 * 1042 + 1) :
    ∃ i j m : ℕ, 1042 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1036, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 64, by norm_num⟩
private theorem exists_1043 (_h5 : ¬ 5 ∣ 4 * 1043 + 1) :
    ∃ i j m : ℕ, 1043 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1041, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 63, by norm_num⟩
private theorem exists_1044 (_h5 : ¬ 5 ∣ 4 * 1044 + 1) :
    ∃ i j m : ℕ, 1044 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1038, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨43, 48, by norm_num⟩
private theorem exists_1045 (_h5 : ¬ 5 ∣ 4 * 1045 + 1) :
    ∃ i j m : ℕ, 1045 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1039, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨26, 59, by norm_num⟩
private theorem exists_1046 (_h5 : ¬ 5 ∣ 4 * 1046 + 1) :
    ∃ i j m : ℕ, 1046 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1047 (_h5 : ¬ 5 ∣ 4 * 1047 + 1) :
    ∃ i j m : ℕ, 1047 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1045, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨34, 55, by norm_num⟩
private theorem exists_1048 (_h5 : ¬ 5 ∣ 4 * 1048 + 1) :
    ∃ i j m : ℕ, 1048 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨1, 1, 1038, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨43, 48, by norm_num⟩
private theorem exists_1049 (_h5 : ¬ 5 ∣ 4 * 1049 + 1) :
    ∃ i j m : ℕ, 1049 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1023, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 58, by norm_num⟩
private theorem exists_1050 (_h5 : ¬ 5 ∣ 4 * 1050 + 1) :
    ∃ i j m : ℕ, 1050 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1044, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 64, by norm_num⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → ¬ 5 ∣ 4 * n + 1 → ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

def H2 : Prop := ∀ n : ℕ, 1050 < n → ¬ 5 ∣ 4 * n + 1 → ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
