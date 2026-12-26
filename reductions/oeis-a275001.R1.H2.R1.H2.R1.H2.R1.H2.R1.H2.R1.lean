import OMAReductions.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275001.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 901 :=
  ⟨5, by norm_num, ![3, 5, 7, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_902 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 902 :=
  ⟨5, by norm_num, ![2, 2, 2, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_903 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 903 :=
  ⟨4, by norm_num, ![2, 3, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_904 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 904 :=
  ⟨5, by norm_num, ![2, 3, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_905 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 905 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_906 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 906 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_907 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 907 :=
  ⟨5, by norm_num, ![2, 2, 3, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_908 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 908 :=
  ⟨4, by norm_num, ![3, 3, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_909 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 909 :=
  ⟨5, by norm_num, ![3, 3, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_910 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 910 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_911 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 911 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_912 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 912 :=
  ⟨5, by norm_num, ![2, 3, 3, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_913 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 913 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_914 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 914 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 7, 17, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_915 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 915 :=
  ⟨3, by norm_num, ![5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_916 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 916 :=
  ⟨4, by norm_num, ![5, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_917 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 917 :=
  ⟨5, by norm_num, ![3, 3, 3, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_918 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 918 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_919 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 919 :=
  ⟨4, by norm_num, ![2, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_920 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 920 :=
  ⟨5, by norm_num, ![2, 5, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_921 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 921 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_922 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 922 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_923 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 923 :=
  ⟨5, by norm_num, ![2, 2, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_924 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 924 :=
  ⟨4, by norm_num, ![3, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_925 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 925 :=
  ⟨5, by norm_num, ![3, 5, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_926 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 926 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_927 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 927 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_928 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 928 :=
  ⟨5, by norm_num, ![2, 3, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_929 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 929 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_930 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 930 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_931 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 931 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_932 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 932 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_933 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 933 :=
  ⟨5, by norm_num, ![3, 3, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_934 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 934 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_935 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 935 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_936 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 936 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_937 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 937 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_938 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 938 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_939 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 939 :=
  ⟨3, by norm_num, ![7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_940 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 940 :=
  ⟨4, by norm_num, ![5, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_941 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 941 :=
  ⟨5, by norm_num, ![5, 5, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_942 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 942 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_943 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 943 :=
  ⟨4, by norm_num, ![2, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_944 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 944 :=
  ⟨5, by norm_num, ![2, 5, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_945 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 945 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_946 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 946 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_947 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 947 :=
  ⟨5, by norm_num, ![2, 2, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_948 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 948 :=
  ⟨4, by norm_num, ![3, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_949 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 949 :=
  ⟨5, by norm_num, ![3, 5, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_950 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 950 :=
  ⟨6, by norm_num, ![3, 5, 5, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_951 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 951 :=
  ⟨6, by norm_num, ![2, 2, 2, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_952 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 952 :=
  ⟨5, by norm_num, ![2, 3, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_953 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 953 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_954 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 954 :=
  ⟨7, by norm_num, ![2, 3, 5, 5, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_955 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 955 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_956 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 956 :=
  ⟨6, by norm_num, ![2, 2, 3, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_957 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 957 :=
  ⟨5, by norm_num, ![3, 3, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_958 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 958 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_959 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 959 :=
  ⟨7, by norm_num, ![3, 3, 5, 5, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_960 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 960 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_961 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 961 :=
  ⟨1, by norm_num, ![31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_962 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 962 :=
  ⟨2, by norm_num, ![11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_963 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 963 :=
  ⟨8, by norm_num, ![2, 3, 3, 5, 5, 5, 5, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_964 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 964 :=
  ⟨4, by norm_num, ![5, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_965 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 965 :=
  ⟨2, by norm_num, ![2, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_966 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 966 :=
  ⟨3, by norm_num, ![2, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_967 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 967 :=
  ⟨7, by norm_num, ![3, 3, 3, 5, 5, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_968 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 968 :=
  ⟨5, by norm_num, ![2, 5, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_969 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 969 :=
  ⟨3, by norm_num, ![2, 2, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_970 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 970 :=
  ⟨2, by norm_num, ![3, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_971 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 971 :=
  ⟨3, by norm_num, ![3, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_972 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 972 :=
  ⟨6, by norm_num, ![2, 2, 5, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_973 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 973 :=
  ⟨4, by norm_num, ![2, 2, 2, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_974 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 974 :=
  ⟨3, by norm_num, ![2, 3, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_975 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 975 :=
  ⟨4, by norm_num, ![2, 3, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_976 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 976 :=
  ⟨7, by norm_num, ![2, 2, 2, 5, 7, 7, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_977 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 977 :=
  ⟨5, by norm_num, ![2, 2, 2, 2, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_978 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 978 :=
  ⟨4, by norm_num, ![2, 2, 3, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_979 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 979 :=
  ⟨3, by norm_num, ![3, 3, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_980 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 980 :=
  ⟨4, by norm_num, ![3, 3, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_981 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 981 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 2, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_982 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 982 :=
  ⟨5, by norm_num, ![2, 2, 2, 3, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_983 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 983 :=
  ⟨4, by norm_num, ![2, 3, 3, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_984 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 984 :=
  ⟨5, by norm_num, ![2, 3, 3, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_985 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 985 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 2, 2, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_986 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 986 :=
  ⟨2, by norm_num, ![5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_987 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 987 :=
  ⟨3, by norm_num, ![5, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_988 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 988 :=
  ⟨4, by norm_num, ![3, 3, 3, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_989 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 989 :=
  ⟨5, by norm_num, ![3, 3, 3, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_990 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 990 :=
  ⟨3, by norm_num, ![2, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_991 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 991 :=
  ⟨4, by norm_num, ![2, 5, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_992 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 992 :=
  ⟨5, by norm_num, ![2, 3, 3, 3, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_993 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 993 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_994 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 994 :=
  ⟨4, by norm_num, ![2, 2, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_995 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 995 :=
  ⟨3, by norm_num, ![3, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_996 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 996 :=
  ⟨4, by norm_num, ![3, 5, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_997 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 997 :=
  ⟨5, by norm_num, ![3, 3, 3, 3, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_998 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 998 :=
  ⟨5, by norm_num, ![2, 2, 2, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_999 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 999 :=
  ⟨4, by norm_num, ![2, 3, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1000 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1000 :=
  ⟨5, by norm_num, ![2, 3, 5, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1001 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1001 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 3, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1002 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1002 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1003 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1003 :=
  ⟨5, by norm_num, ![2, 2, 3, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1004 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1004 :=
  ⟨4, by norm_num, ![3, 3, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1005 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1005 :=
  ⟨5, by norm_num, ![3, 3, 5, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1006 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1006 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 3, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1007 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1007 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1008 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1008 :=
  ⟨5, by norm_num, ![2, 3, 3, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1009 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1009 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1010 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1010 :=
  ⟨2, by norm_num, ![7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1011 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1011 :=
  ⟨3, by norm_num, ![5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1012 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1012 :=
  ⟨4, by norm_num, ![5, 5, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1013 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1013 :=
  ⟨5, by norm_num, ![3, 3, 3, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1014 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1014 :=
  ⟨3, by norm_num, ![2, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1015 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1015 :=
  ⟨4, by norm_num, ![2, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1016 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1016 :=
  ⟨5, by norm_num, ![2, 5, 5, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1017 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1017 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1018 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1018 :=
  ⟨4, by norm_num, ![2, 2, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1019 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1019 :=
  ⟨3, by norm_num, ![3, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1020 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1020 :=
  ⟨4, by norm_num, ![3, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1021 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1021 :=
  ⟨5, by norm_num, ![3, 5, 5, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1022 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1022 :=
  ⟨5, by norm_num, ![2, 2, 2, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1023 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1023 :=
  ⟨4, by norm_num, ![2, 3, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1024 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1024 :=
  ⟨5, by norm_num, ![2, 3, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1025 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1025 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1026 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1026 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1027 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1027 :=
  ⟨5, by norm_num, ![2, 2, 3, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1028 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1028 :=
  ⟨4, by norm_num, ![3, 3, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1029 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1029 :=
  ⟨5, by norm_num, ![3, 3, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1030 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1030 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1031 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1031 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1032 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1032 :=
  ⟨5, by norm_num, ![2, 3, 3, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1033 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1033 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1034 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1034 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 11, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1035 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1035 :=
  ⟨3, by norm_num, ![5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1036 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1036 :=
  ⟨4, by norm_num, ![5, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1037 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1037 :=
  ⟨5, by norm_num, ![3, 3, 3, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1038 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1038 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1039 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1039 :=
  ⟨4, by norm_num, ![2, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1040 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1040 :=
  ⟨5, by norm_num, ![2, 5, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1041 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1041 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1042 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1042 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1043 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1043 :=
  ⟨5, by norm_num, ![2, 2, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1044 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1044 :=
  ⟨4, by norm_num, ![3, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1045 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1045 :=
  ⟨5, by norm_num, ![3, 5, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1046 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1046 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1047 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1047 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1048 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1048 :=
  ⟨5, by norm_num, ![2, 3, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1049 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1049 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1050 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1050 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1050 < n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
