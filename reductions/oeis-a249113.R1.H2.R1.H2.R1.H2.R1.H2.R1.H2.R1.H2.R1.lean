import OMAReductions.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a249113.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1070 (cases in [921, 1070]). -/

namespace OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_921 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (921 + k₁ * (k₁ + 1) / 2).Prime ∧ (921 + k₂ * (k₂ + 1) / 2).Prime ∧ (921 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨28, 40, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (922 + k₁ * (k₁ + 1) / 2).Prime ∧ (922 + k₂ * (k₂ + 1) / 2).Prime ∧ (922 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (923 + k₁ * (k₁ + 1) / 2).Prime ∧ (923 + k₂ * (k₂ + 1) / 2).Prime ∧ (923 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 24, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (924 + k₁ * (k₁ + 1) / 2).Prime ∧ (924 + k₂ * (k₂ + 1) / 2).Prime ∧ (924 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 37, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (925 + k₁ * (k₁ + 1) / 2).Prime ∧ (925 + k₂ * (k₂ + 1) / 2).Prime ∧ (925 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (926 + k₁ * (k₁ + 1) / 2).Prime ∧ (926 + k₂ * (k₂ + 1) / 2).Prime ∧ (926 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (927 + k₁ * (k₁ + 1) / 2).Prime ∧ (927 + k₂ * (k₂ + 1) / 2).Prime ∧ (927 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (928 + k₁ * (k₁ + 1) / 2).Prime ∧ (928 + k₂ * (k₂ + 1) / 2).Prime ∧ (928 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (929 + k₁ * (k₁ + 1) / 2).Prime ∧ (929 + k₂ * (k₂ + 1) / 2).Prime ∧ (929 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 24, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (930 + k₁ * (k₁ + 1) / 2).Prime ∧ (930 + k₂ * (k₂ + 1) / 2).Prime ∧ (930 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 46, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (931 + k₁ * (k₁ + 1) / 2).Prime ∧ (931 + k₂ * (k₂ + 1) / 2).Prime ∧ (931 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (932 + k₁ * (k₁ + 1) / 2).Prime ∧ (932 + k₂ * (k₂ + 1) / 2).Prime ∧ (932 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (933 + k₁ * (k₁ + 1) / 2).Prime ∧ (933 + k₂ * (k₂ + 1) / 2).Prime ∧ (933 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 19, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (934 + k₁ * (k₁ + 1) / 2).Prime ∧ (934 + k₂ * (k₂ + 1) / 2).Prime ∧ (934 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (935 + k₁ * (k₁ + 1) / 2).Prime ∧ (935 + k₂ * (k₂ + 1) / 2).Prime ∧ (935 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (936 + k₁ * (k₁ + 1) / 2).Prime ∧ (936 + k₂ * (k₂ + 1) / 2).Prime ∧ (936 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (937 + k₁ * (k₁ + 1) / 2).Prime ∧ (937 + k₂ * (k₂ + 1) / 2).Prime ∧ (937 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 23, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (938 + k₁ * (k₁ + 1) / 2).Prime ∧ (938 + k₂ * (k₂ + 1) / 2).Prime ∧ (938 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (939 + k₁ * (k₁ + 1) / 2).Prime ∧ (939 + k₂ * (k₂ + 1) / 2).Prime ∧ (939 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (940 + k₁ * (k₁ + 1) / 2).Prime ∧ (940 + k₂ * (k₂ + 1) / 2).Prime ∧ (940 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (941 + k₁ * (k₁ + 1) / 2).Prime ∧ (941 + k₂ * (k₂ + 1) / 2).Prime ∧ (941 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (942 + k₁ * (k₁ + 1) / 2).Prime ∧ (942 + k₂ * (k₂ + 1) / 2).Prime ∧ (942 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (943 + k₁ * (k₁ + 1) / 2).Prime ∧ (943 + k₂ * (k₂ + 1) / 2).Prime ∧ (943 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (944 + k₁ * (k₁ + 1) / 2).Prime ∧ (944 + k₂ * (k₂ + 1) / 2).Prime ∧ (944 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (945 + k₁ * (k₁ + 1) / 2).Prime ∧ (945 + k₂ * (k₂ + 1) / 2).Prime ∧ (945 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨88, 103, 148, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (946 + k₁ * (k₁ + 1) / 2).Prime ∧ (946 + k₂ * (k₂ + 1) / 2).Prime ∧ (946 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (947 + k₁ * (k₁ + 1) / 2).Prime ∧ (947 + k₂ * (k₂ + 1) / 2).Prime ∧ (947 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (948 + k₁ * (k₁ + 1) / 2).Prime ∧ (948 + k₂ * (k₂ + 1) / 2).Prime ∧ (948 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (949 + k₁ * (k₁ + 1) / 2).Prime ∧ (949 + k₂ * (k₂ + 1) / 2).Prime ∧ (949 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 15, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (950 + k₁ * (k₁ + 1) / 2).Prime ∧ (950 + k₂ * (k₂ + 1) / 2).Prime ∧ (950 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (951 + k₁ * (k₁ + 1) / 2).Prime ∧ (951 + k₂ * (k₂ + 1) / 2).Prime ∧ (951 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 31, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (952 + k₁ * (k₁ + 1) / 2).Prime ∧ (952 + k₂ * (k₂ + 1) / 2).Prime ∧ (952 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (953 + k₁ * (k₁ + 1) / 2).Prime ∧ (953 + k₂ * (k₂ + 1) / 2).Prime ∧ (953 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (954 + k₁ * (k₁ + 1) / 2).Prime ∧ (954 + k₂ * (k₂ + 1) / 2).Prime ∧ (954 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (955 + k₁ * (k₁ + 1) / 2).Prime ∧ (955 + k₂ * (k₂ + 1) / 2).Prime ∧ (955 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (956 + k₁ * (k₁ + 1) / 2).Prime ∧ (956 + k₂ * (k₂ + 1) / 2).Prime ∧ (956 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (957 + k₁ * (k₁ + 1) / 2).Prime ∧ (957 + k₂ * (k₂ + 1) / 2).Prime ∧ (957 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (958 + k₁ * (k₁ + 1) / 2).Prime ∧ (958 + k₂ * (k₂ + 1) / 2).Prime ∧ (958 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (959 + k₁ * (k₁ + 1) / 2).Prime ∧ (959 + k₂ * (k₂ + 1) / 2).Prime ∧ (959 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨24, 32, 44, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (960 + k₁ * (k₁ + 1) / 2).Prime ∧ (960 + k₂ * (k₂ + 1) / 2).Prime ∧ (960 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (961 + k₁ * (k₁ + 1) / 2).Prime ∧ (961 + k₂ * (k₂ + 1) / 2).Prime ∧ (961 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (962 + k₁ * (k₁ + 1) / 2).Prime ∧ (962 + k₂ * (k₂ + 1) / 2).Prime ∧ (962 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (963 + k₁ * (k₁ + 1) / 2).Prime ∧ (963 + k₂ * (k₂ + 1) / 2).Prime ∧ (963 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (964 + k₁ * (k₁ + 1) / 2).Prime ∧ (964 + k₂ * (k₂ + 1) / 2).Prime ∧ (964 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (965 + k₁ * (k₁ + 1) / 2).Prime ∧ (965 + k₂ * (k₂ + 1) / 2).Prime ∧ (965 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (966 + k₁ * (k₁ + 1) / 2).Prime ∧ (966 + k₂ * (k₂ + 1) / 2).Prime ∧ (966 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (967 + k₁ * (k₁ + 1) / 2).Prime ∧ (967 + k₂ * (k₂ + 1) / 2).Prime ∧ (967 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (968 + k₁ * (k₁ + 1) / 2).Prime ∧ (968 + k₂ * (k₂ + 1) / 2).Prime ∧ (968 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (969 + k₁ * (k₁ + 1) / 2).Prime ∧ (969 + k₂ * (k₂ + 1) / 2).Prime ∧ (969 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 40, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (970 + k₁ * (k₁ + 1) / 2).Prime ∧ (970 + k₂ * (k₂ + 1) / 2).Prime ∧ (970 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (971 + k₁ * (k₁ + 1) / 2).Prime ∧ (971 + k₂ * (k₂ + 1) / 2).Prime ∧ (971 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (972 + k₁ * (k₁ + 1) / 2).Prime ∧ (972 + k₂ * (k₂ + 1) / 2).Prime ∧ (972 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (973 + k₁ * (k₁ + 1) / 2).Prime ∧ (973 + k₂ * (k₂ + 1) / 2).Prime ∧ (973 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (974 + k₁ * (k₁ + 1) / 2).Prime ∧ (974 + k₂ * (k₂ + 1) / 2).Prime ∧ (974 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (975 + k₁ * (k₁ + 1) / 2).Prime ∧ (975 + k₂ * (k₂ + 1) / 2).Prime ∧ (975 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨28, 31, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (976 + k₁ * (k₁ + 1) / 2).Prime ∧ (976 + k₂ * (k₂ + 1) / 2).Prime ∧ (976 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (977 + k₁ * (k₁ + 1) / 2).Prime ∧ (977 + k₂ * (k₂ + 1) / 2).Prime ∧ (977 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (978 + k₁ * (k₁ + 1) / 2).Prime ∧ (978 + k₂ * (k₂ + 1) / 2).Prime ∧ (978 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (979 + k₁ * (k₁ + 1) / 2).Prime ∧ (979 + k₂ * (k₂ + 1) / 2).Prime ∧ (979 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨24, 35, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (980 + k₁ * (k₁ + 1) / 2).Prime ∧ (980 + k₂ * (k₂ + 1) / 2).Prime ∧ (980 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 18, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (981 + k₁ * (k₁ + 1) / 2).Prime ∧ (981 + k₂ * (k₂ + 1) / 2).Prime ∧ (981 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (982 + k₁ * (k₁ + 1) / 2).Prime ∧ (982 + k₂ * (k₂ + 1) / 2).Prime ∧ (982 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (983 + k₁ * (k₁ + 1) / 2).Prime ∧ (983 + k₂ * (k₂ + 1) / 2).Prime ∧ (983 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (984 + k₁ * (k₁ + 1) / 2).Prime ∧ (984 + k₂ * (k₂ + 1) / 2).Prime ∧ (984 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (985 + k₁ * (k₁ + 1) / 2).Prime ∧ (985 + k₂ * (k₂ + 1) / 2).Prime ∧ (985 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (986 + k₁ * (k₁ + 1) / 2).Prime ∧ (986 + k₂ * (k₂ + 1) / 2).Prime ∧ (986 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 14, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (987 + k₁ * (k₁ + 1) / 2).Prime ∧ (987 + k₂ * (k₂ + 1) / 2).Prime ∧ (987 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (988 + k₁ * (k₁ + 1) / 2).Prime ∧ (988 + k₂ * (k₂ + 1) / 2).Prime ∧ (988 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (989 + k₁ * (k₁ + 1) / 2).Prime ∧ (989 + k₂ * (k₂ + 1) / 2).Prime ∧ (989 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 24, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (990 + k₁ * (k₁ + 1) / 2).Prime ∧ (990 + k₂ * (k₂ + 1) / 2).Prime ∧ (990 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 37, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (991 + k₁ * (k₁ + 1) / 2).Prime ∧ (991 + k₂ * (k₂ + 1) / 2).Prime ∧ (991 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (992 + k₁ * (k₁ + 1) / 2).Prime ∧ (992 + k₂ * (k₂ + 1) / 2).Prime ∧ (992 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 14, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (993 + k₁ * (k₁ + 1) / 2).Prime ∧ (993 + k₂ * (k₂ + 1) / 2).Prime ∧ (993 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (994 + k₁ * (k₁ + 1) / 2).Prime ∧ (994 + k₂ * (k₂ + 1) / 2).Prime ∧ (994 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (995 + k₁ * (k₁ + 1) / 2).Prime ∧ (995 + k₂ * (k₂ + 1) / 2).Prime ∧ (995 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (996 + k₁ * (k₁ + 1) / 2).Prime ∧ (996 + k₂ * (k₂ + 1) / 2).Prime ∧ (996 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (997 + k₁ * (k₁ + 1) / 2).Prime ∧ (997 + k₂ * (k₂ + 1) / 2).Prime ∧ (997 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (998 + k₁ * (k₁ + 1) / 2).Prime ∧ (998 + k₂ * (k₂ + 1) / 2).Prime ∧ (998 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (999 + k₁ * (k₁ + 1) / 2).Prime ∧ (999 + k₂ * (k₂ + 1) / 2).Prime ∧ (999 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 52, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1000 + k₁ * (k₁ + 1) / 2).Prime ∧ (1000 + k₂ * (k₂ + 1) / 2).Prime ∧ (1000 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1001 + k₁ * (k₁ + 1) / 2).Prime ∧ (1001 + k₂ * (k₂ + 1) / 2).Prime ∧ (1001 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨23, 24, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1002 + k₁ * (k₁ + 1) / 2).Prime ∧ (1002 + k₂ * (k₂ + 1) / 2).Prime ∧ (1002 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1003 + k₁ * (k₁ + 1) / 2).Prime ∧ (1003 + k₂ * (k₂ + 1) / 2).Prime ∧ (1003 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1004 + k₁ * (k₁ + 1) / 2).Prime ∧ (1004 + k₂ * (k₂ + 1) / 2).Prime ∧ (1004 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1005 + k₁ * (k₁ + 1) / 2).Prime ∧ (1005 + k₂ * (k₂ + 1) / 2).Prime ∧ (1005 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 43, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1006 + k₁ * (k₁ + 1) / 2).Prime ∧ (1006 + k₂ * (k₂ + 1) / 2).Prime ∧ (1006 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1007 + k₁ * (k₁ + 1) / 2).Prime ∧ (1007 + k₂ * (k₂ + 1) / 2).Prime ∧ (1007 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 20, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1008 + k₁ * (k₁ + 1) / 2).Prime ∧ (1008 + k₂ * (k₂ + 1) / 2).Prime ∧ (1008 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1009 + k₁ * (k₁ + 1) / 2).Prime ∧ (1009 + k₂ * (k₂ + 1) / 2).Prime ∧ (1009 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1010 + k₁ * (k₁ + 1) / 2).Prime ∧ (1010 + k₂ * (k₂ + 1) / 2).Prime ∧ (1010 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1011 + k₁ * (k₁ + 1) / 2).Prime ∧ (1011 + k₂ * (k₂ + 1) / 2).Prime ∧ (1011 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1012 + k₁ * (k₁ + 1) / 2).Prime ∧ (1012 + k₂ * (k₂ + 1) / 2).Prime ∧ (1012 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1013 + k₁ * (k₁ + 1) / 2).Prime ∧ (1013 + k₂ * (k₂ + 1) / 2).Prime ∧ (1013 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1014 + k₁ * (k₁ + 1) / 2).Prime ∧ (1014 + k₂ * (k₂ + 1) / 2).Prime ∧ (1014 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 34, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1015 + k₁ * (k₁ + 1) / 2).Prime ∧ (1015 + k₂ * (k₂ + 1) / 2).Prime ∧ (1015 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1016 + k₁ * (k₁ + 1) / 2).Prime ∧ (1016 + k₂ * (k₂ + 1) / 2).Prime ∧ (1016 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1017 + k₁ * (k₁ + 1) / 2).Prime ∧ (1017 + k₂ * (k₂ + 1) / 2).Prime ∧ (1017 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 28, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1018 + k₁ * (k₁ + 1) / 2).Prime ∧ (1018 + k₂ * (k₂ + 1) / 2).Prime ∧ (1018 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1019 + k₁ * (k₁ + 1) / 2).Prime ∧ (1019 + k₂ * (k₂ + 1) / 2).Prime ∧ (1019 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 20, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1020 + k₁ * (k₁ + 1) / 2).Prime ∧ (1020 + k₂ * (k₂ + 1) / 2).Prime ∧ (1020 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 37, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1021 + k₁ * (k₁ + 1) / 2).Prime ∧ (1021 + k₂ * (k₂ + 1) / 2).Prime ∧ (1021 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1022 + k₁ * (k₁ + 1) / 2).Prime ∧ (1022 + k₂ * (k₂ + 1) / 2).Prime ∧ (1022 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨18, 26, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1023 + k₁ * (k₁ + 1) / 2).Prime ∧ (1023 + k₂ * (k₂ + 1) / 2).Prime ∧ (1023 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1024 + k₁ * (k₁ + 1) / 2).Prime ∧ (1024 + k₂ * (k₂ + 1) / 2).Prime ∧ (1024 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1025 + k₁ * (k₁ + 1) / 2).Prime ∧ (1025 + k₂ * (k₂ + 1) / 2).Prime ∧ (1025 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1026 + k₁ * (k₁ + 1) / 2).Prime ∧ (1026 + k₂ * (k₂ + 1) / 2).Prime ∧ (1026 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1027 + k₁ * (k₁ + 1) / 2).Prime ∧ (1027 + k₂ * (k₂ + 1) / 2).Prime ∧ (1027 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1028 + k₁ * (k₁ + 1) / 2).Prime ∧ (1028 + k₂ * (k₂ + 1) / 2).Prime ∧ (1028 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1029 + k₁ * (k₁ + 1) / 2).Prime ∧ (1029 + k₂ * (k₂ + 1) / 2).Prime ∧ (1029 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 64, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1030 + k₁ * (k₁ + 1) / 2).Prime ∧ (1030 + k₂ * (k₂ + 1) / 2).Prime ∧ (1030 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1031 + k₁ * (k₁ + 1) / 2).Prime ∧ (1031 + k₂ * (k₂ + 1) / 2).Prime ∧ (1031 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1032 + k₁ * (k₁ + 1) / 2).Prime ∧ (1032 + k₂ * (k₂ + 1) / 2).Prime ∧ (1032 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1033 + k₁ * (k₁ + 1) / 2).Prime ∧ (1033 + k₂ * (k₂ + 1) / 2).Prime ∧ (1033 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1034 + k₁ * (k₁ + 1) / 2).Prime ∧ (1034 + k₂ * (k₂ + 1) / 2).Prime ∧ (1034 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 17, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1035 + k₁ * (k₁ + 1) / 2).Prime ∧ (1035 + k₂ * (k₂ + 1) / 2).Prime ∧ (1035 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1036 + k₁ * (k₁ + 1) / 2).Prime ∧ (1036 + k₂ * (k₂ + 1) / 2).Prime ∧ (1036 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1037 + k₁ * (k₁ + 1) / 2).Prime ∧ (1037 + k₂ * (k₂ + 1) / 2).Prime ∧ (1037 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 35, 44, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1038 + k₁ * (k₁ + 1) / 2).Prime ∧ (1038 + k₂ * (k₂ + 1) / 2).Prime ∧ (1038 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1039 + k₁ * (k₁ + 1) / 2).Prime ∧ (1039 + k₂ * (k₂ + 1) / 2).Prime ∧ (1039 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 12, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1040 + k₁ * (k₁ + 1) / 2).Prime ∧ (1040 + k₂ * (k₂ + 1) / 2).Prime ∧ (1040 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 17, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1041 + k₁ * (k₁ + 1) / 2).Prime ∧ (1041 + k₂ * (k₂ + 1) / 2).Prime ∧ (1041 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1042 + k₁ * (k₁ + 1) / 2).Prime ∧ (1042 + k₂ * (k₂ + 1) / 2).Prime ∧ (1042 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1043 + k₁ * (k₁ + 1) / 2).Prime ∧ (1043 + k₂ * (k₂ + 1) / 2).Prime ∧ (1043 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1044 + k₁ * (k₁ + 1) / 2).Prime ∧ (1044 + k₂ * (k₂ + 1) / 2).Prime ∧ (1044 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 37, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1045 + k₁ * (k₁ + 1) / 2).Prime ∧ (1045 + k₂ * (k₂ + 1) / 2).Prime ∧ (1045 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1046 + k₁ * (k₁ + 1) / 2).Prime ∧ (1046 + k₂ * (k₂ + 1) / 2).Prime ∧ (1046 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1047 + k₁ * (k₁ + 1) / 2).Prime ∧ (1047 + k₂ * (k₂ + 1) / 2).Prime ∧ (1047 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1048 + k₁ * (k₁ + 1) / 2).Prime ∧ (1048 + k₂ * (k₂ + 1) / 2).Prime ∧ (1048 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1049 + k₁ * (k₁ + 1) / 2).Prime ∧ (1049 + k₂ * (k₂ + 1) / 2).Prime ∧ (1049 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨20, 27, 44, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1050 + k₁ * (k₁ + 1) / 2).Prime ∧ (1050 + k₂ * (k₂ + 1) / 2).Prime ∧ (1050 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1051 + k₁ * (k₁ + 1) / 2).Prime ∧ (1051 + k₂ * (k₂ + 1) / 2).Prime ∧ (1051 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1052 + k₁ * (k₁ + 1) / 2).Prime ∧ (1052 + k₂ * (k₂ + 1) / 2).Prime ∧ (1052 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 18, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1053 + k₁ * (k₁ + 1) / 2).Prime ∧ (1053 + k₂ * (k₂ + 1) / 2).Prime ∧ (1053 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1054 + k₁ * (k₁ + 1) / 2).Prime ∧ (1054 + k₂ * (k₂ + 1) / 2).Prime ∧ (1054 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 10, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1055 + k₁ * (k₁ + 1) / 2).Prime ∧ (1055 + k₂ * (k₂ + 1) / 2).Prime ∧ (1055 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1056 + k₁ * (k₁ + 1) / 2).Prime ∧ (1056 + k₂ * (k₂ + 1) / 2).Prime ∧ (1056 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 37, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1057 + k₁ * (k₁ + 1) / 2).Prime ∧ (1057 + k₂ * (k₂ + 1) / 2).Prime ∧ (1057 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1058 + k₁ * (k₁ + 1) / 2).Prime ∧ (1058 + k₂ * (k₂ + 1) / 2).Prime ∧ (1058 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1059 + k₁ * (k₁ + 1) / 2).Prime ∧ (1059 + k₂ * (k₂ + 1) / 2).Prime ∧ (1059 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1060 + k₁ * (k₁ + 1) / 2).Prime ∧ (1060 + k₂ * (k₂ + 1) / 2).Prime ∧ (1060 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1061 + k₁ * (k₁ + 1) / 2).Prime ∧ (1061 + k₂ * (k₂ + 1) / 2).Prime ∧ (1061 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1062 + k₁ * (k₁ + 1) / 2).Prime ∧ (1062 + k₂ * (k₂ + 1) / 2).Prime ∧ (1062 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1063 + k₁ * (k₁ + 1) / 2).Prime ∧ (1063 + k₂ * (k₂ + 1) / 2).Prime ∧ (1063 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1064 + k₁ * (k₁ + 1) / 2).Prime ∧ (1064 + k₂ * (k₂ + 1) / 2).Prime ∧ (1064 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 17, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1065 + k₁ * (k₁ + 1) / 2).Prime ∧ (1065 + k₂ * (k₂ + 1) / 2).Prime ∧ (1065 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1066 + k₁ * (k₁ + 1) / 2).Prime ∧ (1066 + k₂ * (k₂ + 1) / 2).Prime ∧ (1066 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1067 + k₁ * (k₁ + 1) / 2).Prime ∧ (1067 + k₂ * (k₂ + 1) / 2).Prime ∧ (1067 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1068 + k₁ * (k₁ + 1) / 2).Prime ∧ (1068 + k₂ * (k₂ + 1) / 2).Prime ∧ (1068 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1069 + k₁ * (k₁ + 1) / 2).Prime ∧ (1069 + k₂ * (k₂ + 1) / 2).Prime ∧ (1069 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1070 + k₁ * (k₁ + 1) / 2).Prime ∧ (1070 + k₂ * (k₂ + 1) / 2).Prime ∧ (1070 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 17, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_921_945 (n : ℕ) (hlo : 921 ≤ n) (hhi : n ≤ 945) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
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
private theorem block_946_970 (n : ℕ) (hlo : 946 ≤ n) (hhi : n ≤ 970) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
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
private theorem block_971_995 (n : ℕ) (hlo : 971 ≤ n) (hhi : n ≤ 995) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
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
private theorem block_996_1020 (n : ℕ) (hlo : 996 ≤ n) (hhi : n ≤ 1020) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000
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
private theorem block_1021_1045 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1045) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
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
private theorem block_1046_1070 (n : ℕ) (hlo : 1046 ≤ n) (hhi : n ≤ 1070) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070

private theorem of_range (n : ℕ) (hlo : 921 ≤ n) (hN : n ≤ 1070) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  rcases Nat.lt_or_ge n 946 with h946 | h946
  · exact block_921_945 n hlo (Nat.lt_succ_iff.mp h946) h0
  rcases Nat.lt_or_ge n 971 with h971 | h971
  · exact block_946_970 n h946 (Nat.lt_succ_iff.mp h971) h0
  rcases Nat.lt_or_ge n 996 with h996 | h996
  · exact block_971_995 n h971 (Nat.lt_succ_iff.mp h996) h0
  rcases Nat.lt_or_ge n 1021 with h1021 | h1021
  · exact block_996_1020 n h996 (Nat.lt_succ_iff.mp h1021) h0
  rcases Nat.lt_or_ge n 1046 with h1046 | h1046
  · exact block_1021_1045 n h1021 (Nat.lt_succ_iff.mp h1046) h0
  exact block_1046_1070 n h1046 hN h0

def H1 : Prop := ∀ n : ℕ, 920 < n → n ≤ 1070 → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

def H2 : Prop := ∀ n : ℕ, 1070 < n → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 921 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1070
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
