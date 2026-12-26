import OMAReductions.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA103151.conjecture.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1001050 (cases in [1000901, 1001050]). -/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1000901 : ∃ u v : ℕ, u + v + 1 = 1000901 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000896, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000902 : ∃ u v : ℕ, u + v + 1 = 1000902 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000903 : ∃ u v : ℕ, u + v + 1 = 1000903 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000896, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000904 : ∃ u v : ℕ, u + v + 1 = 1000904 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000896, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000905 : ∃ u v : ℕ, u + v + 1 = 1000905 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000896, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000906 : ∃ u v : ℕ, u + v + 1 = 1000906 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000896, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000907 : ∃ u v : ℕ, u + v + 1 = 1000907 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000908 : ∃ u v : ℕ, u + v + 1 = 1000908 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000896, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000909 : ∃ u v : ℕ, u + v + 1 = 1000909 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000910 : ∃ u v : ℕ, u + v + 1 = 1000910 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000896, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000911 : ∃ u v : ℕ, u + v + 1 = 1000911 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000896, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000912 : ∃ u v : ℕ, u + v + 1 = 1000912 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000913 : ∃ u v : ℕ, u + v + 1 = 1000913 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000912, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000914 : ∃ u v : ℕ, u + v + 1 = 1000914 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000915 : ∃ u v : ℕ, u + v + 1 = 1000915 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000916 : ∃ u v : ℕ, u + v + 1 = 1000916 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000917 : ∃ u v : ℕ, u + v + 1 = 1000917 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000918 : ∃ u v : ℕ, u + v + 1 = 1000918 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000919 : ∃ u v : ℕ, u + v + 1 = 1000919 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000912, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000920 : ∃ u v : ℕ, u + v + 1 = 1000920 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000921 : ∃ u v : ℕ, u + v + 1 = 1000921 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000920, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000922 : ∃ u v : ℕ, u + v + 1 = 1000922 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000920, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000923 : ∃ u v : ℕ, u + v + 1 = 1000923 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000920, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000924 : ∃ u v : ℕ, u + v + 1 = 1000924 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000920, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000925 : ∃ u v : ℕ, u + v + 1 = 1000925 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000920, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000926 : ∃ u v : ℕ, u + v + 1 = 1000926 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000912, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000927 : ∃ u v : ℕ, u + v + 1 = 1000927 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000920, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000928 : ∃ u v : ℕ, u + v + 1 = 1000928 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000920, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000929 : ∃ u v : ℕ, u + v + 1 = 1000929 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000928, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000930 : ∃ u v : ℕ, u + v + 1 = 1000930 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000928, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000931 : ∃ u v : ℕ, u + v + 1 = 1000931 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000928, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000932 : ∃ u v : ℕ, u + v + 1 = 1000932 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000928, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000933 : ∃ u v : ℕ, u + v + 1 = 1000933 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000928, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000934 : ∃ u v : ℕ, u + v + 1 = 1000934 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000935 : ∃ u v : ℕ, u + v + 1 = 1000935 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000936 : ∃ u v : ℕ, u + v + 1 = 1000936 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000935, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000937 : ∃ u v : ℕ, u + v + 1 = 1000937 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000935, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000938 : ∃ u v : ℕ, u + v + 1 = 1000938 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000935, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000939 : ∃ u v : ℕ, u + v + 1 = 1000939 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000935, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000940 : ∃ u v : ℕ, u + v + 1 = 1000940 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000935, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000941 : ∃ u v : ℕ, u + v + 1 = 1000941 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000942 : ∃ u v : ℕ, u + v + 1 = 1000942 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000935, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000943 : ∃ u v : ℕ, u + v + 1 = 1000943 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000935, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000944 : ∃ u v : ℕ, u + v + 1 = 1000944 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000945 : ∃ u v : ℕ, u + v + 1 = 1000945 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000946 : ∃ u v : ℕ, u + v + 1 = 1000946 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000947 : ∃ u v : ℕ, u + v + 1 = 1000947 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000948 : ∃ u v : ℕ, u + v + 1 = 1000948 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000949 : ∃ u v : ℕ, u + v + 1 = 1000949 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000950 : ∃ u v : ℕ, u + v + 1 = 1000950 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000951 : ∃ u v : ℕ, u + v + 1 = 1000951 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000952 : ∃ u v : ℕ, u + v + 1 = 1000952 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000953 : ∃ u v : ℕ, u + v + 1 = 1000953 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000954 : ∃ u v : ℕ, u + v + 1 = 1000954 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000955 : ∃ u v : ℕ, u + v + 1 = 1000955 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000956 : ∃ u v : ℕ, u + v + 1 = 1000956 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000957 : ∃ u v : ℕ, u + v + 1 = 1000957 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000958 : ∃ u v : ℕ, u + v + 1 = 1000958 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000959 : ∃ u v : ℕ, u + v + 1 = 1000959 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000960 : ∃ u v : ℕ, u + v + 1 = 1000960 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000961 : ∃ u v : ℕ, u + v + 1 = 1000961 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000962 : ∃ u v : ℕ, u + v + 1 = 1000962 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000963 : ∃ u v : ℕ, u + v + 1 = 1000963 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨27, 1000935, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000964 : ∃ u v : ℕ, u + v + 1 = 1000964 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000965 : ∃ u v : ℕ, u + v + 1 = 1000965 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000966 : ∃ u v : ℕ, u + v + 1 = 1000966 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000967 : ∃ u v : ℕ, u + v + 1 = 1000967 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨31, 1000935, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000968 : ∃ u v : ℕ, u + v + 1 = 1000968 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000969 : ∃ u v : ℕ, u + v + 1 = 1000969 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000970 : ∃ u v : ℕ, u + v + 1 = 1000970 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000971 : ∃ u v : ℕ, u + v + 1 = 1000971 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000972 : ∃ u v : ℕ, u + v + 1 = 1000972 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000973 : ∃ u v : ℕ, u + v + 1 = 1000973 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨29, 1000943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000974 : ∃ u v : ℕ, u + v + 1 = 1000974 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000975 : ∃ u v : ℕ, u + v + 1 = 1000975 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000976 : ∃ u v : ℕ, u + v + 1 = 1000976 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000977 : ∃ u v : ℕ, u + v + 1 = 1000977 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000978 : ∃ u v : ℕ, u + v + 1 = 1000978 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000979 : ∃ u v : ℕ, u + v + 1 = 1000979 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000980 : ∃ u v : ℕ, u + v + 1 = 1000980 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000981 : ∃ u v : ℕ, u + v + 1 = 1000981 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000980, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000982 : ∃ u v : ℕ, u + v + 1 = 1000982 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000980, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000983 : ∃ u v : ℕ, u + v + 1 = 1000983 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000980, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000984 : ∃ u v : ℕ, u + v + 1 = 1000984 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000980, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000985 : ∃ u v : ℕ, u + v + 1 = 1000985 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000980, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000986 : ∃ u v : ℕ, u + v + 1 = 1000986 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000987 : ∃ u v : ℕ, u + v + 1 = 1000987 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000980, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000988 : ∃ u v : ℕ, u + v + 1 = 1000988 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000980, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000989 : ∃ u v : ℕ, u + v + 1 = 1000989 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000988, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000990 : ∃ u v : ℕ, u + v + 1 = 1000990 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000988, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000991 : ∃ u v : ℕ, u + v + 1 = 1000991 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000988, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000992 : ∃ u v : ℕ, u + v + 1 = 1000992 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000988, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000993 : ∃ u v : ℕ, u + v + 1 = 1000993 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000988, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000994 : ∃ u v : ℕ, u + v + 1 = 1000994 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000980, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000995 : ∃ u v : ℕ, u + v + 1 = 1000995 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000988, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000996 : ∃ u v : ℕ, u + v + 1 = 1000996 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000988, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000997 : ∃ u v : ℕ, u + v + 1 = 1000997 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000988, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000998 : ∃ u v : ℕ, u + v + 1 = 1000998 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000988, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000999 : ∃ u v : ℕ, u + v + 1 = 1000999 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001000 : ∃ u v : ℕ, u + v + 1 = 1001000 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001001 : ∃ u v : ℕ, u + v + 1 = 1001001 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001002 : ∃ u v : ℕ, u + v + 1 = 1001002 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001003 : ∃ u v : ℕ, u + v + 1 = 1001003 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001004 : ∃ u v : ℕ, u + v + 1 = 1001004 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨83, 1000920, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001005 : ∃ u v : ℕ, u + v + 1 = 1001005 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001006 : ∃ u v : ℕ, u + v + 1 = 1001006 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001007 : ∃ u v : ℕ, u + v + 1 = 1001007 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001008 : ∃ u v : ℕ, u + v + 1 = 1001008 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001009 : ∃ u v : ℕ, u + v + 1 = 1001009 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨28, 1000980, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001010 : ∃ u v : ℕ, u + v + 1 = 1001010 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001011 : ∃ u v : ℕ, u + v + 1 = 1001011 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 1000988, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001012 : ∃ u v : ℕ, u + v + 1 = 1001012 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001013 : ∃ u v : ℕ, u + v + 1 = 1001013 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001014 : ∃ u v : ℕ, u + v + 1 = 1001014 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨46, 1000967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001015 : ∃ u v : ℕ, u + v + 1 = 1001015 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001016 : ∃ u v : ℕ, u + v + 1 = 1001016 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001017 : ∃ u v : ℕ, u + v + 1 = 1001017 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001018 : ∃ u v : ℕ, u + v + 1 = 1001018 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨29, 1000988, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001019 : ∃ u v : ℕ, u + v + 1 = 1001019 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨38, 1000980, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001020 : ∃ u v : ℕ, u + v + 1 = 1001020 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001021 : ∃ u v : ℕ, u + v + 1 = 1001021 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 1000998, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001022 : ∃ u v : ℕ, u + v + 1 = 1001022 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨41, 1000980, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001023 : ∃ u v : ℕ, u + v + 1 = 1001023 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001024 : ∃ u v : ℕ, u + v + 1 = 1001024 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001025 : ∃ u v : ℕ, u + v + 1 = 1001025 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001026 : ∃ u v : ℕ, u + v + 1 = 1001026 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001027 : ∃ u v : ℕ, u + v + 1 = 1001027 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001028 : ∃ u v : ℕ, u + v + 1 = 1001028 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001029 : ∃ u v : ℕ, u + v + 1 = 1001029 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001030 : ∃ u v : ℕ, u + v + 1 = 1001030 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001031 : ∃ u v : ℕ, u + v + 1 = 1001031 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001030, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001032 : ∃ u v : ℕ, u + v + 1 = 1001032 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001030, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001033 : ∃ u v : ℕ, u + v + 1 = 1001033 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001030, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001034 : ∃ u v : ℕ, u + v + 1 = 1001034 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001030, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001035 : ∃ u v : ℕ, u + v + 1 = 1001035 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001030, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001036 : ∃ u v : ℕ, u + v + 1 = 1001036 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001037 : ∃ u v : ℕ, u + v + 1 = 1001037 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001036, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001038 : ∃ u v : ℕ, u + v + 1 = 1001038 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001036, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001039 : ∃ u v : ℕ, u + v + 1 = 1001039 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001036, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001040 : ∃ u v : ℕ, u + v + 1 = 1001040 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001036, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001041 : ∃ u v : ℕ, u + v + 1 = 1001041 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001040, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001042 : ∃ u v : ℕ, u + v + 1 = 1001042 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001040, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001043 : ∃ u v : ℕ, u + v + 1 = 1001043 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001040, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001044 : ∃ u v : ℕ, u + v + 1 = 1001044 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001040, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001045 : ∃ u v : ℕ, u + v + 1 = 1001045 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001040, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001046 : ∃ u v : ℕ, u + v + 1 = 1001046 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001036, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001047 : ∃ u v : ℕ, u + v + 1 = 1001047 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001040, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001048 : ∃ u v : ℕ, u + v + 1 = 1001048 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001040, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001049 : ∃ u v : ℕ, u + v + 1 = 1001049 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001040, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001050 : ∃ u v : ℕ, u + v + 1 = 1001050 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001040, by norm_num, by norm_num, by norm_num⟩

private theorem block_1000901_1000925 (k : ℕ) (hlo : 1000901 ≤ k) (hhi : k ≤ 1000925) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000901
  · exact exists_1000902
  · exact exists_1000903
  · exact exists_1000904
  · exact exists_1000905
  · exact exists_1000906
  · exact exists_1000907
  · exact exists_1000908
  · exact exists_1000909
  · exact exists_1000910
  · exact exists_1000911
  · exact exists_1000912
  · exact exists_1000913
  · exact exists_1000914
  · exact exists_1000915
  · exact exists_1000916
  · exact exists_1000917
  · exact exists_1000918
  · exact exists_1000919
  · exact exists_1000920
  · exact exists_1000921
  · exact exists_1000922
  · exact exists_1000923
  · exact exists_1000924
  · exact exists_1000925
private theorem block_1000926_1000950 (k : ℕ) (hlo : 1000926 ≤ k) (hhi : k ≤ 1000950) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000926
  · exact exists_1000927
  · exact exists_1000928
  · exact exists_1000929
  · exact exists_1000930
  · exact exists_1000931
  · exact exists_1000932
  · exact exists_1000933
  · exact exists_1000934
  · exact exists_1000935
  · exact exists_1000936
  · exact exists_1000937
  · exact exists_1000938
  · exact exists_1000939
  · exact exists_1000940
  · exact exists_1000941
  · exact exists_1000942
  · exact exists_1000943
  · exact exists_1000944
  · exact exists_1000945
  · exact exists_1000946
  · exact exists_1000947
  · exact exists_1000948
  · exact exists_1000949
  · exact exists_1000950
private theorem block_1000951_1000975 (k : ℕ) (hlo : 1000951 ≤ k) (hhi : k ≤ 1000975) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000951
  · exact exists_1000952
  · exact exists_1000953
  · exact exists_1000954
  · exact exists_1000955
  · exact exists_1000956
  · exact exists_1000957
  · exact exists_1000958
  · exact exists_1000959
  · exact exists_1000960
  · exact exists_1000961
  · exact exists_1000962
  · exact exists_1000963
  · exact exists_1000964
  · exact exists_1000965
  · exact exists_1000966
  · exact exists_1000967
  · exact exists_1000968
  · exact exists_1000969
  · exact exists_1000970
  · exact exists_1000971
  · exact exists_1000972
  · exact exists_1000973
  · exact exists_1000974
  · exact exists_1000975
private theorem block_1000976_1001000 (k : ℕ) (hlo : 1000976 ≤ k) (hhi : k ≤ 1001000) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000976
  · exact exists_1000977
  · exact exists_1000978
  · exact exists_1000979
  · exact exists_1000980
  · exact exists_1000981
  · exact exists_1000982
  · exact exists_1000983
  · exact exists_1000984
  · exact exists_1000985
  · exact exists_1000986
  · exact exists_1000987
  · exact exists_1000988
  · exact exists_1000989
  · exact exists_1000990
  · exact exists_1000991
  · exact exists_1000992
  · exact exists_1000993
  · exact exists_1000994
  · exact exists_1000995
  · exact exists_1000996
  · exact exists_1000997
  · exact exists_1000998
  · exact exists_1000999
  · exact exists_1001000
private theorem block_1001001_1001025 (k : ℕ) (hlo : 1001001 ≤ k) (hhi : k ≤ 1001025) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001001
  · exact exists_1001002
  · exact exists_1001003
  · exact exists_1001004
  · exact exists_1001005
  · exact exists_1001006
  · exact exists_1001007
  · exact exists_1001008
  · exact exists_1001009
  · exact exists_1001010
  · exact exists_1001011
  · exact exists_1001012
  · exact exists_1001013
  · exact exists_1001014
  · exact exists_1001015
  · exact exists_1001016
  · exact exists_1001017
  · exact exists_1001018
  · exact exists_1001019
  · exact exists_1001020
  · exact exists_1001021
  · exact exists_1001022
  · exact exists_1001023
  · exact exists_1001024
  · exact exists_1001025
private theorem block_1001026_1001050 (k : ℕ) (hlo : 1001026 ≤ k) (hhi : k ≤ 1001050) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001026
  · exact exists_1001027
  · exact exists_1001028
  · exact exists_1001029
  · exact exists_1001030
  · exact exists_1001031
  · exact exists_1001032
  · exact exists_1001033
  · exact exists_1001034
  · exact exists_1001035
  · exact exists_1001036
  · exact exists_1001037
  · exact exists_1001038
  · exact exists_1001039
  · exact exists_1001040
  · exact exists_1001041
  · exact exists_1001042
  · exact exists_1001043
  · exact exists_1001044
  · exact exists_1001045
  · exact exists_1001046
  · exact exists_1001047
  · exact exists_1001048
  · exact exists_1001049
  · exact exists_1001050

private theorem of_range (k : ℕ) (hlo : 1000901 ≤ k) (hN : k ≤ 1001050) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  rcases Nat.lt_or_ge k 1000926 with h1000926 | h1000926
  · exact block_1000901_1000925 k hlo (Nat.lt_succ_iff.mp h1000926)
  rcases Nat.lt_or_ge k 1000951 with h1000951 | h1000951
  · exact block_1000926_1000950 k h1000926 (Nat.lt_succ_iff.mp h1000951)
  rcases Nat.lt_or_ge k 1000976 with h1000976 | h1000976
  · exact block_1000951_1000975 k h1000951 (Nat.lt_succ_iff.mp h1000976)
  rcases Nat.lt_or_ge k 1001001 with h1001001 | h1001001
  · exact block_1000976_1001000 k h1000976 (Nat.lt_succ_iff.mp h1001001)
  rcases Nat.lt_or_ge k 1001026 with h1001026 | h1001026
  · exact block_1001001_1001025 k h1001001 (Nat.lt_succ_iff.mp h1001026)
  exact block_1001026_1001050 k h1001026 hN

def H1 : Prop := ∀ k : ℕ, 1000900 < k → k ≤ 1001050 → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

def H2 : Prop := ∀ k : ℕ, 1001050 < k → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1000901 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1001050
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
