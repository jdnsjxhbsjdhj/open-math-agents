import OMAReductions.R_oeis_a389790_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a389790.R1.H2.R1.H2.R1 at n = 1150 (cases in [1001, 1150]). -/

namespace OMA.R_oeis_a389790_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a389790

private theorem exists_1001 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1001 = p + p' + q + q' := by
  refine ⟨19, 977, 23, 983, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 978 ∨ s = 979 ∨ s = 980 ∨ s = 981 ∨ s = 982 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1002 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1002 = p + p' + q + q' := by
  refine ⟨179, 821, 181, 823, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 180 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 822 := by omega
    subst hs
    norm_num
private theorem exists_1003 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1003 = p + p' + q + q' := by
  refine ⟨7, 991, 11, 997, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 992 ∨ s = 993 ∨ s = 994 ∨ s = 995 ∨ s = 996 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1004 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1004 = p + p' + q + q' := by
  refine ⟨29, 971, 31, 977, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 972 ∨ s = 973 ∨ s = 974 ∨ s = 975 ∨ s = 976 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1005 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1005 = p + p' + q + q' := by
  refine ⟨149, 853, 151, 857, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 150 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 854 ∨ s = 855 ∨ s = 856 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1006 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1006 = p + p' + q + q' := by
  refine ⟨11, 991, 13, 997, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 992 ∨ s = 993 ∨ s = 994 ∨ s = 995 ∨ s = 996 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1007 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1007 = p + p' + q + q' := by
  refine ⟨233, 769, 239, 773, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 234 ∨ s = 235 ∨ s = 236 ∨ s = 237 ∨ s = 238 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 770 ∨ s = 771 ∨ s = 772 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1008 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1008 = p + p' + q + q' := by
  refine ⟨149, 857, 151, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 150 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_1009 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1009 = p + p' + q + q' := by
  refine ⟨13, 991, 17, 997, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 992 ∨ s = 993 ∨ s = 994 ∨ s = 995 ∨ s = 996 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1010 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1010 = p + p' + q + q' := by
  refine ⟨29, 977, 31, 983, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 978 ∨ s = 979 ∨ s = 980 ∨ s = 981 ∨ s = 982 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1011 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1011 = p + p' + q + q' := by
  refine ⟨41, 967, 43, 971, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 968 ∨ s = 969 ∨ s = 970 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1012 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1012 = p + p' + q + q' := by
  refine ⟨17, 991, 19, 997, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 992 ∨ s = 993 ∨ s = 994 ∨ s = 995 ∨ s = 996 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1013 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1013 = p + p' + q + q' := by
  refine ⟨37, 971, 41, 977, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 972 ∨ s = 973 ∨ s = 974 ∨ s = 975 ∨ s = 976 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1014 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1014 = p + p' + q + q' := by
  refine ⟨191, 821, 193, 823, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 192 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 822 := by omega
    subst hs
    norm_num
private theorem exists_1015 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1015 = p + p' + q + q' := by
  refine ⟨3, 1009, 5, 1013, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1010 ∨ s = 1011 ∨ s = 1012 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1016 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1016 = p + p' + q + q' := by
  refine ⟨41, 971, 43, 977, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 972 ∨ s = 973 ∨ s = 974 ∨ s = 975 ∨ s = 976 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1017 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1017 = p + p' + q + q' := by
  refine ⟨5, 1009, 7, 1013, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1010 ∨ s = 1011 ∨ s = 1012 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1018 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1018 = p + p' + q + q' := by
  refine ⟨157, 857, 163, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 158 ∨ s = 159 ∨ s = 160 ∨ s = 161 ∨ s = 162 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_1019 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1019 = p + p' + q + q' := by
  refine ⟨37, 977, 41, 983, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 978 ∨ s = 979 ∨ s = 980 ∨ s = 981 ∨ s = 982 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1020 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1020 = p + p' + q + q' := by
  refine ⟨137, 881, 139, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 138 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_1021 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1021 = p + p' + q + q' := by
  refine ⟨157, 859, 163, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 158 ∨ s = 159 ∨ s = 160 ∨ s = 161 ∨ s = 162 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1022 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1022 = p + p' + q + q' := by
  refine ⟨5, 1013, 7, 1019, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1014 ∨ s = 1015 ∨ s = 1016 ∨ s = 1017 ∨ s = 1018 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1023 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1023 = p + p' + q + q' := by
  refine ⟨11, 1009, 13, 1013, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1010 ∨ s = 1011 ∨ s = 1012 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1024 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1024 = p + p' + q + q' := by
  refine ⟨3, 1019, 5, 1021, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1020 := by omega
    subst hs
    norm_num
private theorem exists_1025 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1025 = p + p' + q + q' := by
  refine ⟨7, 1013, 11, 1019, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1014 ∨ s = 1015 ∨ s = 1016 ∨ s = 1017 ∨ s = 1018 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1026 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1026 = p + p' + q + q' := by
  refine ⟨5, 1019, 7, 1021, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1020 := by omega
    subst hs
    norm_num
private theorem exists_1027 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1027 = p + p' + q + q' := by
  refine ⟨449, 571, 457, 577, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 450 ∨ s = 451 ∨ s = 452 ∨ s = 453 ∨ s = 454 ∨ s = 455 ∨ s = 456 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 572 ∨ s = 573 ∨ s = 574 ∨ s = 575 ∨ s = 576 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1028 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1028 = p + p' + q + q' := by
  refine ⟨11, 1013, 13, 1019, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1014 ∨ s = 1015 ∨ s = 1016 ∨ s = 1017 ∨ s = 1018 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1029 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1029 = p + p' + q + q' := by
  refine ⟨7, 1019, 11, 1021, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1020 := by omega
    subst hs
    norm_num
private theorem exists_1030 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1030 = p + p' + q + q' := by
  refine ⟨47, 977, 53, 983, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 978 ∨ s = 979 ∨ s = 980 ∨ s = 981 ∨ s = 982 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1031 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1031 = p + p' + q + q' := by
  refine ⟨13, 1013, 17, 1019, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1014 ∨ s = 1015 ∨ s = 1016 ∨ s = 1017 ∨ s = 1018 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1032 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1032 = p + p' + q + q' := by
  refine ⟨11, 1019, 13, 1021, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1020 := by omega
    subst hs
    norm_num
private theorem exists_1033 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1033 = p + p' + q + q' := by
  refine ⟨37, 991, 41, 997, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 992 ∨ s = 993 ∨ s = 994 ∨ s = 995 ∨ s = 996 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1034 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1034 = p + p' + q + q' := by
  refine ⟨17, 1013, 19, 1019, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1014 ∨ s = 1015 ∨ s = 1016 ∨ s = 1017 ∨ s = 1018 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1035 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1035 = p + p' + q + q' := by
  refine ⟨13, 1019, 17, 1021, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1020 := by omega
    subst hs
    norm_num
private theorem exists_1036 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1036 = p + p' + q + q' := by
  refine ⟨3, 1031, 5, 1033, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1032 := by omega
    subst hs
    norm_num
private theorem exists_1037 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1037 = p + p' + q + q' := by
  refine ⟨19, 1013, 23, 1019, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1014 ∨ s = 1015 ∨ s = 1016 ∨ s = 1017 ∨ s = 1018 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1038 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1038 = p + p' + q + q' := by
  refine ⟨5, 1031, 7, 1033, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1032 := by omega
    subst hs
    norm_num
private theorem exists_1039 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1039 = p + p' + q + q' := by
  refine ⟨43, 991, 47, 997, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 992 ∨ s = 993 ∨ s = 994 ∨ s = 995 ∨ s = 996 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1040 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1040 = p + p' + q + q' := by
  refine ⟨3, 1033, 5, 1039, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1034 ∨ s = 1035 ∨ s = 1036 ∨ s = 1037 ∨ s = 1038 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1041 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1041 = p + p' + q + q' := by
  refine ⟨7, 1031, 11, 1033, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1032 := by omega
    subst hs
    norm_num
private theorem exists_1042 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1042 = p + p' + q + q' := by
  refine ⟨5, 1033, 7, 1039, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1034 ∨ s = 1035 ∨ s = 1036 ∨ s = 1037 ∨ s = 1038 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1043 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1043 = p + p' + q + q' := by
  refine ⟨67, 971, 71, 977, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 972 ∨ s = 973 ∨ s = 974 ∨ s = 975 ∨ s = 976 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1044 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1044 = p + p' + q + q' := by
  refine ⟨11, 1031, 13, 1033, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1032 := by omega
    subst hs
    norm_num
private theorem exists_1045 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1045 = p + p' + q + q' := by
  refine ⟨7, 1033, 11, 1039, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1034 ∨ s = 1035 ∨ s = 1036 ∨ s = 1037 ∨ s = 1038 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1046 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1046 = p + p' + q + q' := by
  refine ⟨23, 1019, 29, 1021, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1020 := by omega
    subst hs
    norm_num
private theorem exists_1047 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1047 = p + p' + q + q' := by
  refine ⟨13, 1031, 17, 1033, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1032 := by omega
    subst hs
    norm_num
private theorem exists_1048 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1048 = p + p' + q + q' := by
  refine ⟨11, 1033, 13, 1039, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1034 ∨ s = 1035 ∨ s = 1036 ∨ s = 1037 ∨ s = 1038 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1049 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1049 = p + p' + q + q' := by
  refine ⟨67, 977, 71, 983, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 978 ∨ s = 979 ∨ s = 980 ∨ s = 981 ∨ s = 982 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1050 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1050 = p + p' + q + q' := by
  refine ⟨17, 1031, 19, 1033, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1032 := by omega
    subst hs
    norm_num
private theorem exists_1051 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1051 = p + p' + q + q' := by
  refine ⟨13, 1033, 17, 1039, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1034 ∨ s = 1035 ∨ s = 1036 ∨ s = 1037 ∨ s = 1038 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1052 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1052 = p + p' + q + q' := by
  refine ⟨71, 977, 73, 983, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 978 ∨ s = 979 ∨ s = 980 ∨ s = 981 ∨ s = 982 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1053 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1053 = p + p' + q + q' := by
  refine ⟨19, 1031, 23, 1033, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1032 := by omega
    subst hs
    norm_num
private theorem exists_1054 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1054 = p + p' + q + q' := by
  refine ⟨3, 1049, 5, 1051, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1050 := by omega
    subst hs
    norm_num
private theorem exists_1055 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1055 = p + p' + q + q' := by
  refine ⟨37, 1013, 41, 1019, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1014 ∨ s = 1015 ∨ s = 1016 ∨ s = 1017 ∨ s = 1018 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1056 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1056 = p + p' + q + q' := by
  refine ⟨5, 1049, 7, 1051, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1050 := by omega
    subst hs
    norm_num
private theorem exists_1057 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1057 = p + p' + q + q' := by
  refine ⟨19, 1033, 23, 1039, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1034 ∨ s = 1035 ∨ s = 1036 ∨ s = 1037 ∨ s = 1038 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1058 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1058 = p + p' + q + q' := by
  refine ⟨23, 1031, 29, 1033, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1032 := by omega
    subst hs
    norm_num
private theorem exists_1059 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1059 = p + p' + q + q' := by
  refine ⟨7, 1049, 11, 1051, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1050 := by omega
    subst hs
    norm_num
private theorem exists_1060 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1060 = p + p' + q + q' := by
  refine ⟨83, 971, 89, 977, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 972 ∨ s = 973 ∨ s = 974 ∨ s = 975 ∨ s = 976 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1061 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1061 = p + p' + q + q' := by
  refine ⟨43, 1013, 47, 1019, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1014 ∨ s = 1015 ∨ s = 1016 ∨ s = 1017 ∨ s = 1018 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1062 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1062 = p + p' + q + q' := by
  refine ⟨11, 1049, 13, 1051, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1050 := by omega
    subst hs
    norm_num
private theorem exists_1063 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1063 = p + p' + q + q' := by
  refine ⟨67, 991, 71, 997, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 992 ∨ s = 993 ∨ s = 994 ∨ s = 995 ∨ s = 996 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1064 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1064 = p + p' + q + q' := by
  refine ⟨233, 827, 239, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 234 ∨ s = 235 ∨ s = 236 ∨ s = 237 ∨ s = 238 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_1065 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1065 = p + p' + q + q' := by
  refine ⟨13, 1049, 17, 1051, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1050 := by omega
    subst hs
    norm_num
private theorem exists_1066 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1066 = p + p' + q + q' := by
  refine ⟨3, 1061, 5, 1063, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1062 := by omega
    subst hs
    norm_num
private theorem exists_1067 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1067 = p + p' + q + q' := by
  refine ⟨53, 1009, 59, 1013, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1010 ∨ s = 1011 ∨ s = 1012 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1068 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1068 = p + p' + q + q' := by
  refine ⟨5, 1061, 7, 1063, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1062 := by omega
    subst hs
    norm_num
private theorem exists_1069 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1069 = p + p' + q + q' := by
  refine ⟨157, 907, 163, 911, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 158 ∨ s = 159 ∨ s = 160 ∨ s = 161 ∨ s = 162 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 908 ∨ s = 909 ∨ s = 910 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1070 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1070 = p + p' + q + q' := by
  refine ⟨3, 1063, 5, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1071 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1071 = p + p' + q + q' := by
  refine ⟨7, 1061, 11, 1063, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1062 := by omega
    subst hs
    norm_num
private theorem exists_1072 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1072 = p + p' + q + q' := by
  refine ⟨5, 1063, 7, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1073 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1073 = p + p' + q + q' := by
  refine ⟨97, 971, 101, 977, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 98 ∨ s = 99 ∨ s = 100 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 972 ∨ s = 973 ∨ s = 974 ∨ s = 975 ∨ s = 976 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1074 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1074 = p + p' + q + q' := by
  refine ⟨11, 1061, 13, 1063, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1062 := by omega
    subst hs
    norm_num
private theorem exists_1075 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1075 = p + p' + q + q' := by
  refine ⟨7, 1063, 11, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1076 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1076 = p + p' + q + q' := by
  refine ⟨23, 1049, 29, 1051, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1050 := by omega
    subst hs
    norm_num
private theorem exists_1077 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1077 = p + p' + q + q' := by
  refine ⟨13, 1061, 17, 1063, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1062 := by omega
    subst hs
    norm_num
private theorem exists_1078 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1078 = p + p' + q + q' := by
  refine ⟨11, 1063, 13, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1079 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1079 = p + p' + q + q' := by
  refine ⟨97, 977, 101, 983, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 98 ∨ s = 99 ∨ s = 100 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 978 ∨ s = 979 ∨ s = 980 ∨ s = 981 ∨ s = 982 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1080 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1080 = p + p' + q + q' := by
  refine ⟨17, 1061, 19, 1063, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1062 := by omega
    subst hs
    norm_num
private theorem exists_1081 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1081 = p + p' + q + q' := by
  refine ⟨13, 1063, 17, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1082 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1082 = p + p' + q + q' := by
  refine ⟨47, 1031, 53, 1033, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1032 := by omega
    subst hs
    norm_num
private theorem exists_1083 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1083 = p + p' + q + q' := by
  refine ⟨19, 1061, 23, 1063, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1062 := by omega
    subst hs
    norm_num
private theorem exists_1084 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1084 = p + p' + q + q' := by
  refine ⟨17, 1063, 19, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1085 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1085 = p + p' + q + q' := by
  refine ⟨67, 1013, 71, 1019, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1014 ∨ s = 1015 ∨ s = 1016 ∨ s = 1017 ∨ s = 1018 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1086 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1086 = p + p' + q + q' := by
  refine ⟨227, 857, 229, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 228 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_1087 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1087 = p + p' + q + q' := by
  refine ⟨19, 1063, 23, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1088 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1088 = p + p' + q + q' := by
  refine ⟨23, 1061, 29, 1063, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1062 := by omega
    subst hs
    norm_num
private theorem exists_1089 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1089 = p + p' + q + q' := by
  refine ⟨37, 1049, 41, 1051, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1050 := by omega
    subst hs
    norm_num
private theorem exists_1090 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1090 = p + p' + q + q' := by
  refine ⟨31, 1051, 37, 1061, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1052 ∨ s = 1053 ∨ s = 1054 ∨ s = 1055 ∨ s = 1056 ∨ s = 1057 ∨ s = 1058 ∨ s = 1059 ∨ s = 1060 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1091 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1091 = p + p' + q + q' := by
  refine ⟨109, 977, 113, 983, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 110 ∨ s = 111 ∨ s = 112 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 978 ∨ s = 979 ∨ s = 980 ∨ s = 981 ∨ s = 982 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1092 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1092 = p + p' + q + q' := by
  refine ⟨29, 1061, 31, 1063, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1062 := by omega
    subst hs
    norm_num
private theorem exists_1093 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1093 = p + p' + q + q' := by
  refine ⟨3, 1087, 5, 1091, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1088 ∨ s = 1089 ∨ s = 1090 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1094 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1094 = p + p' + q + q' := by
  refine ⟨149, 941, 151, 947, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 150 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 942 ∨ s = 943 ∨ s = 944 ∨ s = 945 ∨ s = 946 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1095 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1095 = p + p' + q + q' := by
  refine ⟨5, 1087, 7, 1091, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1088 ∨ s = 1089 ∨ s = 1090 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1096 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1096 = p + p' + q + q' := by
  refine ⟨3, 1091, 5, 1093, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1092 := by omega
    subst hs
    norm_num
private theorem exists_1097 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1097 = p + p' + q + q' := by
  refine ⟨79, 1013, 83, 1019, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 80 ∨ s = 81 ∨ s = 82 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1014 ∨ s = 1015 ∨ s = 1016 ∨ s = 1017 ∨ s = 1018 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1098 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1098 = p + p' + q + q' := by
  refine ⟨5, 1091, 7, 1093, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1092 := by omega
    subst hs
    norm_num
private theorem exists_1099 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1099 = p + p' + q + q' := by
  refine ⟨3, 1093, 5, 1097, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1094 ∨ s = 1095 ∨ s = 1096 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1100 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1100 = p + p' + q + q' := by
  refine ⟨31, 1063, 37, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1101 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1101 = p + p' + q + q' := by
  refine ⟨5, 1093, 7, 1097, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1094 ∨ s = 1095 ∨ s = 1096 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1102 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1102 = p + p' + q + q' := by
  refine ⟨83, 1013, 89, 1019, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1014 ∨ s = 1015 ∨ s = 1016 ∨ s = 1017 ∨ s = 1018 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1103 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1103 = p + p' + q + q' := by
  refine ⟨127, 971, 131, 977, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 128 ∨ s = 129 ∨ s = 130 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 972 ∨ s = 973 ∨ s = 974 ∨ s = 975 ∨ s = 976 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1104 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1104 = p + p' + q + q' := by
  refine ⟨11, 1091, 13, 1093, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1092 := by omega
    subst hs
    norm_num
private theorem exists_1105 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1105 = p + p' + q + q' := by
  refine ⟨37, 1063, 41, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1106 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1106 = p + p' + q + q' := by
  refine ⟨5, 1097, 7, 1103, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1098 ∨ s = 1099 ∨ s = 1100 ∨ s = 1101 ∨ s = 1102 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1107 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1107 = p + p' + q + q' := by
  refine ⟨11, 1093, 13, 1097, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1094 ∨ s = 1095 ∨ s = 1096 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1108 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1108 = p + p' + q + q' := by
  refine ⟨41, 1063, 43, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1109 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1109 = p + p' + q + q' := by
  refine ⟨7, 1097, 11, 1103, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1098 ∨ s = 1099 ∨ s = 1100 ∨ s = 1101 ∨ s = 1102 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1110 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1110 = p + p' + q + q' := by
  refine ⟨17, 1091, 19, 1093, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1092 := by omega
    subst hs
    norm_num
private theorem exists_1111 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1111 = p + p' + q + q' := by
  refine ⟨43, 1063, 47, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1112 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1112 = p + p' + q + q' := by
  refine ⟨5, 1103, 7, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1113 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1113 = p + p' + q + q' := by
  refine ⟨17, 1093, 19, 1097, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1094 ∨ s = 1095 ∨ s = 1096 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1114 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1114 = p + p' + q + q' := by
  refine ⟨61, 1049, 67, 1051, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1050 := by omega
    subst hs
    norm_num
private theorem exists_1115 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1115 = p + p' + q + q' := by
  refine ⟨7, 1103, 11, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1116 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1116 = p + p' + q + q' := by
  refine ⟨19, 1093, 23, 1097, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1094 ∨ s = 1095 ∨ s = 1096 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1117 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1117 = p + p' + q + q' := by
  refine ⟨79, 1033, 83, 1039, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 80 ∨ s = 81 ∨ s = 82 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1034 ∨ s = 1035 ∨ s = 1036 ∨ s = 1037 ∨ s = 1038 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1118 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1118 = p + p' + q + q' := by
  refine ⟨11, 1103, 13, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1119 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1119 = p + p' + q + q' := by
  refine ⟨29, 1087, 31, 1091, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1088 ∨ s = 1089 ∨ s = 1090 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1120 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1120 = p + p' + q + q' := by
  refine ⟨167, 947, 173, 953, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 168 ∨ s = 169 ∨ s = 170 ∨ s = 171 ∨ s = 172 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 948 ∨ s = 949 ∨ s = 950 ∨ s = 951 ∨ s = 952 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1121 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1121 = p + p' + q + q' := by
  refine ⟨13, 1103, 17, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1122 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1122 = p + p' + q + q' := by
  refine ⟨29, 1091, 31, 1093, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1092 := by omega
    subst hs
    norm_num
private theorem exists_1123 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1123 = p + p' + q + q' := by
  refine ⟨31, 1087, 37, 1091, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1088 ∨ s = 1089 ∨ s = 1090 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1124 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1124 = p + p' + q + q' := by
  refine ⟨3, 1117, 5, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1125 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1125 = p + p' + q + q' := by
  refine ⟨29, 1093, 31, 1097, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1094 ∨ s = 1095 ∨ s = 1096 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1126 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1126 = p + p' + q + q' := by
  refine ⟨5, 1117, 7, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1127 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1127 = p + p' + q + q' := by
  refine ⟨19, 1103, 23, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1128 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1128 = p + p' + q + q' := by
  refine ⟨107, 1019, 109, 1021, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1020 := by omega
    subst hs
    norm_num
private theorem exists_1129 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1129 = p + p' + q + q' := by
  refine ⟨7, 1117, 11, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1130 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1130 = p + p' + q + q' := by
  refine ⟨3, 1123, 5, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1131 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1131 = p + p' + q + q' := by
  refine ⟨37, 1091, 41, 1093, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1092 := by omega
    subst hs
    norm_num
private theorem exists_1132 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1132 = p + p' + q + q' := by
  refine ⟨5, 1123, 7, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1133 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1133 = p + p' + q + q' := by
  refine ⟨251, 877, 257, 881, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 252 ∨ s = 253 ∨ s = 254 ∨ s = 255 ∨ s = 256 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 878 ∨ s = 879 ∨ s = 880 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1134 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1134 = p + p' + q + q' := by
  refine ⟨41, 1091, 43, 1093, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1092 := by omega
    subst hs
    norm_num
private theorem exists_1135 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1135 = p + p' + q + q' := by
  refine ⟨7, 1123, 11, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1136 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1136 = p + p' + q + q' := by
  refine ⟨29, 1103, 31, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1137 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1137 = p + p' + q + q' := by
  refine ⟨41, 1093, 43, 1097, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1094 ∨ s = 1095 ∨ s = 1096 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1138 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1138 = p + p' + q + q' := by
  refine ⟨11, 1123, 13, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1139 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1139 = p + p' + q + q' := by
  refine ⟨37, 1097, 41, 1103, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1098 ∨ s = 1099 ∨ s = 1100 ∨ s = 1101 ∨ s = 1102 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1140 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1140 = p + p' + q + q' := by
  refine ⟨107, 1031, 109, 1033, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1032 := by omega
    subst hs
    norm_num
private theorem exists_1141 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1141 = p + p' + q + q' := by
  refine ⟨13, 1123, 17, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1142 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1142 = p + p' + q + q' := by
  refine ⟨41, 1097, 43, 1103, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1098 ∨ s = 1099 ∨ s = 1100 ∨ s = 1101 ∨ s = 1102 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1143 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1143 = p + p' + q + q' := by
  refine ⟨79, 1061, 83, 1063, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 80 ∨ s = 81 ∨ s = 82 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1062 := by omega
    subst hs
    norm_num
private theorem exists_1144 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1144 = p + p' + q + q' := by
  refine ⟨17, 1123, 19, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1145 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1145 = p + p' + q + q' := by
  refine ⟨37, 1103, 41, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1146 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1146 = p + p' + q + q' := by
  refine ⟨499, 643, 503, 647, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 500 ∨ s = 501 ∨ s = 502 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 644 ∨ s = 645 ∨ s = 646 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1147 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1147 = p + p' + q + q' := by
  refine ⟨19, 1123, 23, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1148 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1148 = p + p' + q + q' := by
  refine ⟨41, 1103, 43, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1149 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1149 = p + p' + q + q' := by
  refine ⟨59, 1087, 61, 1091, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1088 ∨ s = 1089 ∨ s = 1090 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1150 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1150 = p + p' + q + q' := by
  refine ⟨29, 1117, 31, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num

private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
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
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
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
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150

private theorem of_range (n : ℕ) (hlo : 1001 ≤ n) (hN : n ≤ 1150) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n hlo (Nat.lt_succ_iff.mp h1026) h0
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051) h0
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076) h0
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) h0
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) h0
  exact block_1126_1150 n h1126 hN h0

def H1 : Prop := ∀ n : ℕ, 1000 < n → n ≤ 1150 → 474 ≤ n → ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q'

def H2 : Prop := ∀ n : ℕ, 1150 < n → 474 ≤ n → ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q'

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1001 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a389790_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1150
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a389790_R1_H2_R1_H2_R1_H2_R1
