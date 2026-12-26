import OMAReductions.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283875.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a283875

private theorem exists_901 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 901 := by
  refine ⟨[3, 17, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_902 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 902 := by
  refine ⟨[3, 3, 13, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_903 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 903 := by
  refine ⟨[3, 17, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_904 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 904 := by
  refine ⟨[3, 3, 17, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_905 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 905 := by
  refine ⟨[3, 19, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_906 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 906 := by
  refine ⟨[3, 3, 17, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_907 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 907 := by
  refine ⟨[5, 19, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_908 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 908 := by
  refine ⟨[3, 3, 19, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_909 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 909 := by
  refine ⟨[7, 19, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_910 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 910 := by
  refine ⟨[3, 5, 19, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_911 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 911 := by
  refine ⟨[11, 17, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_912 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 912 := by
  refine ⟨[3, 7, 19, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_913 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 913 := by
  refine ⟨[3, 29, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_914 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 914 := by
  refine ⟨[3, 11, 17, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_915 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 915 := by
  refine ⟨[3, 29, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_916 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 916 := by
  refine ⟨[3, 3, 29, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_917 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 917 := by
  refine ⟨[3, 31, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_918 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 918 := by
  refine ⟨[3, 3, 29, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_919 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 919 := by
  refine ⟨[3, 59, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_920 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 920 := by
  refine ⟨[3, 3, 31, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_921 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 921 := by
  refine ⟨[3, 59, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_922 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 922 := by
  refine ⟨[3, 3, 59, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_923 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 923 := by
  refine ⟨[3, 61, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_924 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 924 := by
  refine ⟨[3, 3, 59, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_925 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 925 := by
  refine ⟨[3, 41, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_926 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 926 := by
  refine ⟨[3, 3, 61, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_927 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 927 := by
  refine ⟨[3, 41, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_928 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 928 := by
  refine ⟨[3, 3, 41, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_929 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 929 := by
  refine ⟨[3, 43, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_930 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 930 := by
  refine ⟨[3, 3, 41, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_931 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 931 := by
  refine ⟨[3, 71, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_932 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 932 := by
  refine ⟨[3, 3, 43, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_933 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 933 := by
  refine ⟨[3, 71, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_934 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 934 := by
  refine ⟨[3, 3, 71, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_935 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 935 := by
  refine ⟨[3, 73, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_936 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 936 := by
  refine ⟨[3, 3, 71, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_937 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 937 := by
  refine ⟨[3, 107, 827], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_938 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 938 := by
  refine ⟨[3, 3, 73, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_939 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 939 := by
  refine ⟨[3, 107, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_940 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 940 := by
  refine ⟨[3, 3, 107, 827], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_941 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 941 := by
  refine ⟨[3, 109, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_942 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 942 := by
  refine ⟨[3, 3, 107, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_943 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 943 := by
  refine ⟨[3, 59, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_944 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 944 := by
  refine ⟨[3, 3, 109, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_945 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 945 := by
  refine ⟨[3, 59, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_946 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 946 := by
  refine ⟨[3, 3, 59, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_947 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 947 := by
  refine ⟨[3, 61, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_948 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 948 := by
  refine ⟨[3, 3, 59, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_949 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 949 := by
  refine ⟨[3, 137, 809], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_950 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 950 := by
  refine ⟨[3, 3, 61, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_951 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 951 := by
  refine ⟨[3, 137, 811], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_952 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 952 := by
  refine ⟨[3, 3, 137, 809], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_953 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 953 := by
  refine ⟨[3, 139, 811], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_954 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 954 := by
  refine ⟨[3, 3, 137, 811], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_955 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 955 := by
  refine ⟨[3, 71, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_956 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 956 := by
  refine ⟨[3, 3, 139, 811], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_957 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 957 := by
  refine ⟨[3, 71, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_958 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 958 := by
  refine ⟨[3, 3, 71, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_959 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 959 := by
  refine ⟨[3, 73, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_960 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 960 := by
  refine ⟨[3, 3, 71, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_961 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 961 := by
  refine ⟨[3, 101, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_962 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 962 := by
  refine ⟨[3, 3, 73, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_963 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 963 := by
  refine ⟨[3, 101, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_964 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 964 := by
  refine ⟨[3, 3, 101, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_965 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 965 := by
  refine ⟨[3, 103, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_966 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 966 := by
  refine ⟨[3, 3, 101, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_967 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 967 := by
  refine ⟨[3, 107, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_968 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 968 := by
  refine ⟨[3, 3, 103, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_969 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 969 := by
  refine ⟨[3, 107, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_970 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 970 := by
  refine ⟨[3, 3, 107, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_971 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 971 := by
  refine ⟨[3, 109, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_972 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 972 := by
  refine ⟨[3, 3, 107, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_973 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 973 := by
  refine ⟨[3, 149, 821], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_974 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 974 := by
  refine ⟨[3, 3, 109, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_975 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 975 := by
  refine ⟨[3, 149, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_976 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 976 := by
  refine ⟨[3, 3, 149, 821], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_977 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 977 := by
  refine ⟨[3, 151, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_978 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 978 := by
  refine ⟨[3, 3, 149, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_979 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 979 := by
  refine ⟨[3, 149, 827], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_980 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 980 := by
  refine ⟨[3, 3, 151, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_981 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 981 := by
  refine ⟨[3, 149, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_982 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 982 := by
  refine ⟨[3, 3, 149, 827], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_983 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 983 := by
  refine ⟨[3, 151, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_984 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 984 := by
  refine ⟨[3, 3, 149, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_985 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 985 := by
  refine ⟨[3, 101, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_986 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 986 := by
  refine ⟨[3, 3, 151, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_987 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 987 := by
  refine ⟨[3, 101, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_988 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 988 := by
  refine ⟨[3, 3, 101, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_989 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 989 := by
  refine ⟨[3, 103, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_990 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 990 := by
  refine ⟨[3, 3, 101, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_991 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 991 := by
  refine ⟨[3, 107, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_992 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 992 := by
  refine ⟨[3, 3, 103, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_993 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 993 := by
  refine ⟨[3, 107, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_994 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 994 := by
  refine ⟨[3, 3, 107, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_995 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 995 := by
  refine ⟨[3, 109, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_996 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 996 := by
  refine ⟨[3, 3, 107, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_997 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 997 := by
  refine ⟨[3, 137, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_998 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 998 := by
  refine ⟨[3, 3, 109, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_999 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 999 := by
  refine ⟨[3, 137, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1000 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1000 := by
  refine ⟨[3, 3, 137, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1001 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1001 := by
  refine ⟨[3, 139, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1002 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1002 := by
  refine ⟨[3, 3, 137, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1003 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1003 := by
  refine ⟨[3, 179, 821], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1004 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1004 := by
  refine ⟨[3, 3, 139, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1005 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1005 := by
  refine ⟨[3, 179, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1006 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1006 := by
  refine ⟨[3, 3, 179, 821], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1007 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1007 := by
  refine ⟨[3, 181, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1008 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1008 := by
  refine ⟨[3, 3, 179, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1009 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1009 := by
  refine ⟨[3, 149, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1010 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1010 := by
  refine ⟨[3, 3, 181, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1011 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1011 := by
  refine ⟨[3, 149, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1012 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1012 := by
  refine ⟨[3, 3, 149, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1013 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1013 := by
  refine ⟨[3, 151, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1014 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1014 := by
  refine ⟨[3, 3, 149, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1015 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1015 := by
  refine ⟨[3, 191, 821], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1016 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1016 := by
  refine ⟨[3, 3, 151, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1017 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1017 := by
  refine ⟨[3, 191, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1018 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1018 := by
  refine ⟨[3, 3, 191, 821], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1019 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1019 := by
  refine ⟨[3, 193, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1020 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1020 := by
  refine ⟨[3, 3, 191, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1021 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1021 := by
  refine ⟨[3, 137, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1022 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1022 := by
  refine ⟨[3, 3, 193, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1023 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1023 := by
  refine ⟨[3, 137, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1024 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1024 := by
  refine ⟨[3, 3, 137, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1025 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1025 := by
  refine ⟨[3, 3, 1019], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1026 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1026 := by
  refine ⟨[3, 3, 137, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1027 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1027 := by
  refine ⟨[3, 3, 1021], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1028 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1028 := by
  refine ⟨[3, 3, 3, 1019], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1029 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1029 := by
  refine ⟨[3, 5, 1021], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1030 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1030 := by
  refine ⟨[3, 3, 3, 1021], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1031 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1031 := by
  refine ⟨[3, 7, 1021], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1032 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1032 := by
  refine ⟨[3, 3, 5, 1021], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1033 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1033 := by
  refine ⟨[3, 11, 1019], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1034 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1034 := by
  refine ⟨[3, 3, 7, 1021], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1035 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1035 := by
  refine ⟨[3, 11, 1021], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1036 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1036 := by
  refine ⟨[3, 3, 11, 1019], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1037 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1037 := by
  refine ⟨[3, 3, 1031], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1038 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1038 := by
  refine ⟨[3, 3, 11, 1021], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1039 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1039 := by
  refine ⟨[3, 3, 1033], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1040 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1040 := by
  refine ⟨[3, 3, 3, 1031], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1041 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1041 := by
  refine ⟨[3, 5, 1033], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1042 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1042 := by
  refine ⟨[3, 3, 3, 1033], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1043 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1043 := by
  refine ⟨[3, 7, 1033], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1044 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1044 := by
  refine ⟨[3, 3, 5, 1033], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1045 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1045 := by
  refine ⟨[3, 11, 1031], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1046 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1046 := by
  refine ⟨[3, 3, 7, 1033], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1047 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1047 := by
  refine ⟨[3, 11, 1033], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1048 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1048 := by
  refine ⟨[3, 3, 11, 1031], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1049 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1049 := by
  refine ⟨[3, 13, 1033], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_1050 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 1050 := by
  refine ⟨[3, 3, 11, 1033], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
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

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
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

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → 7 < n → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n

def H2 : Prop := ∀ n : ℕ, 1050 < n → 7 < n → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
