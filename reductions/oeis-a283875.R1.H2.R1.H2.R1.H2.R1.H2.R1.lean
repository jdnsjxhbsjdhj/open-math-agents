import OMAReductions.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283875.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a283875

private theorem exists_751 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 751 := by
  refine ⟨[3, 107, 641], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_752 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 752 := by
  refine ⟨[3, 3, 103, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_753 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 753 := by
  refine ⟨[3, 107, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_754 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 754 := by
  refine ⟨[3, 3, 107, 641], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_755 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 755 := by
  refine ⟨[3, 109, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_756 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 756 := by
  refine ⟨[3, 3, 107, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_757 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 757 := by
  refine ⟨[3, 137, 617], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_758 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 758 := by
  refine ⟨[3, 3, 109, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_759 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 759 := by
  refine ⟨[3, 137, 619], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_760 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 760 := by
  refine ⟨[3, 3, 137, 617], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_761 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 761 := by
  refine ⟨[3, 139, 619], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_762 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 762 := by
  refine ⟨[3, 3, 137, 619], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_763 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 763 := by
  refine ⟨[3, 101, 659], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_764 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 764 := by
  refine ⟨[3, 3, 139, 619], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_765 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 765 := by
  refine ⟨[3, 101, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_766 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 766 := by
  refine ⟨[3, 3, 101, 659], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_767 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 767 := by
  refine ⟨[3, 103, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_768 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 768 := by
  refine ⟨[3, 3, 101, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_769 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 769 := by
  refine ⟨[3, 107, 659], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_770 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 770 := by
  refine ⟨[3, 3, 103, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_771 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 771 := by
  refine ⟨[3, 107, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_772 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 772 := by
  refine ⟨[3, 3, 107, 659], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_773 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 773 := by
  refine ⟨[3, 109, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_774 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 774 := by
  refine ⟨[3, 3, 107, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_775 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 775 := by
  refine ⟨[3, 311, 461], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_776 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 776 := by
  refine ⟨[3, 3, 109, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_777 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 777 := by
  refine ⟨[3, 311, 463], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_778 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 778 := by
  refine ⟨[3, 3, 311, 461], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_779 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 779 := by
  refine ⟨[3, 313, 463], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_780 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 780 := by
  refine ⟨[3, 3, 311, 463], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_781 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 781 := by
  refine ⟨[3, 137, 641], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_782 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 782 := by
  refine ⟨[3, 3, 313, 463], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_783 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 783 := by
  refine ⟨[3, 137, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_784 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 784 := by
  refine ⟨[3, 3, 137, 641], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_785 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 785 := by
  refine ⟨[3, 139, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_786 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 786 := by
  refine ⟨[3, 3, 137, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_787 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 787 := by
  refine ⟨[5, 139, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_788 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 788 := by
  refine ⟨[3, 3, 139, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_789 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 789 := by
  refine ⟨[7, 139, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_790 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 790 := by
  refine ⟨[3, 5, 139, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_791 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 791 := by
  refine ⟨[11, 137, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_792 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 792 := by
  refine ⟨[3, 7, 139, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_793 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 793 := by
  refine ⟨[3, 149, 641], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_794 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 794 := by
  refine ⟨[3, 11, 137, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_795 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 795 := by
  refine ⟨[3, 149, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_796 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 796 := by
  refine ⟨[3, 3, 149, 641], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_797 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 797 := by
  refine ⟨[3, 151, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_798 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 798 := by
  refine ⟨[3, 3, 149, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_799 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 799 := by
  refine ⟨[3, 137, 659], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_800 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 800 := by
  refine ⟨[3, 3, 151, 643], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_801 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 801 := by
  refine ⟨[3, 137, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_802 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 802 := by
  refine ⟨[3, 3, 137, 659], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_803 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 803 := by
  refine ⟨[3, 139, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_804 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 804 := by
  refine ⟨[3, 3, 137, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_805 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 805 := by
  refine ⟨[3, 281, 521], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_806 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 806 := by
  refine ⟨[3, 3, 139, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_807 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 807 := by
  refine ⟨[3, 281, 523], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_808 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 808 := by
  refine ⟨[3, 3, 281, 521], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_809 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 809 := by
  refine ⟨[3, 283, 523], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_810 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 810 := by
  refine ⟨[3, 3, 281, 523], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_811 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 811 := by
  refine ⟨[3, 149, 659], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_812 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 812 := by
  refine ⟨[3, 3, 283, 523], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_813 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 813 := by
  refine ⟨[3, 149, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_814 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 814 := by
  refine ⟨[3, 3, 149, 659], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_815 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 815 := by
  refine ⟨[3, 3, 809], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_816 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 816 := by
  refine ⟨[3, 3, 149, 661], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_817 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 817 := by
  refine ⟨[3, 3, 811], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_818 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 818 := by
  refine ⟨[3, 3, 3, 809], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_819 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 819 := by
  refine ⟨[3, 5, 811], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_820 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 820 := by
  refine ⟨[3, 3, 3, 811], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_821 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 821 := by
  refine ⟨[3, 7, 811], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_822 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 822 := by
  refine ⟨[3, 3, 5, 811], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_823 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 823 := by
  refine ⟨[3, 11, 809], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_824 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 824 := by
  refine ⟨[3, 3, 7, 811], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_825 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 825 := by
  refine ⟨[3, 11, 811], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_826 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 826 := by
  refine ⟨[3, 3, 11, 809], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_827 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 827 := by
  refine ⟨[3, 3, 821], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_828 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 828 := by
  refine ⟨[3, 3, 11, 811], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_829 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 829 := by
  refine ⟨[3, 3, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_830 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 830 := by
  refine ⟨[3, 3, 3, 821], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_831 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 831 := by
  refine ⟨[3, 5, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_832 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 832 := by
  refine ⟨[3, 3, 3, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_833 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 833 := by
  refine ⟨[3, 3, 827], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_834 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 834 := by
  refine ⟨[3, 3, 5, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_835 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 835 := by
  refine ⟨[3, 3, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_836 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 836 := by
  refine ⟨[3, 3, 3, 827], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_837 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 837 := by
  refine ⟨[3, 5, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_838 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 838 := by
  refine ⟨[3, 3, 3, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_839 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 839 := by
  refine ⟨[3, 7, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_840 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 840 := by
  refine ⟨[3, 3, 5, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_841 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 841 := by
  refine ⟨[3, 11, 827], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_842 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 842 := by
  refine ⟨[3, 3, 7, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_843 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 843 := by
  refine ⟨[3, 11, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_844 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 844 := by
  refine ⟨[3, 3, 11, 827], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_845 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 845 := by
  refine ⟨[3, 13, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_846 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 846 := by
  refine ⟨[3, 3, 11, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_847 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 847 := by
  refine ⟨[3, 17, 827], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_848 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 848 := by
  refine ⟨[3, 3, 13, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_849 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 849 := by
  refine ⟨[3, 17, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_850 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 850 := by
  refine ⟨[3, 3, 17, 827], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_851 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 851 := by
  refine ⟨[3, 19, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_852 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 852 := by
  refine ⟨[3, 3, 17, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_853 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 853 := by
  refine ⟨[3, 29, 821], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_854 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 854 := by
  refine ⟨[3, 3, 19, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_855 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 855 := by
  refine ⟨[3, 29, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_856 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 856 := by
  refine ⟨[3, 3, 29, 821], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_857 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 857 := by
  refine ⟨[3, 31, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_858 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 858 := by
  refine ⟨[3, 3, 29, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_859 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 859 := by
  refine ⟨[3, 29, 827], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_860 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 860 := by
  refine ⟨[3, 3, 31, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_861 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 861 := by
  refine ⟨[3, 29, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_862 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 862 := by
  refine ⟨[3, 3, 29, 827], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_863 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 863 := by
  refine ⟨[3, 3, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_864 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 864 := by
  refine ⟨[3, 3, 29, 829], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_865 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 865 := by
  refine ⟨[3, 3, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_866 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 866 := by
  refine ⟨[3, 3, 3, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_867 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 867 := by
  refine ⟨[3, 5, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_868 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 868 := by
  refine ⟨[3, 3, 3, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_869 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 869 := by
  refine ⟨[3, 7, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_870 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 870 := by
  refine ⟨[3, 3, 5, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_871 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 871 := by
  refine ⟨[3, 11, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_872 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 872 := by
  refine ⟨[3, 3, 7, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_873 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 873 := by
  refine ⟨[3, 11, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_874 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 874 := by
  refine ⟨[3, 3, 11, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_875 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 875 := by
  refine ⟨[3, 13, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_876 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 876 := by
  refine ⟨[3, 3, 11, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_877 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 877 := by
  refine ⟨[3, 17, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_878 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 878 := by
  refine ⟨[3, 3, 13, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_879 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 879 := by
  refine ⟨[3, 17, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_880 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 880 := by
  refine ⟨[3, 3, 17, 857], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_881 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 881 := by
  refine ⟨[3, 19, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_882 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 882 := by
  refine ⟨[3, 3, 17, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_883 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 883 := by
  refine ⟨[3, 59, 821], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_884 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 884 := by
  refine ⟨[3, 3, 19, 859], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_885 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 885 := by
  refine ⟨[3, 59, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_886 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 886 := by
  refine ⟨[3, 3, 59, 821], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_887 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 887 := by
  refine ⟨[3, 3, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_888 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 888 := by
  refine ⟨[3, 3, 59, 823], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_889 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 889 := by
  refine ⟨[3, 3, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_890 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 890 := by
  refine ⟨[3, 3, 3, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_891 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 891 := by
  refine ⟨[3, 5, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_892 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 892 := by
  refine ⟨[3, 3, 3, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_893 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 893 := by
  refine ⟨[3, 7, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_894 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 894 := by
  refine ⟨[3, 3, 5, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_895 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 895 := by
  refine ⟨[3, 11, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_896 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 896 := by
  refine ⟨[3, 3, 7, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_897 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 897 := by
  refine ⟨[3, 11, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_898 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 898 := by
  refine ⟨[3, 3, 11, 881], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_899 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 899 := by
  refine ⟨[3, 13, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
private theorem exists_900 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 900 := by
  refine ⟨[3, 3, 11, 883], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  interval_cases n
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  interval_cases n
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  interval_cases n
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  interval_cases n
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  interval_cases n
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  interval_cases n
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : 7 < n) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  exact block_876_900 n h876 hN h0

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → 7 < n → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n

def H2 : Prop := ∀ n : ℕ, 900 < n → 7 < n → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1
