import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R10.H1.R3.H1.R1.H2.R2.H3.R1.H1.
-- Proof: the fold multiplies the pair (N, D) by (p, p + 1) for each selected p. The list has no repeated
-- element, so the selected elements form a finset V of primes outside F, and the result is
-- (N * product of V, D * product of (p + 1) over V) (helper fold_aux, induction on the list).
-- Credit: the author of the merged reduction for the statement.

namespace E1052Fold

theorem fold_aux (F : Finset ℕ) :
    ∀ (l : List ℕ), l.Nodup → ∀ (s : ℕ × ℕ),
      ∃ V : Finset ℕ, (∀ p ∈ V, p ∈ l ∧ p.Prime ∧ p ∉ F) ∧
        l.foldl (fun (s : ℕ × ℕ) p =>
          if p.Prime ∧ p ∉ F ∧ s.1.factorization p < s.2.factorization p then
            (s.1*p,s.2*(p+1)) else s) s = (s.1 * ∏ p ∈ V, p, s.2 * ∏ p ∈ V, (p+1)) := by
  intro l
  induction l with
  | nil => intro _ s; exact ⟨∅, by simp, by simp⟩
  | cons a l ih =>
    intro hnd s
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons]
    by_cases hc : a.Prime ∧ a ∉ F ∧ s.1.factorization a < s.2.factorization a
    · rw [if_pos hc]
      obtain ⟨V, hV, hres⟩ := ih hnd.2 (s.1 * a, s.2 * (a + 1))
      have haV : a ∉ V := fun h => hnd.1 (hV a h).1
      refine ⟨insert a V, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with h | h
        · rw [h]; exact ⟨List.mem_cons_self, hc.1, hc.2.1⟩
        · exact ⟨List.mem_cons_of_mem _ (hV p h).1, (hV p h).2⟩
      · rw [hres, Finset.prod_insert haV, Finset.prod_insert haV]
        simp only [mul_assoc]
    · rw [if_neg hc]
      obtain ⟨V, hV, hres⟩ := ih hnd.2 s
      exact ⟨V, fun p hp => ⟨List.mem_cons_of_mem _ (hV p hp).1, (hV p hp).2⟩, hres⟩

end E1052Fold

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2_H3_R1.H1 := by
  intro N D B F r hr
  obtain ⟨V, hV, hres⟩ := E1052Fold.fold_aux F (List.range (B+1)).reverse
    (List.nodup_reverse.mpr List.nodup_range) (N, D)
  refine ⟨V, fun p hp => (hV p hp).2, ?_⟩
  have hr' : r = (N * ∏ p ∈ V, p, D * ∏ p ∈ V, (p+1)) := hres
  rw [hr'] at hr
  exact hr
