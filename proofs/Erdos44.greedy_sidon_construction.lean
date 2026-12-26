import FormalConjectures.ErdosProblems.«44»

/-!
# Greedy construction of a Sidon set

The original proof is by @Rahul-007afk. This revision streamlines the covering
argument: a collision after inserting a new element gives a triple in the
maximal Sidon set whose image is that element.
-/

open Finset

theorem OMA.solution : type_of% @Erdos44.greedy_sidon_construction := by
  classical
  intro N _
  obtain ⟨A, s, m⟩ := exists_max_image ((Icc 1 N).powerset.filter fun A : Finset ℕ => IsSidon (A : Set ℕ)) card ⟨∅, by simp [IsSidon]⟩
  rw [mem_filter,mem_powerset] at s
  refine ⟨A, s.1, s.2, ?_⟩
  have w : Icc 1 N ⊆ (A ×ˢ A ×ˢ A).image
      (fun (a, b, c) => if a = b then (b + c) / 2 else b + c - a) := by
    intro x i
    simp only [mem_image, Prod.exists, mem_product]
    by_cases u : x ∈ A
    · exact ⟨x, x, x, by grind, by simp; omega⟩
    have z : ¬ IsSidon ((insert x A : Finset ℕ) : Set ℕ) := by
      intro hs
      have := m _ (mem_filter.2 ⟨mem_powerset.2 (insert_subset i s.1), hs⟩)
      simp [card_insert_of_notMem u] at this
    rw [coe_insert, Set.insert_eq, Set.union_comm, Set.IsSidon.insert s.2] at z
    push Not at z
    obtain ⟨-, a, j, b, k, h⟩ := z
    by_cases e : x + x = a + b
    · exact ⟨a, a, b, by grind, by simp; omega⟩
    obtain ⟨c, l, g⟩ := h e
    exact ⟨a, b, c, by grind, by grind⟩
  simpa [card_product, pow_three] using (card_le_card w).trans card_image_le
