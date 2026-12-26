import OMAReductions.R_Erdos19_erdos_19_R1_H2_R2

/-!
Mantel's bound for uncovered pairs, proved by splitting the vertices at a
minimum closed neighborhood in the graph of covered pairs. Counting pairs
with multiplicity gives the required inequality without using linearity.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R2.H1 := by
  intro n L _ triples
  classical
  by_cases hn : n = 0
  · simp [hn]
  -- The closed neighborhood of x in the graph of covered pairs.
  let C (x : Fin n) := insert x ((L.filter fun A => x ∈ A).biUnion fun A => A.erase x)
  have miss (x y : Fin n) (h : y ∉ C x) :
      x ≠ y ∧ ∀ A ∈ L, x ∈ A → y ∉ A := by
    have ne : y ≠ x := fun e => h (mem_insert.mpr (.inl e))
    refine ⟨ne.symm, ?_⟩
    intro A hA hx hy
    exact h (mem_insert_of_mem (mem_biUnion.mpr
      ⟨A, mem_filter.mpr ⟨hA, hx⟩, mem_erase.mpr ⟨ne, hy⟩⟩))
  -- The complement of each closed neighborhood is a clique.
  have clique (x y : Fin n) (hy : y ∈ (C x)ᶜ) : (C x)ᶜ ⊆ C y := by
    intro z hz
    by_contra h
    obtain ⟨xy, mxy⟩ := miss x y (mem_compl.mp hy)
    obtain ⟨xz, mxz⟩ := miss x z (mem_compl.mp hz)
    obtain ⟨yz, myz⟩ := miss y z h
    obtain ⟨A, hA, ha⟩ := triples {x, y, z} (by simp [xy, xz, yz])
    obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp ha
    have := mxy A hA
    have := mxz A hA
    have := myz A hA
    simp only [mem_inter, mem_insert, mem_singleton] at ha hb
    grind
  -- A minimum neighborhood and its complement each contribute at least
  -- the square of their size to the sum of closed degrees.
  obtain ⟨x, _, hmin⟩ := exists_min_image (univ : Finset (Fin n))
    (fun y => (C y).card) ⟨⟨0, Nat.pos_of_ne_zero hn⟩, mem_univ _⟩
  have lower : n ^ 2 ≤ 2 * ∑ y, (C y).card := by
    calc
      n ^ 2 = ((C x).card + (C x)ᶜ.card) ^ 2 := by rw [card_add_card_compl, Fintype.card_fin]
      _ ≤ 2 * ((C x).card ^ 2 + (C x)ᶜ.card ^ 2) := add_sq_le
      _ = 2 * ((∑ _y ∈ C x, (C x).card) + ∑ _y ∈ (C x)ᶜ, (C x)ᶜ.card) := by
        simp [sq]
      _ ≤ 2 * ((∑ y ∈ C x, (C y).card) + ∑ y ∈ (C x)ᶜ, (C y).card) := by
        exact Nat.mul_le_mul_left _ (Nat.add_le_add
          (sum_le_sum fun y _ => hmin y (mem_univ _))
          (sum_le_sum fun y hy => card_le_card (clique x y hy)))
      _ = _ := by rw [sum_add_sum_compl]
  -- Count a covered pair once for each support containing it.
  have localBound (x : Fin n) :
      (C x).card ≤ (∑ A ∈ L, if x ∈ A then A.card - 1 else 0) + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    rw [← sum_filter]
    refine card_biUnion_le.trans (sum_le_sum fun A hA => ?_)
    exact (card_erase_of_mem (mem_filter.mp hA).2).le
  have upper : ∑ x, (C x).card ≤ (∑ A ∈ L, A.card * (A.card - 1)) + n := by
    refine (sum_le_sum fun x _ => localBound x).trans ?_
    rw [sum_add_distrib, sum_comm]
    simp
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  rw [sq] at lower
  omega
