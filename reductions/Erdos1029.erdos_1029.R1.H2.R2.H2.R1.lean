import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R2

namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R2_H2_R1

open SimpleGraph

/-- The elementary uniform hypergraph transversal bound. If every matching
uses at most b vertices, some set of at most b vertices meets every edge. -/
def H1 : Prop :=
  ∀ (N k b : ℕ) (P : Finset (Fin N) → Prop), 1 ≤ k →
    (∀ S, P S → S.card = k) →
    (∀ F : Finset (Finset (Fin N)), (∀ S ∈ F, P S) →
      (F : Set (Finset (Fin N))).PairwiseDisjoint id → F.card * k ≤ b) →
    ∃ D : Finset (Fin N), D.card ≤ b ∧ ∀ S, P S → ¬ Disjoint S D

/-- For each colour separately, rule out a packing of k-cliques covering
more than one third of the vertices. Overlapping copies are unrestricted. -/
def H2 : Prop :=
  ∀ a : ℕ, ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ G : SimpleGraph (Fin (3 * n)), ∀ C : SimpleGraph (Fin (3 * n)),
      C = G ∨ C = Gᶜ → ∀ F : Finset (Finset (Fin (3 * n))),
      (∀ S ∈ F, C.IsNClique k S) →
      (F : Set (Finset (Fin (3 * n)))).PairwiseDisjoint id → F.card * k ≤ n

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H2_R2.H2 := by
  classical
  intro hit pack a
  obtain ⟨M, hM⟩ := pack a
  refine ⟨M, fun s hs => ?_⟩
  let k := 2 * (2 * s + 1)
  let n := a * (k * 2 ^ (2 * s + 1))
  have hk : 1 ≤ k := by unfold k; omega
  obtain ⟨G, hG⟩ := hM s hs
  obtain ⟨D, hd, red⟩ := hit (3*n) k n (G.IsNClique k) hk
    (fun _ h => h.2) (hG G (Or.inl rfl))
  obtain ⟨E, he, blue⟩ := hit (3*n) k n (Gᶜ.IsNClique k) hk
    (fun _ h => h.2) (hG Gᶜ (Or.inr rfl))
  have hsize : n ≤ (D ∪ E)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have hu := Finset.card_union_le D E
    omega
  obtain ⟨W, hw, hc⟩ := Finset.exists_subset_card_eq hsize
  let B := Finset.univ.filter (fun S : Finset (Fin (3*n)) =>
    G.IsNClique k S ∨ Gᶜ.IsNClique k S)
  have avoid : ∀ S ∈ B, ¬ S ⊆ W := by
    intro S hS hsub
    have dis : Disjoint S (D ∪ E) := Finset.disjoint_left.mpr
      fun _ hx => Finset.mem_compl.mp (hw (hsub hx))
    rcases (Finset.mem_filter.mp hS).2 with h | h
    · exact red S h (Finset.disjoint_union_right.mp dis).1
    · exact blue S h (Finset.disjoint_union_right.mp dis).2
  obtain ⟨J, hj, hj'⟩ :=
    OMA.R_Erdos1029_erdos_1029_R1_H2_R2.cliqueFree_of_indep G B
      (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) W hc avoid
  refine ⟨n, J, ∅, 1, zero_le_one, le_rfl, by simp, ?_, by simp [n, k]⟩
  intro S h
  exact (h.elim (hj S) (hj' S)).elim

end OMA.R_Erdos1029_erdos_1029_R1_H2_R2_H2_R1
