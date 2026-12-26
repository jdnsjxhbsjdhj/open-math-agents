import OMAReductions.R_arxiv_2205_09237_R1
import Mathlib

-- Credit: @ordinarybob

-- Credit: @bigdegenenergy

/-!
Escalante's theorem for the clique operator, in the form of `arxiv-2205.09237.R1.H2`:
the clique graph of a finite clique-Helly graph is clique-Helly.

Proof. Let `family` be pairwise intersecting maximal cliques of `K(G)`.
1. Each member `A` is a set of pairwise intersecting maximal cliques of `G`, so the Helly
   property of `G` gives a vertex `f A` that lies in every clique of `A`.
2. Two members `A`, `B` share a clique `C` of `G`; `C` contains `f A` and `f B`, so the
   vertices `f A` form a complete set of `G`.
3. This complete set lies in a maximal clique `Q` of `G` (finite vertex set).
4. `Q` meets every clique in `A` (at `f A`), so `insert Q A` is complete in `K(G)`; by
   maximality of `A`, `Q ∈ A`. Hence `Q` is a common vertex of the family.
-/

open OMA.S_arxiv_2205_09237 (Clique cliqueGraph IsHelly)

theorem OMA.solution : OMA.R_arxiv_2205_09237_R1.H2 := by
  intro G hfin hG family hne hpair
  have : Finite G.Vertex := hfin
  -- adjacency in the clique graph, with the vertex type written as `Clique G`
  have adj_of : ∀ C D : Clique G, C ≠ D → (C.val ∩ D.val).Nonempty →
      (cliqueGraph G).graph.Adj C D := by
    intro C D h1 h2
    exact (show C ≠ D ∧ (C.val ∩ D.val).Nonempty from ⟨h1, h2⟩)
  have adj_inter : ∀ C D : Clique G, (cliqueGraph G).graph.Adj C D →
      (C.val ∩ D.val).Nonempty := by
    intro C D h
    have h' : C ≠ D ∧ (C.val ∩ D.val).Nonempty := h
    exact h'.2
  -- Step 1: a common vertex for every maximal clique of `K(G)`
  have h1 : ∀ A : Clique (cliqueGraph G), ∃ v : G.Vertex,
      ∀ C : Clique G, C ∈ (A.val : Set (Clique G)) → v ∈ C.val := by
    intro A
    obtain ⟨hAne, hAcl, -⟩ := A.property
    refine hG A.val hAne ?_
    intro C hC D hD
    by_cases hCD : C = D
    · subst hCD
      obtain ⟨x, hx⟩ := C.property.1
      exact ⟨x, hx, hx⟩
    · exact adj_inter C D (hAcl hC hD hCD)
  choose f hf using h1
  -- Step 2: the chosen vertices form a complete set
  have hW : G.graph.IsClique (f '' family) := by
    intro x hx y hy hxy
    obtain ⟨A, hA, rfl⟩ := hx
    obtain ⟨B, hB, rfl⟩ := hy
    obtain ⟨C, hCA, hCB⟩ := hpair A hA B hB
    have hCcl : G.graph.IsClique (show Clique G from C).val := (show Clique G from C).property.2.1
    exact hCcl (hf A C hCA) (hf B C hCB) hxy
  -- Step 3: extend to a maximal clique
  obtain ⟨Q, hWQ, hQmax⟩ :=
    Finite.exists_le_maximal (p := fun S : Set G.Vertex => G.graph.IsClique S) hW
  have hWQ' : f '' family ⊆ Q := hWQ
  obtain ⟨A0, hA0⟩ := hne
  have hQne : Q.Nonempty := ⟨f A0, hWQ' ⟨A0, hA0, rfl⟩⟩
  have hQcl : G.graph.IsClique Q := hQmax.prop
  have hQtop : ∀ T : Set G.Vertex, Q ⊆ T → G.graph.IsClique T → T = Q := by
    intro T hQT hT
    have hTQ : T ⊆ Q := hQmax.le_of_ge hT hQT
    exact Set.Subset.antisymm hTQ hQT
  obtain ⟨Qc, hQc⟩ : ∃ Qc : Clique G, Qc.val = Q :=
    ⟨(show {S : Set G.Vertex // S.Nonempty ∧ G.graph.IsClique S ∧
        ∀ T : Set G.Vertex, S ⊆ T → G.graph.IsClique T → T = S} from
        ⟨Q, hQne, hQcl, hQtop⟩), rfl⟩
  -- Step 4: `Qc` lies in every member of the family
  refine ⟨Qc, ?_⟩
  intro A hA
  obtain ⟨hAne, hAcl, hAmax⟩ := A.property
  have key : ∀ C : Clique G, C ∈ (A.val : Set (Clique G)) → (C.val ∩ Qc.val).Nonempty := by
    intro C hC
    refine ⟨f A, hf A C hC, ?_⟩
    rw [hQc]
    exact hWQ' ⟨A, hA, rfl⟩
  have hins : (cliqueGraph G).graph.IsClique (insert Qc (A.val : Set (Clique G))) := by
    intro C hC D hD hCD
    rcases Set.mem_insert_iff.mp hC with hC1 | hC1 <;>
      rcases Set.mem_insert_iff.mp hD with hD1 | hD1
    · exact absurd (hC1.trans hD1.symm) hCD
    · obtain ⟨x, hx1, hx2⟩ := key D hD1
      refine adj_of C D hCD ⟨x, ?_, hx1⟩
      rw [hC1]
      exact hx2
    · obtain ⟨x, hx1, hx2⟩ := key C hC1
      refine adj_of C D hCD ⟨x, hx1, ?_⟩
      rw [hD1]
      exact hx2
    · exact hAcl hC1 hD1 hCD
  have heq := hAmax (insert Qc (A.val : Set (Clique G))) (Set.subset_insert _ _) hins
  have hmem : Qc ∈ insert Qc (A.val : Set (Clique G)) := Set.mem_insert _ _
  rw [heq] at hmem
  exact hmem
