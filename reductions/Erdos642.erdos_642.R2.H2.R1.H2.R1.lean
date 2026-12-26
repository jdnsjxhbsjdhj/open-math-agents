import OMAReductions.R_Erdos642_erdos_642_R2_H2_R1

namespace OMA.R_Erdos642_erdos_642_R2_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

/-- Mader's connectivity theorem in minimum degree form. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
    (∀ v, d < G.degree v) →
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : H →g G), Function.Injective f ∧
      k < m ∧ ∀ S : Finset (Fin m), S.card < k → (H.induce ((↑S : Set (Fin m))ᶜ)).Connected

/-- Alternating around a complete four-by-four biclique visits all eight vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (a b : Fin 4 ↪ Fin n),
    (∀ i j, G.Adj (a i) (b j)) →
    ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 ∧
      (∀ i, a i ∈ c.support) ∧ (∀ j, b j ∈ c.support)

/-- Remaining extremal case: find a cycle spanning twice its length in edges
under high vertex connectivity and exclusion of K₄,₄. -/
def H3 : Prop :=
  ∃ k : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), k < n →
    (∀ S : Finset (Fin n), S.card < k → (G.induce ((↑S : Set (Fin n))ᶜ)).Connected) → G.IsBipartite →
    (∀ a b : Fin 4 ↪ Fin n, ¬ ∀ i j, G.Adj (a i) (b j)) →
    ∃ (v : Fin n) (c : G.Walk v v) (E : Finset (Sym2 (Fin n))),
      c.IsCycle ∧ 2 * c.length ≤ E.card ∧ ∀ e ∈ E,
      ∃ x y, e = s(x,y) ∧ G.Adj x y ∧ x ∈ c.support ∧ y ∈ c.support

theorem sparse {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : Erdos642.CyclesHaveMoreVerticesThanChords G)
    {v : Fin n} (c : G.Walk v v) (hc : c.IsCycle) (E : Finset (Sym2 (Fin n)))
    (he : ∀ e ∈ E,
      ∃ x y, e = s(x,y) ∧ G.Adj x y ∧ x ∈ c.support ∧ y ∈ c.support) : E.card < 2 * c.length := by
  let C : Set (Sym2 (Fin n)) := {e | c.IsChord e}
  have sub : E ⊆ c.edges.toFinset ∪ C.toFinset := by
    intro e hem
    obtain ⟨x,y,rfl,hxy,hx,hy⟩ := he e hem
    by_cases ht : s(x,y) ∈ c.edges
    · exact mem_union_left _ (List.mem_toFinset.mpr ht)
    · exact mem_union_right _ (Set.mem_toFinset.mpr
        (Walk.isChord_sym2Mk.mpr ⟨hxy, ht, hx, hy⟩))
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have hl := List.toFinset_card_le c.edges
  rw [Walk.length_edges] at hl
  have hC : C.ncard < c.length := h v c hc
  rw [Set.toFinset_card] at bound
  rw [← Set.fintypeCard_eq_ncard] at hC
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos642_erdos_642_R2_H2_R1.H2 := by
  rintro extract alternate ⟨k, rich⟩
  obtain ⟨d, hd⟩ := extract k
  refine ⟨d, ?_⟩
  intro n G hn hb hdeg thin
  obtain ⟨m,H,f,hf,hr⟩ := hd n G hn hdeg
  have ht := OMA.R_Erdos642_erdos_642_R2_H2_R1.thin_of_hom f hf thin
  have free : ∀ a b : Fin 4 ↪ Fin m, ¬ ∀ i j, H.Adj (a i) (b j) := by
    intro a b hab
    obtain ⟨v,c,hc,hl,ha,hb'⟩ := alternate m H a b hab
    let F : Fin 4 × Fin 4 → Sym2 (Fin m) := fun p => s(a p.1,b p.2)
    have inj : Function.Injective F := by
      rintro ⟨i,j⟩ ⟨u,w⟩ eq
      change s(a i,b j) = s(a u,b w) at eq
      rcases Sym2.eq_iff.mp eq with h | h
      · exact Prod.ext (a.injective h.1) (b.injective h.2)
      · exact ((hab i w).ne h.1).elim
    have lt := sparse ht c hc (univ.image F) (by
      intro e he
      obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp he
      exact ⟨a i,b j,rfl,hab i j,ha i,hb' j⟩)
    rw [card_image_of_injective _ inj, card_univ, hl] at lt
    norm_num at lt
  obtain ⟨v,c,E,hc,hle,he⟩ := rich m H hr.1 hr.2 (Colorable.of_hom f hb) free
  exact (sparse ht c hc E he).not_ge hle

end OMA.R_Erdos642_erdos_642_R2_H2_R1_H2_R1
