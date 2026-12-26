import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2

/-!
For an edge uv, freeze the proper colouring on N(u) ∪ N(v). On the remaining
vertices W we can use either orientation of a cut T. Boundary edges cost
exactly once across both orientations. Thus the local search can ignore their
individual endpoints and use only their number.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R1

open SimpleGraph Finset

open scoped Classical in
/-- Two orientations of a partial cut against a properly coloured complement. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (W A T : Finset (Fin 25)),
    Disjoint W A → T ⊆ W →
    (∀ x y : Fin 25, G.Adj x y → x ∉ W → y ∉ W → ¬ (x ∈ A ↔ y ∈ A)) →
    (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ (A ∪ T) ↔ y ∈ (A ∪ T)))).card +
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ (A ∪ (W \ T)) ↔ y ∈ (A ∪ (W \ T))))).card =
        (G.edgeFinset.filter (fun e => ¬ (∀ x ∈ e, ∀ y ∈ e, (x ∈ W ↔ y ∈ W)))).card +
        2 * (G.edgeFinset.filter (fun e => (∀ x ∈ e, x ∈ W) ∧
          (∀ x ∈ e, ∀ y ∈ e, (x ∈ T ↔ y ∈ T)))).card

open scoped Classical in
/-- Find an edge whose common non-neighbours admit a sufficiently cheap cut. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    93 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 96 → (∀ v, G.degree v ≤ 13) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∃ u v : Fin 25, G.Adj u v ∧
      let W := (G.neighborFinset u ∪ G.neighborFinset v)ᶜ
      ∃ T : Finset (Fin 25), T ⊆ W ∧
        (G.edgeFinset.filter (fun e => ¬ (∀ x ∈ e, ∀ y ∈ e, (x ∈ W ↔ y ∈ W)))).card +
        2 * (G.edgeFinset.filter (fun e => (∀ x ∈ e, x ∈ W) ∧
          (∀ x ∈ e, ∀ y ∈ e, (x ∈ T ↔ y ∈ T)))).card ≤ 51

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2.H1 := by
  classical
  intro flip localCut G _ tf maximal common lo hi degrees neighborhoods edges
  obtain ⟨u, v, uv, h⟩ :=
    localCut G tf maximal common lo hi degrees neighborhoods edges
  let W := (G.neighborFinset u ∪ G.neighborFinset v)ᶜ
  obtain ⟨T, sub, bound⟩ := h
  have dis : Disjoint W (G.neighborFinset u) := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    exact Finset.mem_compl.mp hx (Finset.mem_union.mpr (Or.inl hu))
  have outside (x : Fin 25) (hx : x ∉ W) (hu : x ∉ G.neighborFinset u) :
      G.Adj v x := by
    have hx' : x ∈ G.neighborFinset u ∪ G.neighborFinset v := by
      by_contra hn
      exact hx (Finset.mem_compl.mpr hn)
    have hv := (Finset.mem_union.mp hx').resolve_left hu
    rw [mem_neighborFinset] at hv
    exact hv
  have proper : ∀ x y : Fin 25, G.Adj x y → x ∉ W → y ∉ W →
      ¬ (x ∈ G.neighborFinset u ↔ y ∈ G.neighborFinset u) := by
    intro x y xy hx hy eq
    by_cases hu : x ∈ G.neighborFinset u
    · have hyu := eq.mp hu
      rw [mem_neighborFinset] at hu hyu
      exact tf {u, x, y} (is3Clique_triple_iff.2
        ⟨hu, hyu, xy⟩)
    · exact tf {v, x, y} (is3Clique_triple_iff.2
        ⟨outside x hx hu, outside y hy (mt eq.mpr hu), xy⟩)
  have total := (flip G W (G.neighborFinset u) T dis sub proper).le.trans bound
  have choose (a b : ℕ) (hab : a + b ≤ 51) : a ≤ 25 ∨ b ≤ 25 := by omega
  rcases choose _ _ total with left | right
  · exact ⟨G.neighborFinset u ∪ T, left⟩
  · exact ⟨G.neighborFinset u ∪ (W \ T), right⟩

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R1
