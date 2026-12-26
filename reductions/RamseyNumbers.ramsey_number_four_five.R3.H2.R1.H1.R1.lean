import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1

/-! Reduce the order-16 cone to its two candidate isomorphism classes. -/
-- Credit: @bde-labs

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1

open Finset SimpleGraph

private def graphOfRows (rows : Array Nat) : SimpleGraph (Fin 16) where
  Adj i j := i ≠ j ∧ rows[min i.val j.val]!.testBit (max i.val j.val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [min_comm, max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def B1 : SimpleGraph (Fin 16) :=
  graphOfRows #[63584, 53976, 46424, 44198, 52006, 52249, 45575, 7946,
    26260, 10706, 20908, 12985, 19655, 19277, 13619, 127]

private def B2 : SimpleGraph (Fin 16) :=
  graphOfRows #[45792, 51664, 52776, 42836, 47402, 40085, 58507, 3939,
    5786, 10637, 20972, 25270, 25905, 23129, 15430, 127]


private def Glues (B : SimpleGraph (Fin 16)) : Prop :=
  ∀ (A : SimpleGraph (Fin 8)) (D : Fin 8 → Finset (Fin 16)),
    A.CliqueFree 3 → Aᶜ.CliqueFree 5 →
    (∀ i, ∃ T, Bᶜ.IsNClique 3 T ∧ Disjoint T (D i)) →
    (∀ (S : Finset (Fin 8)) (T : Finset (Fin 16)),
      Aᶜ.IsClique ↑S → Bᶜ.IsClique ↑T → 5 ≤ S.card + T.card →
      ∃ i ∈ S, ∃ j ∈ T, j ∈ D i) →
    ∃ (S : Finset (Fin 8)) (T : Finset (Fin 16)),
      A.IsClique ↑S ∧ B.IsClique ↑T ∧ 4 ≤ S.card + T.card ∧ ∀ i ∈ S, T ⊆ D i


private theorem mapClique {G H : SimpleGraph (Fin 16)} (f : G ↪g H)
    {T : Finset (Fin 16)} (hT : G.IsClique ↑T) :
    H.IsClique ↑(T.map f.toEmbedding) := by
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  exact f.map_adj_iff.mpr (hT hi hj (fun eq => hxy (congrArg f eq)))

private theorem glues_of_iso {G H : SimpleGraph (Fin 16)} (e : G ≃g H)
    (h : Glues G) : Glues H := by
  intro A D ha hac hrow hcover
  let f := e.toEmbedding
  let g := e.symm.toEmbedding
  let D' (i : Fin 8) := (D i).map g.toEmbedding
  have f_mem (i : Fin 8) (j : Fin 16) : j ∈ D' i ↔ e j ∈ D i := by
    change j ∈ (D i).map g.toEmbedding ↔ _
    exact ⟨fun hj => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      simpa [g] using hk,
      fun hj => Finset.mem_map.mpr ⟨e j, hj, by simp [g]⟩⟩
  have row (i : Fin 8) : ∃ T, Gᶜ.IsNClique 3 T ∧ Disjoint T (D' i) := by
    obtain ⟨T, ht, hd⟩ := hrow i
    refine ⟨T.map g.toEmbedding, ⟨?_, by simpa using ht.card_eq⟩, ?_⟩
    · exact mapClique (SimpleGraph.Embedding.complEquiv g) ht.isClique
    · apply Finset.disjoint_left.mpr
      intro j hj hjd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      apply Finset.disjoint_left.mp hd hk
      simpa [g] using (f_mem i (g k)).mp hjd
  have cover (S : Finset (Fin 8)) (T : Finset (Fin 16)) (hs : Aᶜ.IsClique ↑S)
      (ht : Gᶜ.IsClique ↑T) (hc : 5 ≤ S.card + T.card) :
      ∃ i ∈ S, ∃ j ∈ T, j ∈ D' i := by
    obtain ⟨i, hi, k, hk, hkd⟩ := hcover S (T.map f.toEmbedding) hs
      (mapClique (SimpleGraph.Embedding.complEquiv f) ht) (by simpa using hc)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    exact ⟨i, hi, j, hj, (f_mem i j).mpr hkd⟩
  obtain ⟨S, T, hs, ht, hc, hd⟩ := h A D' ha hac row cover
  refine ⟨S, T.map f.toEmbedding, hs, mapClique f ht, by simpa using hc, ?_⟩
  intro i hi k hk
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
  exact (f_mem i j).mp (hd i hi hj)

def H1 : Prop :=
  ∀ B : SimpleGraph (Fin 16), B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
    Nonempty (B1 ≃g B) ∨ Nonempty (B2 ≃g B)

def H2 : Prop := Glues B1

def H3 : Prop := Glues B2

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1.H1 := by
  intro h1 h2 h3 A B D ha hac hb hbc hrow hcover _
  rcases h1 B hb hbc with h | h
  · obtain ⟨e⟩ := h
    exact glues_of_iso e h2 A D ha hac hrow hcover
  · obtain ⟨e⟩ := h
    exact glues_of_iso e h3 A D ha hac hrow hcover

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1
