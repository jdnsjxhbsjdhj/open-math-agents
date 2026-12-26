import OMAReductions.R_Erdos151_erdos_151_R3

namespace OMA.R_Erdos151_erdos_151_R3_H4_R2

open Finset SimpleGraph
open scoped Classical

/-- The smaller Ramsey bound R(3,7) ≤ 23, in subset form. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (C : Finset (Fin n)),
  G.CliqueFree 3 → 23 ≤ C.card → ∃ S ⊆ C, G.IsNIndepSet 7 S

/-- On a (3,7)-Ramsey core of order 20 to 22, a family of 27 - |C|
independent blocks of size at most six fails the following covering test.
Some independent S misses at least 8 - |S| blocks. Only the induced
graph on C is used, and the indices have no graph structure. -/
def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (C D : Finset (Fin n)),
  G.CliqueFree 3 → 20 ≤ C.card → C.card ≤ 22 → C.card + D.card = 27 →
  (∀ S ⊆ C, G.IsIndepSet (S : Set (Fin n)) → S.card ≤ 6) →
  ∀ B : Fin n → Finset (Fin n),
    (∀ i ∈ D, B i ⊆ C ∧ G.IsIndepSet (B i : Set (Fin n)) ∧ (B i).card ≤ 6) →
    ∃ S ⊆ C, G.IsIndepSet (S : Set (Fin n)) ∧
      8 ≤ S.card + (D.filter fun i => Disjoint S (B i)).card

/-- Two finite lower-bound certificates. -/
def H3 : Prop :=
  (∃ G : SimpleGraph (Fin 39), G.CliqueFree 3 ∧
    ∀ S : Finset (Fin 39), G.IsIndepSet (S : Set (Fin 39)) → S.card ≤ 9) ∧
  (∃ G : SimpleGraph (Fin 46), G.CliqueFree 3 ∧
    ∀ S : Finset (Fin 46), G.IsIndepSet (S : Set (Fin 46)) → S.card ≤ 10)

lemma restrict_bound {m n k : ℕ} (hm : m ≤ n)
    (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 3)
    (hb : ∀ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) → S.card ≤ k) :
    Erdos151.H m ≤ k := by
  let e := Fin.castLEEmb hm
  have hf : (G.comap e).CliqueFree 3 :=
    hg.comap ⟨⟨⟨e, fun {_ _} h => h⟩, e.injective⟩⟩
  obtain ⟨S, hs⟩ := OMA.R_Erdos151_erdos_151_R3.H_attained _ hf
  rw [← hs.card_eq, ← card_map (f := e)]
  apply hb
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  obtain ⟨b, hb', rfl⟩ := mem_map.mp hy
  exact hs.isIndepSet ha hb' (fun h => hxy (congrArg e h))

lemma eight (small : H1) (test : H2) {n : ℕ} (hn : 28 ≤ n)
    (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 3) :
    ∃ S, G.IsNIndepSet 8 S := by
  by_contra bad
  have bound (S : Finset (Fin n)) (hs : G.IsIndepSet (S : Set (Fin n))) :
      S.card ≤ 7 := by
    by_contra! h
    obtain ⟨T, ht, he⟩ := exists_subset_card_eq (show 8 ≤ S.card by omega)
    exact bad ⟨T, hs.mono (coe_subset.mpr ht), he⟩
  obtain ⟨U, -, hu⟩ := exists_subset_card_eq
    (show 28 ≤ (univ : Finset (Fin n)).card by simpa using hn)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < U.card by omega)
  let D := (U.erase v).filter (G.Adj v)
  let C := U.erase v \ D
  have hd : G.IsIndepSet (D : Set (Fin n)) :=
    (isIndepSet_neighborSet_of_triangleFree G hg v).mono fun _ hx => (mem_filter.mp hx).2
  have sum : C.card + D.card = 27 := by
    unfold C
    rw [card_sdiff_add_card_eq_card (filter_subset _ _), card_erase_of_mem hv, hu]
  have core (S : Finset (Fin n)) (hS : S ⊆ C)
      (hi : G.IsIndepSet (S : Set (Fin n))) : S.card ≤ 6 := by
    have hvS : v ∉ S := fun h => notMem_erase _ _ (mem_sdiff.mp (hS h)).1
    have hnew : G.IsIndepSet (↑(insert v S) : Set (Fin n)) := by
      rw [← isClique_compl, coe_insert]
      have hc : Gᶜ.IsClique (S : Set (Fin n)) := by rwa [isClique_compl]
      apply hc.insert
      intro w hw hne
      obtain ⟨hw', hout⟩ := mem_sdiff.mp (hS hw)
      exact ⟨hne, fun h => hout (mem_filter.mpr ⟨hw', h⟩)⟩
    have := bound _ hnew
    rw [card_insert_of_notMem hvS] at this
    omega
  have upper : C.card ≤ 22 := by
    by_contra! h
    obtain ⟨S, hs, hi⟩ := small n G C hg h
    exact absurd hi.card_eq (by have := core S hs hi.isIndepSet; omega)
  let B := fun i => C.filter (G.Adj i)
  have blocks (i : Fin n) (_ : i ∈ D) :
      B i ⊆ C ∧ G.IsIndepSet (B i : Set (Fin n)) ∧ (B i).card ≤ 6 := by
    have hi : G.IsIndepSet (B i : Set (Fin n)) :=
      (isIndepSet_neighborSet_of_triangleFree G hg i).mono fun _ hx => (mem_filter.mp hx).2
    exact ⟨filter_subset _ _, hi, core _ (filter_subset _ _) hi⟩
  obtain ⟨S, hs, hi, large⟩ := test n G C D hg (by have := bound D hd; omega)
    upper sum core B blocks
  let T := D.filter fun i => Disjoint S (B i)
  have dis : Disjoint S T := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (hs hx)).2 (mem_filter.mp hy).1
  have cross (x y : Fin n) (hx : x ∈ S) (hy : y ∈ T) : ¬ G.Adj y x :=
    fun h => disjoint_left.mp (mem_filter.mp hy).2 hx (mem_filter.mpr ⟨hs hx, h⟩)
  have both : G.IsIndepSet (↑(S ∪ T) : Set (Fin n)) := by
    intro x hx y hy ne
    rcases mem_union.mp hx with a | a <;> rcases mem_union.mp hy with b | b
    · exact hi a b ne
    · exact fun h => cross x y a b h.symm
    · exact cross y x b a
    · exact hd (mem_filter.mp a).1 (mem_filter.mp b).1 ne
  have h := bound _ both
  rw [card_union_of_disjoint dis] at h
  exact (Nat.not_le_of_gt large) h

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_R3.H4 := by
  rintro small test ⟨⟨F, hf, bf⟩, ⟨G, hg, bg⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    unfold Erdos151.H
    refine le_csSup ?_ ?_
    · refine ⟨m, ?_⟩
      intro k hk
      obtain ⟨S, hs⟩ := hk (⊥ : SimpleGraph (Fin m)) (cliqueFree_bot (by norm_num))
      simpa [hs.card_eq] using card_le_univ S
    · exact eight small test hm
  · intro m hm
    by_contra! h
    have := restrict_bound (show m ≤ 39 by omega) F hf bf
    omega
  · intro m hm
    by_contra! h
    have := restrict_bound (show m ≤ 46 by omega) G hg bg
    omega

end OMA.R_Erdos151_erdos_151_R3_H4_R2
