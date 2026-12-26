import OMAReductions.R_Erdos151_erdos_151_R2

namespace OMA.R_Erdos151_erdos_151_R2_H3_R2

open Finset SimpleGraph
open scoped Classical

/-- Independent vertices can be exchanged simultaneously because a clique
can lose at most one covering vertex. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (T D X : Finset (Fin m)),
    G.IsCliqueTransversal T → G.IsIndepSet (X : Set (Fin m)) →
    (∀ x ∈ X, ∀ t, G.IsBigMaximalClique t → x ∈ t →
        (∀ y ∈ t, y ∈ T → y = x) → ∃ z ∈ t, z ∈ D) → G.IsCliqueTransversal ((T \ X) ∪ D)

/-- A local expansion problem. For a large cover, find a small set D outside
it releasing more than |D| pairwise nonadjacent vertices in the cover. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    6 ≤ Erdos151.H (n + 1) → Erdos151.H n < Erdos151.H (n + 1) →
    ¬ G.CliqueFree 4 →
    (∀ v, (Finset.univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    (∀ K A : Finset (Fin (n + 1)), G.IsClique (K : Set (Fin (n + 1))) → A ⊂ K →
      A.card + Erdos151.H (n + 1 -
        (K ∪ A.biUnion (fun x => Finset.univ.filter (G.Adj x))).card) <
        Erdos151.H (n + 1)) →
    ∀ T : Finset (Fin (n + 1)), G.IsCliqueTransversal T →
      n + 1 - Erdos151.H (n + 1) < T.card →
      (∀ v, (univ.filter (G.Adj v)).card ≤ Tᶜ.card) →
      ∃ D X : Finset (Fin (n + 1)), D ⊆ Tᶜ ∧ X ⊆ T ∧
        G.IsIndepSet (X : Set (Fin (n + 1))) ∧
        (∀ x ∈ X, ∀ t, G.IsBigMaximalClique t → x ∈ t →
        (∀ y ∈ t, y ∈ T → y = x) → ∃ z ∈ t, z ∈ D) ∧ D.card < X.card

theorem exchange : H1 := by
  intro m G T D X hT hi hr t ht
  obtain ⟨x, hx, hxT⟩ := hT t ht
  by_cases h : ∃ y ∈ t, y ∈ T \ X
  · obtain ⟨y, hy, hy'⟩ := h
    exact ⟨y, hy, mem_union_left _ hy'⟩
  have lost (y : Fin m) (hy : y ∈ t) (hyT : y ∈ T) : y ∈ X := by
    by_contra hn
    exact h ⟨y, hy, mem_sdiff.mpr ⟨hyT, hn⟩⟩
  have hxX := lost x hx hxT
  have priv : ∀ y ∈ t, y ∈ T → y = x := by
    intro y hy hyT
    by_contra ne
    exact hi (lost y hy hyT) hxX ne (ht.1.1 hy hx ne)
  obtain ⟨z, hz, hzD⟩ := hr x hxX t ht hx priv
  exact ⟨z, hz, mem_union_right _ hzD⟩

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R2.H3 := by
  intro swap expand n G h6 hj hk hd hf he
  have hn : {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}.Nonempty := by
    refine ⟨univ.card, univ, ?_, rfl⟩
    intro t ht
    obtain ⟨x, _, hx, _, _⟩ := one_lt_card_iff.mp ht.2
    exact ⟨x, hx, mem_univ _⟩
  obtain ⟨T, hT, hs⟩ := Nat.sInf_mem hn
  change T.card = G.cliqueTransversalNumber at hs
  by_contra! bad
  have deg (v : Fin (n + 1)) : (univ.filter (G.Adj v)).card ≤ Tᶜ.card := by
    let N := univ.filter (G.Adj v)
    have cov : G.IsCliqueTransversal Nᶜ := by
      intro t ht
      by_contra! h
      have adj (w : Fin (n + 1)) (hw : w ∈ t) : G.Adj v w :=
        (mem_filter.mp (not_not.mp (by simpa only [mem_compl] using h w hw :
          ¬ w ∉ N))).2
      have hc : G.IsClique (↑(insert v t) : Set (Fin (n + 1))) := by
        rw [coe_insert]
        exact ht.1.1.insert (fun w hw _ => adj w hw)
      exact G.irrefl (adj v (ht.1.2 hc (subset_insert _ _) (mem_insert_self _ _)))
    have le : G.cliqueTransversalNumber ≤ Nᶜ.card := csInf_le' ⟨Nᶜ, cov, rfl⟩
    rw [card_compl] at le ⊢
    change N.card ≤ _
    have := card_le_univ N
    omega
  obtain ⟨D, X, _, sub, hi, hr, lt⟩ :=
    expand n G h6 hj hk hd hf he T hT (by omega) deg
  have cov := swap _ G T D X hT hi hr
  have le : G.cliqueTransversalNumber ≤ ((T \ X) ∪ D).card := csInf_le' ⟨_, cov, rfl⟩
  have bound := le.trans (card_union_le _ _)
  rw [card_sdiff_of_subset sub] at bound
  have := card_le_card sub
  omega

end OMA.R_Erdos151_erdos_151_R2_H3_R2
