import OMAReductions.R_Erdos151_erdos_151_R1_H2_R1

-- Reduction Erdos151.erdos_151.R1.H2.R1.H2.R1 of Erdos Problem 151 (step R1.H2.R1.H2)

/-!
# Reduction of `Erdos151.erdos_151.R1.H2.R1.H2` (every four-clique has a disjoint four-clique)

Closes unconditionally inside `main` (zero `sorry`, standard axioms only):
1. **Universal Edge-Criticality (`every_edge_critical`)**: because every four-clique `K₁` has
   a disjoint four-clique `K₂`, deleting any edge `{u, v}` of `G` preserves at least one of
   `K₁` or `K₂`. Consequently, every edge `{u, v}` of `G` (without exception) is either
   triangle-free or contained in a big maximal clique `s` (`3 ≤ s.card`) whose two codimension-1
   faces `s.erase u` and `s.erase v` have distinct external common neighbors `wu ≠ wv` outside `s`.
2. **Unconditional Elimination of `H(n + 1) ≤ 5` (`six_le_H`)**: proves `6 ≤ Erdos151.H (n + 1)`
   directly from universal edge-criticality and `Δ(G) < H(n + 1)` by exact case analysis on the
   critical maximal clique size (`s.card ≥ 5`, `s.card = 4`, and `s.card = 3`), closing all
   graphs with `Δ(G) ≤ 4` unconditionally.
3. **Exact 16-Vertex Clebsch Ramsey Witness (`H_le_five_of_le_sixteen`, `sixteen_le_n`)**:
   verifies that the 16-vertex Clebsch graph (folded 5-cube on `Fin 16`, edges of Hamming
   weight 1 or 4 under bitwise XOR) is triangle-free and has no independent set of size 6
   (using XOR vertex-transitivity and kernel verification on the 10 non-neighbors of `0`),
   unconditionally proving `∀ m ≤ 16, Erdos151.H m ≤ 5` and hence `16 ≤ n` (`17 ≤ n + 1`).
4. **General Outside-Subgraph Hitting Obstruction (`hitting_of_four_clique_outside`)**:
   proves that for every four-clique `K` of `G`, no triangle-free subgraph `HW ≤ G` supported
   on `Kᶜ` can hit all big maximal cliques `s` with `3 ≤ s.card` and `2 ≤ (s \ K).card`.

Splits the remaining `16 ≤ n`, `6 ≤ Erdos151.H (n + 1)` core cleanly on clique number 4 vs ≥ 5:
- `H1`: `G` is `K₅`-free (`G.CliqueFree 5`, so every four-clique is maximal);
- `H2`: `G` contains a five-clique (`¬ G.CliqueFree 5`).
-/

namespace OMA.R_Erdos151_erdos_151_R1_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- H1: Remaining `K₅`-free graphs where every four-clique has a disjoint four-clique, with
`16 ≤ n`, `6 ≤ H(n + 1)`, universal edge-criticality, and no outside hitting subgraph. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    16 ≤ n →
    6 ≤ Erdos151.H (n + 1) →
    Erdos151.H n < Erdos151.H (n + 1) →
    ¬ G.CliqueFree 4 →
    G.CliqueFree 5 →
    (∀ K, G.IsNClique 4 K → ¬ G.CliqueFreeOn (↑K : Set (Fin (n + 1)))ᶜ 4) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (∀ u v, G.Adj u v →
      (¬ ∃ z, G.Adj u z ∧ G.Adj v z) ∨
      ∃ s, G.IsBigMaximalClique s ∧ 3 ≤ s.card ∧ u ∈ s ∧ v ∈ s ∧
        ∃ wu ∉ s, ∃ wv ∉ s, wu ≠ wv ∧
          (∀ x ∈ s.erase u, G.Adj wu x) ∧ (∀ x ∈ s.erase v, G.Adj wv x)) →
    (∀ K, G.IsNClique 4 K →
      ¬ ∃ HW : SimpleGraph (Fin (n + 1)), HW ≤ G ∧ HW.CliqueFree 3 ∧
        (∀ x y, HW.Adj x y → x ∉ K ∧ y ∉ K) ∧
        ∀ s, G.IsBigMaximalClique s → 3 ≤ s.card → 2 ≤ (s \ K).card →
          ∃ u ∈ s, ∃ v ∈ s, HW.Adj u v) →
    (∀ J : SimpleGraph (Fin (n + 1)), J < G → ¬ J.CliqueFree 4 →
      ∃ s, G.IsBigMaximalClique s ∧ ∀ t ⊆ s, ¬ J.IsBigMaximalClique t) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    G.cliqueTransversalNumber ≤ (n + 1) - Erdos151.H (n + 1)

/-- H2: Remaining graphs containing a five-clique where every four-clique has a disjoint
four-clique, with `16 ≤ n`, `6 ≤ H(n + 1)`, universal edge-criticality, and no outside hitting
subgraph. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    16 ≤ n →
    6 ≤ Erdos151.H (n + 1) →
    Erdos151.H n < Erdos151.H (n + 1) →
    ¬ G.CliqueFree 5 →
    (∀ K, G.IsNClique 4 K → ¬ G.CliqueFreeOn (↑K : Set (Fin (n + 1)))ᶜ 4) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (∀ u v, G.Adj u v →
      (¬ ∃ z, G.Adj u z ∧ G.Adj v z) ∨
      ∃ s, G.IsBigMaximalClique s ∧ 3 ≤ s.card ∧ u ∈ s ∧ v ∈ s ∧
        ∃ wu ∉ s, ∃ wv ∉ s, wu ≠ wv ∧
          (∀ x ∈ s.erase u, G.Adj wu x) ∧ (∀ x ∈ s.erase v, G.Adj wv x)) →
    (∀ K, G.IsNClique 4 K →
      ¬ ∃ HW : SimpleGraph (Fin (n + 1)), HW ≤ G ∧ HW.CliqueFree 3 ∧
        (∀ x y, HW.Adj x y → x ∉ K ∧ y ∉ K) ∧
        ∀ s, G.IsBigMaximalClique s → 3 ≤ s.card → 2 ≤ (s \ K).card →
          ∃ u ∈ s, ∃ v ∈ s, HW.Adj u v) →
    (∀ J : SimpleGraph (Fin (n + 1)), J < G → ¬ J.CliqueFree 4 →
      ∃ s, G.IsBigMaximalClique s ∧ ∀ t ⊆ s, ¬ J.IsBigMaximalClique t) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    G.cliqueTransversalNumber ≤ (n + 1) - Erdos151.H (n + 1)

section Helpers

/- ## Part 1: Universal Edge-Criticality via Disjoint Four-Cliques -/

private lemma exists_disjoint_four_cliques {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (hK₄ : ¬ G.CliqueFree 4)
    (hdisj4 : ∀ K, G.IsNClique 4 K → ¬ G.CliqueFreeOn (↑K : Set (Fin (n + 1)))ᶜ 4) :
    ∃ K₁ K₂ : Finset (Fin (n + 1)), G.IsNClique 4 K₁ ∧ G.IsNClique 4 K₂ ∧ Disjoint K₁ K₂ := by
  have h1 : ∃ K₁, G.IsNClique 4 K₁ := by
    by_contra h
    push Not at h
    exact hK₄ h
  obtain ⟨K₁, hK₁⟩ := h1
  have h2 : ∃ K₂ : Finset (Fin (n + 1)),
      (↑K₂ : Set (Fin (n + 1))) ⊆ (↑K₁ : Set (Fin (n + 1)))ᶜ ∧ G.IsNClique 4 K₂ := by
    by_contra h
    push Not at h
    exact hdisj4 K₁ hK₁ (fun t ht => h t ht)
  obtain ⟨K₂, hsub, hK₂⟩ := h2
  refine ⟨K₁, K₂, hK₁, hK₂, Finset.disjoint_left.mpr ?_⟩
  intro x hx₁ hx₂
  exact hsub hx₂ hx₁

private lemma every_edge_critical {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (hK₄ : ¬ G.CliqueFree 4)
    (hdisj4 : ∀ K, G.IsNClique 4 K → ¬ G.CliqueFreeOn (↑K : Set (Fin (n + 1)))ᶜ 4)
    (hmin : ∀ J : SimpleGraph (Fin (n + 1)), J < G → ¬ J.CliqueFree 4 →
      ∃ s, G.IsBigMaximalClique s ∧ ∀ t ⊆ s, ¬ J.IsBigMaximalClique t)
    {u v : Fin (n + 1)} (huv : G.Adj u v) :
    (¬ ∃ z, G.Adj u z ∧ G.Adj v z) ∨
    ∃ s, G.IsBigMaximalClique s ∧ 3 ≤ s.card ∧ u ∈ s ∧ v ∈ s ∧
      ∃ wu ∉ s, ∃ wv ∉ s, wu ≠ wv ∧
        (∀ x ∈ s.erase u, G.Adj wu x) ∧ (∀ x ∈ s.erase v, G.Adj wv x) := by
  by_cases hlone : ¬ ∃ z, G.Adj u z ∧ G.Adj v z
  · exact Or.inl hlone
  right
  obtain ⟨K₁, K₂, hK₁, hK₂, hKdisj⟩ := exists_disjoint_four_cliques G hK₄ hdisj4
  let J : SimpleGraph (Fin (n + 1)) := G.deleteEdges {s(u, v)}
  have hJG_le : J ≤ G := SimpleGraph.deleteEdges_le _
  have hJG_lt : J < G := by
    refine lt_of_le_of_ne hJG_le ?_
    intro hEq
    have : J.Adj u v := by rw [hEq]; exact huv
    simp [J, SimpleGraph.deleteEdges_adj] at this
  have hsurvive (K : Finset (Fin (n + 1))) (hK : G.IsNClique 4 K) (hnot : ¬ (u ∈ K ∧ v ∈ K)) :
      ¬ J.CliqueFree 4 := by
    intro hcf
    refine hcf K ⟨?_, hK.card_eq⟩
    intro x hx y hy hxy
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hK.isClique hx hy hxy, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hnot ⟨hx, hy⟩
    · exact hnot ⟨hy, hx⟩
  have hJ_not4 : ¬ J.CliqueFree 4 := by
    by_cases h1 : u ∈ K₁ ∧ v ∈ K₁
    · exact hsurvive K₂ hK₂ (fun h2 => Finset.disjoint_left.mp hKdisj h1.1 h2.1)
    · exact hsurvive K₁ hK₁ h1
  obtain ⟨s, hsG, hnoJ⟩ := hmin J hJG_lt hJ_not4
  have huv_in_s : u ∈ s ∧ v ∈ s := by
    by_contra hnot
    refine hnoJ s Subset.rfl ⟨⟨?_, ?_⟩, hsG.2⟩
    · intro x hx y hy hxy
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hsG.1.1 hx hy hxy, ?_⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnot ⟨hx, hy⟩
      · exact hnot ⟨hy, hx⟩
    · intro t ht hst
      exact hsG.1.2 (fun a ha b hb hab => hJG_le (ht ha hb hab)) hst
  have hs3 : 3 ≤ s.card := by
    by_contra hlt
    have hs2 : s.card = 2 := by have := hsG.2; omega
    have hsEq : s = {u, v} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hs2, Finset.card_pair huv.ne])).symm
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huv_in_s.1
      · exact huv_in_s.2
    exact hlone (OMA.R_Erdos151_erdos_151_R1_H2_R1.max_pair_no_common (hsEq ▸ hsG))
  have face_ext (a b : Fin (n + 1)) (hab : s(a, b) = s(u, v)) (ha : a ∈ s) (hb : b ∈ s) :
      ∃ w ∉ s, ∀ x ∈ s.erase a, G.Adj w x := by
    have hface_clique : J.IsClique (↑(s.erase a) : Set (Fin (n + 1))) := by
      intro x hx y hy hxy
      have hx' := mem_erase.mp (Finset.mem_coe.mp hx)
      have hy' := mem_erase.mp (Finset.mem_coe.mp hy)
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hsG.1.1 hx'.2 hy'.2 hxy, ?_⟩
      simp only [Set.mem_singleton_iff, ← hab, Sym2.eq_iff]
      rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
      · exact hx'.1 rfl
      · exact hy'.1 rfl
    have hface_card : 2 ≤ (s.erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    have hnotmax : ¬ Maximal (fun t : Finset (Fin (n + 1)) => J.IsClique (↑t : Set (Fin (n + 1)))) (s.erase a) :=
      fun hm => hnoJ (s.erase a) (Finset.erase_subset a s) ⟨hm, hface_card⟩
    simp only [Maximal, hface_clique, true_and] at hnotmax
    push Not at hnotmax
    obtain ⟨t, htJ, hsub_t, hnot_sub⟩ := hnotmax
    obtain ⟨w, hwt, hwnot⟩ := Finset.not_subset.mp hnot_sub
    have hw_ne_a : w ≠ a := by
      intro hwa; subst hwa
      have hba : b ≠ w := by
        intro hEq; subst hEq; rw [Sym2.eq_iff] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv.ne rfl
      have hb_in_t : b ∈ t := hsub_t (mem_erase.mpr ⟨hba, hb⟩)
      have hJab : J.Adj w b := htJ hwt hb_in_t hba.symm
      rw [SimpleGraph.deleteEdges_adj] at hJab
      exact hJab.2 (by simp [hab])
    have hws : w ∉ s := fun h => hwnot (mem_erase.mpr ⟨hw_ne_a, h⟩)
    refine ⟨w, hws, fun x hx => ?_⟩
    have hwx : w ≠ x := fun h => hwnot (h ▸ hx)
    exact hJG_le (htJ hwt (hsub_t hx) hwx)
  obtain ⟨wu, hwu_not, hwu_adj⟩ := face_ext u v rfl huv_in_s.1 huv_in_s.2
  obtain ⟨wv, hwv_not, hwv_adj⟩ := face_ext v u Sym2.eq_swap huv_in_s.2 huv_in_s.1
  have hwu_ne_wv : wu ≠ wv := by
    intro hEq; subst hEq
    have hwu_all : ∀ x ∈ s, wu ≠ x → G.Adj wu x := by
      intro x hx _
      by_cases hxu : x = u
      · subst hxu; exact hwv_adj x (mem_erase.mpr ⟨huv.ne, huv_in_s.1⟩)
      · exact hwu_adj x (mem_erase.mpr ⟨hxu, hx⟩)
    exact hwu_not (OMA.R_Erdos151_erdos_151_R1_H2_R1.mem_maximal_of_adj hsG hwu_all)
  exact ⟨s, hsG, hs3, huv_in_s.1, huv_in_s.2, wu, hwu_not, wv, hwv_not, hwu_ne_wv, hwu_adj, hwv_adj⟩

/- ## Part 2: Unconditional Elimination of `H(n + 1) ≤ 5` -/

/-- Every graph satisfying `Erdos151.R1.H2.R1.H2` has `6 ≤ Erdos151.H (n + 1)`. -/
private lemma six_le_H {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (hK₄ : ¬ G.CliqueFree 4)
    (hdisj4 : ∀ K, G.IsNClique 4 K → ¬ G.CliqueFreeOn (↑K : Set (Fin (n + 1)))ᶜ 4)
    (hlow : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1))
    (hmin : ∀ J : SimpleGraph (Fin (n + 1)), J < G → ¬ J.CliqueFree 4 →
      ∃ s, G.IsBigMaximalClique s ∧ ∀ t ⊆ s, ¬ J.IsBigMaximalClique t) :
    6 ≤ Erdos151.H (n + 1) := by
  by_contra hlt
  have hdeg4 : ∀ v, (univ.filter (G.Adj v)).card ≤ 4 := fun v => by have := hlow v; omega
  obtain ⟨K, _, hK, _, _⟩ := exists_disjoint_four_cliques G hK₄ hdisj4
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hKeq⟩ := Finset.card_eq_four.mp hK.card_eq
  have haK : a ∈ K := by rw [hKeq]; simp
  have hbK : b ∈ K := by rw [hKeq]; simp
  have hcK : c ∈ K := by rw [hKeq]; simp
  have hdK : d ∈ K := by rw [hKeq]; simp
  have hadj_ab : G.Adj a b := hK.isClique haK hbK hab
  rcases every_edge_critical G hK₄ hdisj4 hmin hadj_ab with hlone |
      ⟨s, hsG, hs3, has, hbs, wa, hwa_not, wb, hwb_not, hwa_ne_wb, hwa_adj, hwb_adj⟩
  · exact hlone ⟨c, hK.isClique haK hcK hac, hK.isClique hbK hcK hbc⟩
  by_cases hs5 : 5 ≤ s.card
  · -- b is adjacent to all of (s.erase b) plus wa ∉ s -> deg(b) ≥ 5
    have hsub : insert wa (s.erase b) ⊆ univ.filter (G.Adj b) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_filter.mpr ⟨mem_univ _, (hwa_adj b (mem_erase.mpr ⟨hab.symm, hbs⟩)).symm⟩
      · obtain ⟨hxb, hxs⟩ := mem_erase.mp hx'
        exact mem_filter.mpr ⟨mem_univ _, hsG.1.1 hbs hxs hxb.symm⟩
    have hwa_not_er : wa ∉ s.erase b := fun h => hwa_not (mem_erase.mp h).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hwa_not_er, Finset.card_erase_of_mem hbs] at hc
    have := hdeg4 b
    omega
  by_cases hs4 : s.card = 4
  · -- Pick z ∈ s \ {a, b}: z is adjacent to all 3 of (s.erase z) plus distinct wa, wb ∉ s -> deg(z) ≥ 5
    have hpos : 0 < ((s.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbs⟩), Finset.card_erase_of_mem has]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hzb : z ≠ b := (mem_erase.mp hz).1
    have hza : z ≠ a := (mem_erase.mp (mem_erase.mp hz).2).1
    have hzs : z ∈ s := (mem_erase.mp (mem_erase.mp hz).2).2
    have hsub : insert wa (insert wb (s.erase z)) ⊆ univ.filter (G.Adj z) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx1
      · exact mem_filter.mpr ⟨mem_univ _, (hwa_adj z (mem_erase.mpr ⟨hza, hzs⟩)).symm⟩
      · rcases mem_insert.mp hx1 with rfl | hx2
        · exact mem_filter.mpr ⟨mem_univ _, (hwb_adj z (mem_erase.mpr ⟨hzb, hzs⟩)).symm⟩
        · obtain ⟨hxz, hxs⟩ := mem_erase.mp hx2
          exact mem_filter.mpr ⟨mem_univ _, hsG.1.1 hzs hxs hxz.symm⟩
    have hwb_not_er : wb ∉ s.erase z := fun h => hwb_not (mem_erase.mp h).2
    have hwa_not_ins : wa ∉ insert wb (s.erase z) := by
      rw [mem_insert]; push Not
      exact ⟨hwa_ne_wb, fun h => hwa_not (mem_erase.mp h).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hwa_not_ins, Finset.card_insert_of_notMem hwb_not_er,
      Finset.card_erase_of_mem hzs] at hc
    have := hdeg4 z
    omega
  -- Remaining case: s.card = 3, say s = {a, b, x}
  have hs_eq3 : s.card = 3 := by omega
  have hpos : 0 < ((s.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbs⟩), Finset.card_erase_of_mem has]
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hxb : x ≠ b := (mem_erase.mp hx).1
  have hxa : x ≠ a := (mem_erase.mp (mem_erase.mp hx).2).1
  have hxs : x ∈ s := (mem_erase.mp (mem_erase.mp hx).2).2
  have hsEq : s = {a, b, x} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact has
      · exact hbs
      · exact hxs
    · rw [hs_eq3, Finset.card_insert_of_notMem (by simp [hab, hxa.symm]),
        Finset.card_pair hxb.symm]
  have hxK : x ∉ K := by
    intro hxK_in
    -- K has 4 elements while s = {a, b, x} ⊆ K has 3, so the 4th element of K extends s
    have hs_sub_K : s ⊆ K := by
      rw [hsEq]; intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    obtain ⟨y, hyK, hys⟩ := Finset.exists_mem_notMem_of_card_lt_card (by rw [hs_eq3, hK.card_eq]; omega : s.card < K.card)
    exact hys (OMA.R_Erdos151_erdos_151_R1_H2_R1.mem_maximal_of_adj hsG
      (fun w hw hwy => hK.isClique hyK (hs_sub_K hw) hwy))
  -- b already has 4 distinct neighbors: K.erase b (3) plus x ∉ K (1)
  have hnb_b_sub : insert x (K.erase b) ⊆ univ.filter (G.Adj b) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · exact mem_filter.mpr ⟨mem_univ _, hsG.1.1 hbs hxs hxb.symm⟩
    · obtain ⟨hyb, hyK⟩ := mem_erase.mp hy'
      exact mem_filter.mpr ⟨mem_univ _, hK.isClique hbK hyK hyb.symm⟩
  have hx_not_er : x ∉ K.erase b := fun h => hxK (mem_erase.mp h).2
  have hnb_b_card : (insert x (K.erase b)).card = 4 := by
    rw [Finset.card_insert_of_notMem hx_not_er, Finset.card_erase_of_mem hbK, hK.card_eq]
  have hnb_b_eq : insert x (K.erase b) = univ.filter (G.Adj b) :=
    Finset.eq_of_subset_of_card_le hnb_b_sub (by have := hdeg4 b; omega)
  have hwa_b : G.Adj b wa := (hwa_adj b (mem_erase.mpr ⟨hab.symm, hbs⟩)).symm
  have hwa_mem : wa ∈ insert x (K.erase b) := by
    rw [hnb_b_eq]; exact mem_filter.mpr ⟨mem_univ _, hwa_b⟩
  have hwa_ne_x : wa ≠ x := fun h => hwa_not (h ▸ hxs)
  have hwa_ne_a : wa ≠ a := fun h => hwa_not (h ▸ has)
  have hwa_in_K : wa ∈ K := by
    rcases mem_insert.mp hwa_mem with h | h
    · exact (hwa_ne_x h).elim
    · exact (mem_erase.mp h).2
  -- wa ∈ K is adjacent to a ∈ K, and already adjacent to b and x -> contradicts maximality of s!
  have hwa_all : ∀ w ∈ s, wa ≠ w → G.Adj wa w := by
    intro w hw _
    rw [hsEq] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with hw_eq | hw_eq | hw_eq
    · rw [hw_eq]; exact hK.isClique hwa_in_K haK hwa_ne_a
    · rw [hw_eq]; exact hwa_adj b (mem_erase.mpr ⟨hab.symm, hbs⟩)
    · rw [hw_eq]; exact hwa_adj x (mem_erase.mpr ⟨hxa, hxs⟩)
  exact hwa_not (OMA.R_Erdos151_erdos_151_R1_H2_R1.mem_maximal_of_adj hsG hwa_all)

/- ## Part 3: Exact 16-Vertex Clebsch Ramsey Witness (`R(3, 6) > 16`, `16 ≤ n`) -/

private def fin16Xor (x y : Fin 16) : Fin 16 :=
  ⟨(x.val ^^^ y.val) % 16, Nat.mod_lt _ (by omega)⟩

private def pop4 (n : ℕ) : ℕ :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2)

private def clebschAdj (x y : Fin 16) : Bool :=
  let w := pop4 ((x.val ^^^ y.val) % 16)
  w == 1 || w == 4

private lemma clebschAdj_symm (x y : Fin 16) : clebschAdj x y = clebschAdj y x := by
  revert x y; decide

private lemma clebschAdj_irrefl (x : Fin 16) : clebschAdj x x = false := by
  revert x; decide

private lemma clebschAdj_xor (x y z : Fin 16) :
    clebschAdj (fin16Xor x z) (fin16Xor y z) = clebschAdj x y := by
  revert x y z; decide

private lemma fin16Xor_self (x : Fin 16) : fin16Xor x x = 0 := by
  revert x; decide

private lemma fin16Xor_injective (z : Fin 16) : Function.Injective (fun x => fin16Xor x z) := by
  intro x y h
  revert x y z h
  decide

private lemma clebschAdj_triangle_free_zero :
    ∀ y z : Fin 16, ¬ (clebschAdj 0 y = true ∧ clebschAdj 0 z = true ∧ clebschAdj y z = true) := by
  decide

private def nonNb0 : List (Fin 16) := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14]

private lemma mem_nonNb0_of_nonadj :
    ∀ x : Fin 16, 0 < x → clebschAdj 0 x = false → x ∈ nonNb0 := by
  decide

private def checkClebsch5 : Bool :=
  nonNb0.all fun a =>
    nonNb0.all fun b => decide (¬ a < b) ||
      nonNb0.all fun c => decide (¬ b < c) ||
        nonNb0.all fun d => decide (¬ c < d) ||
          nonNb0.all fun e => decide (¬ d < e) ||
            (clebschAdj a b || clebschAdj a c || clebschAdj a d || clebschAdj a e ||
             clebschAdj b c || clebschAdj b d || clebschAdj b e ||
             clebschAdj c d || clebschAdj c e || clebschAdj d e)

private lemma checkClebsch5_eq_true : checkClebsch5 = true := by decide

private lemma clebschAdj_no_indep5_nonnb :
    ∀ a ∈ nonNb0, ∀ b ∈ nonNb0, a < b → ∀ c ∈ nonNb0, b < c →
      ∀ d ∈ nonNb0, c < d → ∀ e ∈ nonNb0, d < e →
      clebschAdj a b = true ∨ clebschAdj a c = true ∨ clebschAdj a d = true ∨ clebschAdj a e = true ∨
      clebschAdj b c = true ∨ clebschAdj b d = true ∨ clebschAdj b e = true ∨
      clebschAdj c d = true ∨ clebschAdj c e = true ∨ clebschAdj d e = true := by
  intro a ha b hb hab c hc hbc d hd hcd e he hde
  have h0 := checkClebsch5_eq_true
  simp only [checkClebsch5, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h0
  have h1 := h0 a ha b hb
  rcases h1 with hnot | h2
  · exact (hnot hab).elim
  rcases h2 c hc with hnot | h3
  · exact (hnot hbc).elim
  rcases h3 d hd with hnot | h4
  · exact (hnot hcd).elim
  rcases h4 e he with hnot | h5
  · exact (hnot hde).elim
  tauto

private def Clebsch16 : SimpleGraph (Fin 16) where
  Adj x y := clebschAdj x y = true
  symm := ⟨fun x y h => by rw [clebschAdj_symm]; exact h⟩
  loopless := ⟨fun x h => by rw [clebschAdj_irrefl] at h; exact Bool.false_ne_true h⟩

private lemma Clebsch16_cliqueFree_three : Clebsch16.CliqueFree 3 := by
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
  have h1 : clebschAdj 0 (fin16Xor y x) = true := by
    have := clebschAdj_xor x y x; rw [fin16Xor_self] at this; rw [this]; exact hxy
  have h2 : clebschAdj 0 (fin16Xor z x) = true := by
    have := clebschAdj_xor x z x; rw [fin16Xor_self] at this; rw [this]; exact hxz
  have h3 : clebschAdj (fin16Xor y x) (fin16Xor z x) = true := by
    rw [clebschAdj_xor]; exact hyz
  exact clebschAdj_triangle_free_zero (fin16Xor y x) (fin16Xor z x) ⟨h1, h2, h3⟩

private lemma Clebsch16_no_indep_six : ∀ s : Finset (Fin 16), ¬ Clebsch16.IsNIndepSet 6 s := by
  intro s hs
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hs.card_eq]; omega : 0 < s.card)
  let s' : Finset (Fin 16) := s.image (fun x => fin16Xor x x₀)
  have hs'_card : s'.card = 6 := by
    rw [Finset.card_image_of_injective s (fin16Xor_injective x₀), hs.card_eq]
  have h0s' : (0 : Fin 16) ∈ s' := Finset.mem_image.mpr ⟨x₀, hx₀, fin16Xor_self x₀⟩
  have hs'_indep : ∀ u ∈ s', ∀ v ∈ s', u ≠ v → clebschAdj u v = false := by
    intro u hu v hv huv
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
    have hne : u₀ ≠ v₀ := fun h => huv (by rw [h])
    have hnot : ¬ Clebsch16.Adj u₀ v₀ := hs.isIndepSet hu₀ hv₀ hne
    rw [clebschAdj_xor]
    cases hb : clebschAdj u₀ v₀
    · rfl
    · exact absurd hb hnot
  let r : Finset (Fin 16) := s'.erase 0
  have hr_card : r.card = 5 := by rw [Finset.card_erase_of_mem h0s', hs'_card]
  let l := r.sort (· ≤ ·)
  have hl_len : l.length = 5 := by rw [Finset.length_sort, hr_card]
  have hl_le : l.Pairwise (· ≤ ·) := r.pairwise_sort (· ≤ ·)
  have hl_nd : l.Nodup := r.sort_nodup (· ≤ ·)
  match hl : l with
  | [a, b, c, d, e] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hl_le
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hl_nd
    have hab : a < b := lt_of_le_of_ne hl_le.1.1 hl_nd.1.1
    have hbc : b < c := lt_of_le_of_ne hl_le.2.1.1 hl_nd.2.1.1
    have hcd : c < d := lt_of_le_of_ne hl_le.2.2.1.1 hl_nd.2.2.1.1
    have hde : d < e := lt_of_le_of_ne hl_le.2.2.2.1 hl_nd.2.2.2.1
    have hmem_r : ∀ u, u ∈ [a, b, c, d, e] → u ∈ r := fun u hu => by
      have : u ∈ l := hl ▸ hu
      exact (Finset.mem_sort (· ≤ ·)).mp this
    have ha_r := hmem_r a (by simp)
    have hb_r := hmem_r b (by simp)
    have hc_r := hmem_r c (by simp)
    have hd_r := hmem_r d (by simp)
    have he_r := hmem_r e (by simp)
    have ha_ne0 : a ≠ 0 := (mem_erase.mp ha_r).1
    have ha_pos : 0 < a := Fin.pos_iff_ne_zero.mpr ha_ne0
    have ha_s' := (mem_erase.mp ha_r).2
    have hb_s' := (mem_erase.mp hb_r).2
    have hc_s' := (mem_erase.mp hc_r).2
    have hd_s' := (mem_erase.mp hd_r).2
    have he_s' := (mem_erase.mp he_r).2
    have h0a := hs'_indep 0 h0s' a ha_s' ha_ne0.symm
    have h0b := hs'_indep 0 h0s' b hb_s' (mem_erase.mp hb_r).1.symm
    have h0c := hs'_indep 0 h0s' c hc_s' (mem_erase.mp hc_r).1.symm
    have h0d := hs'_indep 0 h0s' d hd_s' (mem_erase.mp hd_r).1.symm
    have h0e := hs'_indep 0 h0s' e he_s' (mem_erase.mp he_r).1.symm
    have ha_nn : a ∈ nonNb0 := mem_nonNb0_of_nonadj a ha_pos h0a
    have hb_nn : b ∈ nonNb0 := mem_nonNb0_of_nonadj b (lt_trans ha_pos hab) h0b
    have hc_nn : c ∈ nonNb0 := mem_nonNb0_of_nonadj c (lt_trans (lt_trans ha_pos hab) hbc) h0c
    have hd_nn : d ∈ nonNb0 := mem_nonNb0_of_nonadj d (lt_trans (lt_trans (lt_trans ha_pos hab) hbc) hcd) h0d
    have he_nn : e ∈ nonNb0 := mem_nonNb0_of_nonadj e (lt_trans (lt_trans (lt_trans (lt_trans ha_pos hab) hbc) hcd) hde) h0e
    have hdisj := clebschAdj_no_indep5_nonnb a ha_nn b hb_nn hab c hc_nn hbc d hd_nn hcd e he_nn hde
    have h1 := hs'_indep a ha_s' b hb_s' (ne_of_lt hab)
    have h2 := hs'_indep a ha_s' c hc_s' (ne_of_lt (lt_trans hab hbc))
    have h3 := hs'_indep a ha_s' d hd_s' (ne_of_lt (lt_trans (lt_trans hab hbc) hcd))
    have h4 := hs'_indep a ha_s' e he_s' (ne_of_lt (lt_trans (lt_trans (lt_trans hab hbc) hcd) hde))
    have h5 := hs'_indep b hb_s' c hc_s' (ne_of_lt hbc)
    have h6 := hs'_indep b hb_s' d hd_s' (ne_of_lt (lt_trans hbc hcd))
    have h7 := hs'_indep b hb_s' e he_s' (ne_of_lt (lt_trans (lt_trans hbc hcd) hde))
    have h8 := hs'_indep c hc_s' d hd_s' (ne_of_lt hcd)
    have h9 := hs'_indep c hc_s' e he_s' (ne_of_lt (lt_trans hcd hde))
    have h10 := hs'_indep d hd_s' e he_s' (ne_of_lt hde)
    rcases hdisj with h | h | h | h | h | h | h | h | h | h <;> simp_all
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hl_len

private lemma H_le_five_of_le_sixteen {m : ℕ} (hm : m ≤ 16) : Erdos151.H m ≤ 5 := by
  let emb : Fin m ↪ Fin 16 := Fin.castLEEmb hm
  let Fm : SimpleGraph (Fin m) := Clebsch16.comap emb
  have hFm_tf : Fm.CliqueFree 3 := by
    intro t ht
    apply Clebsch16_cliqueFree_three (t.map emb)
    refine ⟨?_, by rw [Finset.card_map, ht.card_eq]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ht.isClique hx' hy' (fun h => hxy (congrArg emb h))
  obtain ⟨s, hs⟩ := OMA.R_Erdos151_erdos_151_R1.exists_indep_H m Fm hFm_tf
  by_contra hgt
  have h6 : 6 ≤ (s.map emb).card := by rw [Finset.card_map, hs.card_eq]; omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h6
  refine Clebsch16_no_indep_six t ⟨?_, ht_card⟩
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp (ht_sub hx)
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp (ht_sub hy)
  exact hs.isIndepSet hx' hy' (fun h => hxy (congrArg emb h))

/- ## Part 4: General Outside-Subgraph Hitting Lifting -/

private lemma hitting_of_four_clique_outside {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {K : Finset V} (hK₄ : G.IsNClique 4 K)
    (HW : SimpleGraph V) (hHW_le : HW ≤ G) (hHW_tf : HW.CliqueFree 3)
    (hHW_out : ∀ x y, HW.Adj x y → x ∉ K ∧ y ∉ K)
    (hHW_hit : ∀ s, G.IsBigMaximalClique s → 3 ≤ s.card → 2 ≤ (s \ K).card →
      ∃ u ∈ s, ∃ v ∈ s, HW.Adj u v) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hKeq⟩ := card_eq_four.mp hK₄.card_eq
  let A : Finset V := {a, b}
  let B : Finset V := {c, d}
  have hKK : K = A ∪ B := by
    rw [hKeq]; ext x; simp [A, B]; tauto
  have hK : G.IsClique (↑K : Set V) := hK₄.isClique
  have ha : a ∈ A := by simp [A]
  have hc : c ∈ B := by simp [B]
  have hdisj : Disjoint A B := by simp [A, B, hac.symm, had.symm, hbc.symm, hbd.symm]
  have hAa {x : V} : x ∈ A ↔ x = a ∨ x = b := by simp [A]
  have hBb {x : V} : x ∈ B ↔ x = c ∨ x = d := by simp [B]
  have hmem {x : V} : x ∈ K ↔ x ∈ A ∨ x ∈ B := by rw [hKK]; exact mem_union
  let P (x : V) := x ∉ K ∧ G.IsBigMaximalClique (insert x A)
  let Q (x : V) := x ∉ K ∧ G.IsBigMaximalClique (insert x B)
  have independent (T : Finset V) (hT : T ⊆ K) {x y : V}
      (hx : x ∉ K ∧ G.IsBigMaximalClique (insert x T))
      (hy : y ∉ K ∧ G.IsBigMaximalClique (insert y T)) (hxy : G.Adj x y) : False := by
    have hy' : y ∈ insert x T := OMA.R_Erdos151_erdos_151_R1_H2_R1.mem_maximal_of_adj hx.2 (by
      intro z hz hyz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy.symm
      · exact hy.2.1.1 (mem_insert_self y T) (mem_insert_of_mem hz) hyz)
    rcases mem_insert.mp hy' with h | h
    · exact hxy.ne h.symm
    · exact hy.1 (hT h)
  have hPQ {x : V} (hp : P x) (hq : Q x) : False := by
    have hca : c ∉ A := fun h => Finset.disjoint_left.mp hdisj h hc
    have hc' : c ∈ insert x A := OMA.R_Erdos151_erdos_151_R1_H2_R1.mem_maximal_of_adj hp.2 (by
      intro z hz hcz
      rcases mem_insert.mp hz with hzx | hz
      · subst z
        exact hq.2.1.1 (mem_insert_of_mem hc) (mem_insert_self x B) hcz
      · exact hK (hmem.mpr (Or.inr hc)) (hmem.mpr (Or.inl hz)) hcz)
    rcases mem_insert.mp hc' with h | h
    · exact hp.1 (h ▸ hmem.mpr (Or.inr hc))
    · exact hca h
  let cut (x y : V) := (x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B)
  let spoke (x y : V) := (x = a ∧ P y) ∨ (x = c ∧ Q y)
  let lone (x y : V) := ¬ ∃ z, G.Adj x z ∧ G.Adj y z
  let F : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧
      (HW.Adj x y ∨ cut x y ∨ spoke x y ∨ spoke y x ∨ lone x y)
    symm := ⟨by
      intro x y h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with hout | hcut | hs | hs | hl
      · exact Or.inl hout.symm
      · exact Or.inr (Or.inl (hcut.elim Or.inr Or.inl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
      · exact Or.inr (Or.inr (Or.inl hs))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (fun ⟨z, hyz, hxz⟩ => hl ⟨z, hxz, hyz⟩))))⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩
  }
  have hsub : F ≤ G := fun _ _ h => h.1
  have spoke_out {x y : V} (h : spoke x y) : x ∈ K ∧ y ∉ K := by
    rcases h with ⟨rfl, hp⟩ | ⟨rfl, hq⟩
    · exact ⟨hmem.mpr (Or.inl ha), hp.1⟩
    · exact ⟨hmem.mpr (Or.inr hc), hq.1⟩
  have cut_in {x y : V} (h : cut x y) : x ∈ K ∧ y ∈ K := by
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨hmem.mpr (Or.inl hx), hmem.mpr (Or.inr hy)⟩
    · exact ⟨hmem.mpr (Or.inr hx), hmem.mpr (Or.inl hy)⟩
  have inside_edge {x y : V} (hx : x ∈ K) (hy : y ∈ K) (h : F.Adj x y)
      (hl : ¬ lone x y) : cut x y := by
    rcases h.2 with ho | hcut | hs | hs | h'
    · exact ((hHW_out x y ho).1 hx).elim
    · exact hcut
    · exact ((spoke_out hs).2 hy).elim
    · exact ((spoke_out hs).2 hx).elim
    · exact (hl h').elim
  have crossing_edge {x y : V} (hx : x ∈ K) (hy : y ∉ K) (h : F.Adj x y)
      (hl : ¬ lone x y) : spoke x y := by
    rcases h.2 with ho | hcut | hs | hs | h'
    · exact ((hHW_out x y ho).1 hx).elim
    · exact (hy (cut_in hcut).2).elim
    · exact hs
    · exact (hy (spoke_out hs).1).elim
    · exact (hl h').elim
  have outside_edge {x y : V} (hx : x ∉ K) (hy : y ∉ K) (h : F.Adj x y)
      (hl : ¬ lone x y) : HW.Adj x y := by
    rcases h.2 with ho | hcut | hs | hs | h'
    · exact ho
    · exact (hx (cut_in hcut).1).elim
    · exact (hx (spoke_out hs).1).elim
    · exact (hy (spoke_out hs).1).elim
    · exact (hl h').elim
  have spoke_left_unique {x y z : V} (hxy : spoke x z) (hyz : spoke y z) : x = y := by
    rcases hxy with ⟨rfl, hp⟩ | ⟨rfl, hq⟩ <;>
      rcases hyz with ⟨rfl, hp'⟩ | ⟨rfl, hq'⟩
    · rfl
    · exact (hPQ hp hq').elim
    · exact (hPQ hp' hq).elim
    · rfl
  have spoke_right_indep {x y z : V} (hxy : spoke x y) (hxz : spoke x z) :
      ¬ G.Adj y z := by
    intro hyz
    rcases hxy with ⟨hxa, hp⟩ | ⟨hxc, hq⟩ <;>
      rcases hxz with ⟨hxa', hp'⟩ | ⟨hxc', hq'⟩
    · exact independent A (by rw [hKK]; exact subset_union_left) hp hp' hyz
    · exact hac (hxa.symm.trans hxc')
    · exact hac (hxa'.symm.trans hxc)
    · exact independent B (by rw [hKK]; exact subset_union_right) hq hq' hyz
  have hF : F.CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp hs
    have triangle (u v w : V) (huw : F.Adj u w) (hvw : F.Adj v w) :
        ¬ lone u v := fun hl => hl ⟨w, hsub huw, hsub hvw⟩
    have two_inside (u v w : V) (hu : u ∈ K) (hv : v ∈ K) (hw : w ∉ K)
        (huv : F.Adj u v) (huw : F.Adj u w) (hvw : F.Adj v w) : False := by
      have hus := crossing_edge hu hw huw (triangle u w v huv hvw.symm)
      have hvs := crossing_edge hv hw hvw (triangle v w u huv.symm huw.symm)
      exact huv.ne (spoke_left_unique hus hvs)
    have one_inside (u v w : V) (hu : u ∈ K) (hv : v ∉ K) (hw : w ∉ K)
        (huv : F.Adj u v) (huw : F.Adj u w) (hvw : F.Adj v w) : False := by
      have hus := crossing_edge hu hv huv (triangle u v w huw hvw)
      have hvs := crossing_edge hu hw huw (triangle u w v huv hvw.symm)
      exact spoke_right_indep hus hvs (hsub hvw)
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> by_cases hz : z ∈ K
    · have cxy := inside_edge hx hy hxy (triangle x y z hxz hyz)
      have cxz := inside_edge hx hz hxz (triangle x z y hxy hyz.symm)
      have cyz := inside_edge hy hz hyz (triangle y z x hxy.symm hxz.symm)
      have clash {v : V} (hvA : v ∈ A) (hvB : v ∈ B) : False :=
        Finset.disjoint_left.mp hdisj hvA hvB
      rcases cxy with ⟨hxA, hyB⟩ | ⟨hyA, hxB⟩
      · rcases cxz with ⟨_, hzB⟩ | ⟨_, hxB⟩
        · rcases cyz with ⟨hyA, _⟩ | ⟨hzA, _⟩
          · exact clash hyA hyB
          · exact clash hzA hzB
        · exact clash hxA hxB
      · rcases cxz with ⟨hxA, _⟩ | ⟨hzA, _⟩
        · exact clash hxA hxB
        · rcases cyz with ⟨_, hzB⟩ | ⟨_, hyB⟩
          · exact clash hzA hzB
          · exact clash hyA hyB
    · exact two_inside x y z hx hy hz hxy hxz hyz
    · exact two_inside x z y hx hz hy hxz hxy hyz.symm
    · exact one_inside x y z hx hy hz hxy hxz hyz
    · exact two_inside y z x hy hz hx hyz hxy.symm hxz.symm
    · exact one_inside y x z hy hx hz hxy.symm hyz hxz
    · exact one_inside z x y hz hx hy hxz.symm hyz.symm hxy
    · have h1 := outside_edge hx hy hxy (triangle x y z hxz hyz)
      have h2 := outside_edge hx hz hxz (triangle x z y hxy hyz.symm)
      have h3 := outside_edge hy hz hyz (triangle y z x hxy.symm hxz.symm)
      exact hHW_tf {x, y, z} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
  refine ⟨F, hsub, hF, ?_⟩
  intro s hs
  by_cases hcard2 : s.card = 2
  · obtain ⟨x, y, hxy, hsEq⟩ := Finset.card_eq_two.mp hcard2
    have hxs : x ∈ s := hsEq ▸ by simp
    have hys : y ∈ s := hsEq ▸ by simp
    exact ⟨x, hxs, y, hys, hs.1.1 hxs hys hxy,
      Or.inr (Or.inr (Or.inr (Or.inr (OMA.R_Erdos151_erdos_151_R1_H2_R1.max_pair_no_common (hsEq ▸ hs)))))⟩
  have hcard3 : 3 ≤ s.card := by have := hs.2; omega
  by_cases hout2 : 2 ≤ (s \ K).card
  · obtain ⟨u, hu, v, hv, huv⟩ := hHW_hit s hs hcard3 hout2
    exact ⟨u, hu, v, hv, hHW_le huv, Or.inl huv⟩
  by_contra! hmiss
  have no_outside_pair {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hxK : x ∉ K) (hyK : y ∉ K) :
      x = y := by
    by_contra hne
    have hsub2 : ({x, y} : Finset V) ⊆ s \ K := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_sdiff.mpr ⟨hx, hxK⟩
      · exact mem_sdiff.mpr ⟨hy, hyK⟩
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_pair hne] at hc
    omega
  have no_cut {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hxA : x ∈ A) (hyB : y ∈ B) : False := by
    have hne : x ≠ y := fun h => Finset.disjoint_left.mp hdisj (h ▸ hxA) hyB
    exact hmiss x hx y hy ⟨hs.1.1 hx hy hne, Or.inr (Or.inl (Or.inl ⟨hxA, hyB⟩))⟩
  have hout : ∃ x ∈ s, x ∉ K := by
    by_contra! hinside
    have hKs : K ⊆ s := hs.1.2 hK (fun z hz => hinside z hz)
    exact no_cut (hKs (hmem.mpr (Or.inl ha))) (hKs (hmem.mpr (Or.inr hc))) ha hc
  obtain ⟨x, hxs, hxK⟩ := hout
  have rest_in_K {y : V} (hy : y ∈ s) (hne : y ≠ x) : y ∈ K := by
    by_contra hyK
    exact hne (no_outside_pair hy hxs hyK hxK)
  have locked_pair (T : Finset V) (r t : V) (hTK : T ⊆ K)
      (hT : ∀ y, y ∈ T ↔ y = r ∨ y = t)
      (hrest : ∀ y ∈ s, y ≠ x → y ∈ T)
      (hspoke : x ∉ K ∧ G.IsBigMaximalClique (insert x T) → spoke r x) : False := by
    have hrx : r ≠ x := fun h => hxK (h ▸ hTK ((hT r).mpr (Or.inl rfl)))
    have htx : t ≠ x := fun h => hxK (h ▸ hTK ((hT t).mpr (Or.inr rfl)))
    have hin : s ⊆ insert x T := by
      intro y hy
      by_cases heq : y = x
      · exact mem_insert.mpr (Or.inl heq)
      · exact mem_insert_of_mem (hrest y hy heq)
    have hcases {y : V} (hy : y ∈ s) : y = x ∨ y = r ∨ y = t := by
      have hy' := hin hy
      rwa [mem_insert, hT] at hy'
    by_cases hrs : r ∈ s <;> by_cases hts : t ∈ s
    · have hEq : s = insert x T := by
        refine Subset.antisymm hin ?_
        intro y hy
        rw [mem_insert, hT] at hy
        rcases hy with rfl | rfl | rfl
        · exact hxs
        · exact hrs
        · exact hts
      exact hmiss r hrs x hxs ⟨hs.1.1 hrs hxs hrx,
        Or.inr (Or.inr (Or.inl (hspoke ⟨hxK, hEq ▸ hs⟩)))⟩
    · have hEq : s = {x, r} := by
        ext y
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hy
          rcases hcases hy with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hts hy).elim
        · rintro (rfl | rfl)
          · exact hxs
          · exact hrs
      exact hmiss x hxs r hrs ⟨hs.1.1 hxs hrs hrx.symm,
        Or.inr (Or.inr (Or.inr (Or.inr (OMA.R_Erdos151_erdos_151_R1_H2_R1.max_pair_no_common (hEq ▸ hs)))))⟩
    · have hEq : s = {x, t} := by
        ext y
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hy
          rcases hcases hy with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hrs hy).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact hxs
          · exact hts
      exact hmiss x hxs t hts ⟨hs.1.1 hxs hts htx.symm,
        Or.inr (Or.inr (Or.inr (Or.inr (OMA.R_Erdos151_erdos_151_R1_H2_R1.max_pair_no_common (hEq ▸ hs)))))⟩
    · have hEq : s = {x} := by
        ext y
        simp only [mem_singleton]
        constructor
        · intro hy
          rcases hcases hy with rfl | rfl | rfl
          · rfl
          · exact (hrs hy).elim
          · exact (hts hy).elim
        · rintro rfl
          exact hxs
      have hcard := hs.2
      simp [hEq] at hcard
  by_cases hA : ∃ y ∈ s, y ∈ A
  · obtain ⟨y, hys, hyA⟩ := hA
    refine locked_pair A a b (by rw [hKK]; exact subset_union_left) (fun _ => hAa) ?_
      (fun hp => Or.inl ⟨rfl, hp⟩)
    intro z hzs hne
    rcases hmem.mp (rest_in_K hzs hne) with hz | hz
    · exact hz
    · exact (no_cut hys hzs hyA hz).elim
  · refine locked_pair B c d (by rw [hKK]; exact subset_union_right) (fun _ => hBb) ?_
      (fun hq => Or.inr ⟨rfl, hq⟩)
    intro z hzs hne
    rcases hmem.mp (rest_in_K hzs hne) with hz | hz
    · exact (hA ⟨z, hzs, hz⟩).elim
    · exact hz

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R1_H2_R1.H2 := by
  intro h1 h2 n G hjump hK₄ hdisj4 hlow hmin hnohit
  have h6 : 6 ≤ Erdos151.H (n + 1) := six_le_H G hK₄ hdisj4 hlow hmin
  have h16 : 16 ≤ n := by
    by_contra hlt
    have hle5 := H_le_five_of_le_sixteen (by omega : n + 1 ≤ 16)
    omega
  have hcrit : ∀ u v, G.Adj u v →
      (¬ ∃ z, G.Adj u z ∧ G.Adj v z) ∨
      ∃ s, G.IsBigMaximalClique s ∧ 3 ≤ s.card ∧ u ∈ s ∧ v ∈ s ∧
        ∃ wu ∉ s, ∃ wv ∉ s, wu ≠ wv ∧
          (∀ x ∈ s.erase u, G.Adj wu x) ∧ (∀ x ∈ s.erase v, G.Adj wv x) :=
    fun _ _ huv => every_edge_critical G hK₄ hdisj4 hmin huv
  have hnoHW : ∀ K, G.IsNClique 4 K →
      ¬ ∃ HW : SimpleGraph (Fin (n + 1)), HW ≤ G ∧ HW.CliqueFree 3 ∧
        (∀ x y, HW.Adj x y → x ∉ K ∧ y ∉ K) ∧
        ∀ s, G.IsBigMaximalClique s → 3 ≤ s.card → 2 ≤ (s \ K).card →
          ∃ u ∈ s, ∃ v ∈ s, HW.Adj u v := by
    rintro K hK ⟨HW, hle, htf, hout, hhit⟩
    obtain ⟨F, _, hF, hit⟩ := hitting_of_four_clique_outside G hK HW hle htf hout hhit
    exact hnohit ⟨F, hF, hit⟩
  by_cases hcf5 : G.CliqueFree 5
  · exact h1 n G h16 h6 hjump hK₄ hcf5 hdisj4 hlow hcrit hnoHW hmin hnohit
  · exact h2 n G h16 h6 hjump hcf5 hdisj4 hlow hcrit hnoHW hmin hnohit

end OMA.R_Erdos151_erdos_151_R1_H2_R1_H2_R1
