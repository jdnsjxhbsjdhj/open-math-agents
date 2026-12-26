import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1

open SimpleGraph
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2

def H1 : Prop :=
  ∀ n q : ℕ, (n,q) ∈ [(3, 2), (4, 5)] →
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard = q+1 →
    ∃ C : SimpleGraph (Fin (2*n-1)), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin n)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ)

def H2 : Prop :=
  ∀ n q : ℕ, (n,q) ∈ [(5, 8), (6, 12), (7, 16), (8, 20), (9, 27), (10, 33), (11, 41), (12, 49)] →
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard = q+1 →
    ∃ C : SimpleGraph (Fin (2*n-1)), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin n)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ)

def H3 : Prop :=
  ∀ n q : ℕ, (n,q) ∈ [(3, 2), (4, 5), (5, 8), (6, 12), (7, 16), (8, 20), (9, 27), (10, 33), (11, 41), (12, 49)] →
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard = q ∧
    ∀ C : SimpleGraph (Fin (2*n-1)), (Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin n)) ⊑ Cᶜ)) → G ⊑ Cᶜ

lemma trim {n k : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (hn : n ≤ k+1) (hk : k ≤ G.edgeSet.ncard) :
    ∃ D ≤ G, D.Connected ∧ D.edgeSet.ncard = k := by
  classical
  obtain ⟨T, ht, tree⟩ := hc.exists_isTree_le
  have he := (isTree_iff_connected_and_card.mp tree).2
  rw [Nat.card_fin, Nat.card_coe_set_eq] at he
  have a : T.edgeSet.encard ≤ (k : ℕ∞) := by
    rw [← Set.coe_ncard_eq_encard]
    exact_mod_cast (show T.edgeSet.ncard ≤ k by omega)
  have b : (k : ℕ∞) ≤ G.edgeSet.encard := by
    rw [← Set.coe_ncard_eq_encard]
    exact_mod_cast hk
  obtain ⟨s, ts, sg, sk⟩ := Set.exists_superset_subset_encard_eq (edgeSet_mono ht) a b
  have es : (fromEdgeSet s).edgeSet = s := by
    rw [edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm Set.sdiff_subset
      (fun _ hx => ⟨hx, G.edgeSet_subset_compl_diagSet (sg hx)⟩)
  refine ⟨fromEdgeSet s, edgeSet_subset_edgeSet.mp (es.symm ▸ sg), ?_, ?_⟩
  · exact tree.connected.mono (edgeSet_subset_edgeSet.mp (by rw [es]; exact ts))
  · rw [es, Set.ncard_def, sk]
    simp

lemma value {n q : ℕ} (hn : 2 ≤ n) (hq : n ≤ q+2)
    (lo : ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard = q ∧
    ∀ C : SimpleGraph (Fin (2*n-1)), (Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin n)) ⊑ Cᶜ)) → G ⊑ Cᶜ) (hi : ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard = q+1 →
    ∃ C : SimpleGraph (Fin (2*n-1)), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin n)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ)) : Erdos1182.f n = q := by
  classical
  let tests (G : SimpleGraph (Fin n)) : Set ℕ :=
    {m | ∀ C : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ C ∨ G ⊑ Cᶜ}
  unfold Erdos1182.f
  apply le_antisymm
  · apply csSup_le'
    rintro p ⟨G, hc, rfl, hg⟩
    change sInf (tests G) = 2*n-1 at hg
    have ne : (tests G).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hg
      omega
    have test := Nat.sInf_mem ne
    rw [hg] at test
    by_contra! h
    obtain ⟨D, hd, dc, de⟩ := trim hc hq h
    obtain ⟨C, ch, _, bad⟩ := hi D dc de
    exact bad ((IsContained.of_le hd).trans ((test C).resolve_left ch.1))
  · obtain ⟨G, hc, he, hw⟩ := lo
    apply le_csSup
    · refine ⟨(⊤ : SimpleGraph (Fin n)).edgeSet.ncard, ?_⟩
      rintro p ⟨D, _, rfl, _⟩
      exact Set.ncard_le_ncard (edgeSet_mono (show D ≤ ⊤ from le_top))
    refine ⟨G, hc, he, ?_⟩
    change sInf (tests G) = 2*n-1
    have hit : 2*n-1 ∈ tests G := by
      intro C
      by_cases h : (⊤ : SimpleGraph (Fin 3)) ⊑ C
      · exact Or.inl h
      right
      obtain ⟨D, cd, hd⟩ := @Finite.exists_le_maximal _ _ _
        (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C h
      have copy : G ⊑ Dᶜ := by
        by_cases k : (⊤ : SimpleGraph (Fin n)) ⊑ Dᶜ
        · exact (IsContained.of_le le_top).trans k
        exact hw D ⟨hd, k⟩
      exact copy.trans (IsContained.of_le (compl_le_compl cd))
    apply le_antisymm (Nat.sInf_le hit)
    refine le_csInf ⟨_, hit⟩ ?_
    intro m hm
    by_contra! lt
    obtain ⟨C, a, b⟩ := OMA.tree_ramsey_lower_witness n m hn lt G hc
    exact (hm C).elim a b

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1.H2 := by
  intro small large lower
  exact ⟨value (by decide) (by decide) (lower 3 2 (by decide)) (small 3 2 (by decide)),
    value (by decide) (by decide) (lower 4 5 (by decide)) (small 4 5 (by decide)),
    value (by decide) (by decide) (lower 5 8 (by decide)) (large 5 8 (by decide)),
    value (by decide) (by decide) (lower 6 12 (by decide)) (large 6 12 (by decide)),
    value (by decide) (by decide) (lower 7 16 (by decide)) (large 7 16 (by decide)),
    value (by decide) (by decide) (lower 8 20 (by decide)) (large 8 20 (by decide)),
    value (by decide) (by decide) (lower 9 27 (by decide)) (large 9 27 (by decide)),
    value (by decide) (by decide) (lower 10 33 (by decide)) (large 10 33 (by decide)),
    value (by decide) (by decide) (lower 11 41 (by decide)) (large 11 41 (by decide)),
    value (by decide) (by decide) (lower 12 49 (by decide)) (large 12 49 (by decide))⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2
