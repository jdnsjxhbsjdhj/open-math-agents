import OMAReductions.R_Erdos544_erdos_544_parts_ii_R1

namespace OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R2

-- Transfer the Ramsey guarantee to the complement of any small deletion.
def H1 : Prop :=
  ∀ n d k : ℕ,
    (∀ G : SimpleGraph (Fin n),
      (∀ u v w : Fin n, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
    ∀ G : SimpleGraph (Fin (n + d)),
      (∀ u v w : Fin (n + d), ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
      ∀ D : Finset (Fin (n + d)), D.card ≤ d →
      ∃ S : Finset (Fin (n + d)), S.card = k ∧ Disjoint S D ∧
        ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

-- A transversal problem for triangle-free graphs of independence number k
-- in which every vertex has at least floor(k/m) neighbours.
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ N : ℕ, ∀ G : SimpleGraph (Fin N),
      (∀ u v w : Fin N, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
      (∃ S : Finset (Fin N), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
      (¬ ∃ S : Finset (Fin N), S.card = k + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
      (∀ x : Fin N, ∃ B : Finset (Fin N), k / m ≤ B.card ∧ ∀ y ∈ B, G.Adj x y) →
      ∃ D : Finset (Fin N), D.card ≤ k / m ∧
        ∀ S : Finset (Fin N), S.card = k →
          (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → ¬ Disjoint S D

theorem main : H1 → H2 → OMA.R_Erdos544_erdos_544_parts_ii_R1.H2 := by
  classical
  intro transfer hit m hm
  obtain ⟨K, hK⟩ := hit m hm
  refine ⟨K, ?_⟩
  intro k hk n hn G ht
  have avoid := transfer n (k / m) k hn G ht
  by_contra hbad
  obtain ⟨A, hA, _, hi⟩ := avoid ∅ (by simp)
  have dense : ∀ x, ∃ B : Finset (Fin (n + k / m)),
      k / m ≤ B.card ∧ ∀ y ∈ B, G.Adj x y := by
    intro x
    let B := Finset.univ.filter (G.Adj x)
    refine ⟨B, ?_, fun y hy => (Finset.mem_filter.mp hy).2⟩
    by_contra! hsmall
    have hx : x ∉ B := by simp [B]
    obtain ⟨S, hs, hd, hind⟩ := avoid (insert x B) (by
      rw [Finset.card_insert_of_notMem hx]
      omega)
    have hout := Finset.disjoint_left.mp hd
    have hfree : ∀ y ∈ S, ¬ G.Adj x y := by
      intro y hy he
      exact hout hy (Finset.mem_insert_of_mem (show y ∈ B from
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, he⟩))
    apply hbad
    refine ⟨insert x S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => hout h (Finset.mem_insert_self _ _)), hs]
    · intro u hu v hv
      rcases Finset.mem_insert.mp hu with rfl | hus <;>
        rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact G.loopless.irrefl _
      · exact hfree _ hvs
      · exact fun e => hfree _ hus e.symm
      · exact hind _ hus _ hvs
  obtain ⟨D, hd, hhit⟩ := hK k hk _ G ht ⟨A, hA, hi⟩ hbad dense
  obtain ⟨S, hs, hdis, hind⟩ := avoid D hd
  exact hhit S hs hind hdis

end OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R2
