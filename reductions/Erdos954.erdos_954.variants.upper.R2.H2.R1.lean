import OMAReductions.R_Erdos954_erdos_954_variants_upper_R2

/-!
The first Rosen term above x witnesses a deficit for the entire prefix
that can contribute at x. Thus relative gap control suffices, without
any estimate on the number of representations inside a gap.
-/

namespace OMA.R_Erdos954_erdos_954_variants_upper_R2_H2_R1

open Filter Erdos954

/-- Stabilization of the construction on its completed prefix. -/
def H1 : Prop :=
  ∀ k i : ℕ, i ≤ k + 1 → rosenAux k i = rosen i

/-- Ordering of the greedy minima. -/
def H2 : Prop := StrictMono rosen

/-- Consecutive Rosen terms have ratio tending to one. -/
def H3 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ᶠ n : ℕ in atTop, j * rosen (n + 1) ≤ (j + 1) * rosen n

theorem main : H1 → H2 → H3 → OMA.R_Erdos954_erdos_954_variants_upper_R2.H2 := by
  intro hs hm hg j hj
  have deficit (k : ℕ) :
      pairCount (rosenAux k) (k + 1) (rosen (k + 2)) < rosen (k + 2) := by
    let s := {n : ℕ | pairCount (rosenAux k) (k + 1) n < n}
    have hn : s.Nonempty := by
      refine ⟨(k + 2) * (k + 2) + 1, ?_⟩
      change pairCount _ _ _ < _
      unfold pairCount
      apply Nat.lt_succ_of_le
      exact (Finset.card_filter_le _ _).trans (by
        rw [Finset.card_product, Finset.card_range])
    have he : rosen (k + 2) = sInf s := by
      rw [← hs (k + 1) (k + 2) le_rfl, rosenAux]
      exact if_pos rfl
    rw [he]
    exact Nat.sInf_mem hn

  have prefix_bound (k x : ℕ)
      (hx : x < rosen (k + 2)) : solutionCount x < rosen (k + 2) := by
    refine lt_of_le_of_lt ?_ (deficit k)
    unfold solutionCount pairCount
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨_, hij, hj, hsum⟩ := hp
    have hjk : p.2 < k + 2 := hm.lt_iff_lt.mp (by omega)
    refine ⟨⟨by omega, hjk⟩, hij, hj, ?_⟩
    rw [hs k p.1 (by omega), hs k p.2 (by omega)]
    omega

  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg j hj)
  filter_upwards [eventually_ge_atTop (rosen (N + 1))] with x hx
  have hex : ∃ n : ℕ, x < rosen (n + 2) :=
    ⟨x, lt_of_lt_of_le (by omega : x < x + 2) (hm.id_le (x + 2))⟩
  let k := Nat.find hex
  have hnext : x < rosen (k + 2) := Nat.find_spec hex
  have hprev : rosen (k + 1) ≤ x := by
    by_contra! h
    have hk : 0 < k := by
      have := hm.lt_iff_lt.mp (lt_of_le_of_lt hx h)
      omega
    have hlt : x < rosen (k - 1 + 2) := by
      rwa [show k - 1 + 2 = k + 1 by omega]
    exact (Nat.find_min hex (show k - 1 < k by omega)) hlt
  have hlarge := hm.lt_iff_lt.mp (lt_of_le_of_lt hx hnext)
  exact (Nat.mul_le_mul_left j (prefix_bound k x hnext).le).trans
    ((hN (k + 1) (by omega)).trans (Nat.mul_le_mul_left (j + 1) hprev))

end OMA.R_Erdos954_erdos_954_variants_upper_R2_H2_R1
