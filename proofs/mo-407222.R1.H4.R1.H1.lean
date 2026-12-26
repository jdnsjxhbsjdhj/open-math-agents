import OMAReductions.R_mo_407222_R1_H4_R1

-- Finite inclusion-exclusion and coloring counts.
-- Reuses the canonical definitions of Wolfgang's MO407222 problem, PR173312.
-- Parent reduction by WorkBuddy / DeepSeek-V4.1-Flash, PR239339.

section

open Finset OMA.S_mo_407222

private lemma tf_inversion {α β : Type*} [DecidableEq α] [Fintype β]
    (E A : Finset α) (f : β → Finset α) (hf : ∀ b, f b ⊆ E) :
    (∑ b, if f b = A then (1 : ℤ) else 0) =
    ∑ B ∈ E.powerset, if A ⊆ B then
      (-1) ^ (B.card - A.card) * (∑ b, if B ⊆ f b then 1 else 0) else 0 := by
  simp_rw [← ite_zero_mul, mul_sum, ite_zero_mul_ite_zero, mul_one]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_filter, show E.powerset.filter (fun B => A ⊆ B ∧ B ⊆ f b) = Icc A (f b) by
    ext; simp; exact fun _ h => h.trans (hf b)]
  unfold Icc instLocallyFiniteOrder LocallyFiniteOrder.ofIcc
  by_cases h : A ⊆ f b
  · simp [h, fun x : (f b \ A).powerset =>
        card_union_of_disjoint (disjoint_sdiff_self_left.mono_left (mem_powerset.1 x.2)),
      sum_attach _ fun x : Finset α => (-1 : ℤ) ^ x.card, sum_powerset_neg_one_pow_card,
      ← h.ge_iff_eq']
  · simp [h]
    exact fun e => h e.ge

private lemma tf_walk {V K : Type*} {G : SimpleGraph V} (c : V → K)
    (hc : ∀ u v, G.Adj u v → c u = c v) {u v : V} (w : G.Walk u v) : c u = c v := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hc _ _ h).trans ih

private noncomputable def tf_equiv {V K : Type*} (G : SimpleGraph V) :
    {c : V → K // ∀ u v, G.Adj u v → c u = c v} ≃ (G.ConnectedComponent → K) where
  toFun c := Quot.lift c.1 fun _ _ h => h.elim (tf_walk c.1 c.2)
  invFun f := ⟨fun v => f (Quot.mk _ v), fun _ _ h => congrArg f (Quot.sound h.reachable)⟩
  right_inv f := funext fun q => Quot.inductionOn q fun _ => rfl

private noncomputable def tf_edges {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finset (Sym2 V) := G.edgeSet.toFinite.toFinset

private lemma tf_from {V : Type} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph.fromEdgeSet (tf_edges G : Set (Sym2 V)) = G := by
  simp [tf_edges]

private lemma tf_mono {V : Type} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (c : V → Fin k) : tf_edges (monoGraph G c) ⊆ tf_edges G := by
  simp [tf_edges]
  exact fun _ _ h => h.1

private lemma tf_force_iff {V : Type} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (c : V → Fin k) (B : Finset (Sym2 V)) (hB : B ⊆ tf_edges G) :
    B ⊆ tf_edges (monoGraph G c) ↔
      ∀ u v, (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).Adj u v → c u = c v := by
  simp only [subset_iff, Sym2.forall, tf_edges, Set.Finite.mem_toFinset, SimpleGraph.mem_edgeSet] at *
  exact ⟨fun h u v huv => (h u v huv.1).2, fun h u v he => ⟨hB u v he, h u v ⟨he, (hB u v he).ne⟩⟩⟩

private lemma tf_force_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (B : Finset (Sym2 V)) (hB : B ⊆ tf_edges G) :
    (∑ c : V → Fin k, if B ⊆ tf_edges (monoGraph G c) then (1 : ℤ) else 0) =
      (k : ℤ) ^ Nat.card (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).ConnectedComponent := by
  classical
  simp_rw [tf_force_iff G _ B hB]
  have := Fintype.card_congr (tf_equiv (K := Fin k) (.fromEdgeSet (B : Set (Sym2 V))))
  simp_all [Fintype.card_subtype]

private lemma tf_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (A : Finset (Sym2 V)) :
    exactEdgeCount (tf_edges G) A k =
      ∑ c : V → Fin k, if tf_edges (monoGraph G c) = A then 1 else 0 := by
  rw [tf_inversion _ A _ (tf_mono G)]
  unfold exactEdgeCount
  exact sum_congr rfl fun B hB => by simp [tf_force_count G k B (mem_powerset.1 hB)]

private lemma tf_edge_sum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (stat : SimpleGraph V → ℚ) :
    (∑ A ∈ (tf_edges G).powerset, (exactEdgeCount (tf_edges G) A k : ℚ) *
      stat (SimpleGraph.fromEdgeSet (A : Set (Sym2 V)))) =
    ∑ c : V → Fin k, stat (monoGraph G c) := by
  push_cast [tf_exact G k, sum_mul, boole_mul]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => by simp [tf_mono, tf_from]

theorem OMA.solution : OMA.R_mo_407222_R1_H4_R1.H1 := by
  classical
  intro V _ G k s
  unfold meanOverColors edgeAverage
  congr 1
  exact (tf_edge_sum G k _).symm

end
