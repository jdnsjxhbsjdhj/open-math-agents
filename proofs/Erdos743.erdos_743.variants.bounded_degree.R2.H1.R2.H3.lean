import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2

-- Step Erdos743.erdos_743.variants.bounded_degree.R2.H1.R2.H3: hypothesis H3 of reduction Erdos743.erdos_743.variants.bounded_degree.R2.H1.R2
-- Credit: @istamenkovic

/- Exact-size extension for @bigdegenenergy's bounded degree reduction.
   See Joos, Kim, Kühn and Osthus, arXiv:1606.03953 for the tree packing theorem.
   The argument here only uses the residual minimum degree and the edge budget. -/
open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2

namespace ExactDeletion

/-- Up to four existing vertices exclude at most three fifths of the graph.
The exceptional set occupies at most a quarter, leaving a common neighbour. -/
private lemma available_clique {n : ℕ} (H : SimpleGraph (Fin n)) (bad : Finset (Fin n))
    (hb : 4 * bad.card ≤ n) (hd : ∀ v, 17 * n ≤ 20 * H.degree v)
    (k : ℕ) (hk : k ≤ 5) (hn : 80 ≤ n) :
    ∃ S : Finset (Fin n), S.card = k ∧ Disjoint S bad ∧ H.IsClique (S : Set (Fin n)) := by
  induction k with
  | zero =>
    exact ⟨∅, rfl, by simp, by rw [coe_empty]; exact isClique_empty⟩
  | succ k ih =>
    obtain ⟨S, hS, hdis, hcl⟩ := ih (by omega)
    have bound : 20 * (∑ v ∈ S, (n - H.degree v)) ≤ 4 * (3 * n) := by
      calc
        _ ≤ ∑ _v ∈ S, 3 * n := by
          rw [mul_sum]
          exact sum_le_sum fun v _ => by have := hd v; omega
        _ = S.card * (3 * n) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨w, hw, hadj⟩ := fresh_vertex H S bad (by omega)
    have hnew : w ∉ S := fun h => (hadj w h).ne rfl
    refine ⟨insert w S, by rw [card_insert_of_notMem hnew, hS],
      disjoint_insert_left.mpr ⟨hw, hdis⟩, ?_⟩
    rw [coe_insert]
    exact hcl.insert fun v hv _ => (hadj v hv).symm

private lemma clique_cycle {n k : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hs : S.card = k) (hk : 3 ≤ k) (hcl : H.IsClique (S : Set (Fin n))) :
    ∃ P : SimpleGraph (Fin n), P ≤ H ∧ P.edgeFinset.card = k ∧
      ∀ v, P.degree v = if v ∈ S then 2 else 0 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = a + 3 := ⟨k-3, by omega⟩
  let e : Fin (a+3) ≃ ↥S :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥S = a+3 by simpa using hs)).symm
  let f : Fin (a+3) ↪ Fin n := ⟨fun i => (e i).val,
    fun _ _ h => e.injective (Subtype.ext h)⟩
  have mem (i : Fin (a+3)) : f i ∈ S := (e i).property
  have deg (V : Type) (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
      G.degree v = (G.neighborSet v).ncard := (Set.ncard_eq_toFinset_card' _).symm
  refine ⟨(cycleGraph (a+3)).map f, ?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨i, j, hij, rfl, rfl⟩ := (map_adj f _ u v).mp huv
    exact hcl (mem i) (mem j) (f.injective.ne hij.ne)
  · have ec : (cycleGraph (a+3)).edgeFinset.card = a+3 := by
      have hd := (cycleGraph (a+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul] at hd
      omega
    unfold edgeFinset
    rw [← Set.ncard_eq_toFinset_card', edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]
    exact (Set.ncard_eq_toFinset_card' _).trans ec
  · intro v
    rw [deg]
    by_cases hv : v ∈ S
    · rw [if_pos hv]
      obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
      have hfi : f i = v := congrArg Subtype.val hi
      rw [← hfi, neighborSet_map, Set.ncard_image_of_injective _ f.injective, ← deg]
      exact cycleGraph_degree_three_le
    · rw [if_neg hv]
      have hn : ((cycleGraph (a+3)).map f).neighborSet v = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro u hu
        obtain ⟨i, _, _, hi, _⟩ := (map_adj f _ v u).mp hu
        exact hv (hi ▸ mem i)
      rw [hn, Set.ncard_empty]

/-- The deletion budget bounds the number of vertices with less than two spare degrees. -/
private lemma few_full {n c m : ℕ} (B : SimpleGraph (Fin n)) (hc : 4 ≤ c)
    (hm : 8 * m ≤ (c - 1) * n) (h : B.edgeFinset.card ≤ m) :
    4 * (univ.filter fun v => c - 1 ≤ B.degree v).card ≤ n := by
  let D := univ.filter fun v => c - 1 ≤ B.degree v
  have est : D.card * (c - 1) ≤ 2 * B.edgeFinset.card := by
    calc
      _ = ∑ _v ∈ D, (c - 1) := by simp
      _ ≤ ∑ v ∈ D, B.degree v :=
        sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ ∑ v, B.degree v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ = _ := B.sum_degrees_eq_twice_card_edges
  change 4 * D.card ≤ n
  apply Nat.le_of_mul_le_mul_left _ (show 0 < c - 1 by omega)
  calc
    _ = 4 * (D.card * (c - 1)) := by ring
    _ ≤ 4 * (2 * B.edgeFinset.card) := Nat.mul_le_mul_left _ est
    _ ≤ 8 * m := by omega
    _ ≤ _ := hm

/-- Insert one short cycle away from vertices whose degrees are almost saturated. -/
private lemma add_cycle {n c m k : ℕ} (G B : SimpleGraph (Fin n)) (hc : 4 ≤ c)
    (hn : 20 * c ≤ n) (hm : 8 * m ≤ (c - 1) * n)
    (hB : B ≤ G) (hd : ∀ v, 9 * n ≤ 10 * G.degree v)
    (hb : ∀ v, B.degree v ≤ c) (he : ∀ v, Even ((G \ B)ᶜ.degree v))
    (hE : B.edgeFinset.card ≤ m) (h₃ : 3 ≤ k) (h₅ : k ≤ 5) :
    ∃ L : SimpleGraph (Fin n), L ≤ G ∧ L.edgeFinset.card = B.edgeFinset.card + k ∧
      (∀ v, L.degree v ≤ c) ∧ (∀ v, Even ((G \ L)ᶜ.degree v)) := by
  let D := univ.filter fun v => c - 1 ≤ B.degree v
  have hD : 4 * D.card ≤ n := few_full B hc hm hE
  obtain ⟨S, hs, hsafe, hcl⟩ := available_clique (G \ B) D hD (by
    intro v
    have h := degree_difference hB v
    have h' := hd v
    have h'' := hb v
    refine le_trans (b := 20 * (G \ B).degree v) (by omega) ?_
    exact Nat.mul_le_mul_left 20 (le_of_eq (degree_congr v rfl))) k h₅ (by omega)
  obtain ⟨P, hp, hpE, hpD⟩ := clique_cycle (G \ B) S hs h₃ hcl
  have hdis : Disjoint B P := by
    rw [← disjoint_edgeSet, Set.disjoint_left, Sym2.forall]
    exact fun a b hab hap => (hp hap).2 hab
  have hle : B ⊔ P ≤ G := sup_le hB (hp.trans sdiff_le)
  refine ⟨B ⊔ P, hle, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ ((edge_count_union hdis).trans ?_)
    · exact edge_count_congr rfl
    · rw [hpE]
  · intro v
    rw [degree_union hdis, hpD]
    split
    · next hv =>
        have h := Finset.disjoint_left.mp hsafe hv
        have h' : ¬ c - 1 ≤ B.degree v := fun h' => h (mem_filter.mpr ⟨mem_univ _, h'⟩)
        omega
    · simpa using hb v
  · intro v
    have e := he v
    rw [degree_compl_difference hB] at e
    rw [degree_compl_difference hle, degree_union hdis, ← Nat.add_assoc, hpD]
    apply e.add
    split <;> simp

end ExactDeletion

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.H3 := by
  intro n c m _ hc hn hm G B hB hd hb he hgap
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases big : B.edgeFinset.card + 6 ≤ m
    · obtain ⟨A, hA, haE, haD, haP⟩ :=
        ih (m - 3) (by omega) (by omega) (by omega)
      obtain ⟨L, hl, count, bound, even⟩ :=
        ExactDeletion.add_cycle (k := 3) G A hc hn hm hA hd haD haP (by omega) le_rfl (by decide)
      exact ⟨L, hl, by omega, bound, even⟩
    · obtain ⟨L, hl, count, bound, even⟩ :=
        ExactDeletion.add_cycle (k := m - B.edgeFinset.card) G B hc hn hm hB hd hb he
          (by omega) (by omega) (by omega)
      exact ⟨L, hl, by omega, bound, even⟩
