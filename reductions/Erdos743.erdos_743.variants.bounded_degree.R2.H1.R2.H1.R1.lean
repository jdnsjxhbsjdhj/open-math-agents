import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2
import Mathlib

/-! Complete a dense-host tree packing by matching missing leaves to reserve edges. -/

-- Credit: @bigdegenenergy
-- Leaf replacement and the Hall bounds follow the R3 reduction by @muhuuh.

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1

open Finset SimpleGraph
open scoped Classical

/-- An edge of a tree with a leaf put back: either an old edge (the leaf edge removed) or the new
leaf edge `s(f z, y)`. -/
private lemma updated_leaf_edge_cases {k n : ℕ} (T : SimpleGraph (Fin k)) (ℓ z : Fin k) (f : Fin k → Fin n)
    (y : Fin n) (hleaf : ∀ w, T.Adj ℓ w ↔ w = z) {u v : Fin n}
    (h : (T.map (Function.update f ℓ y)).Adj u v) :
    ((T.deleteEdges {s(ℓ, z)}).map f).Adj u v ∨ s(u, v) = s(f z, y) := by
  obtain ⟨huv, a, b, hab, rfl, rfl⟩ := h
  have hzl : z ≠ ℓ := fun h => (hleaf z).2 rfl |>.ne h.symm
  by_cases ha : a = ℓ
  · subst ha
    have hb : b = z := (hleaf b).1 hab
    subst hb
    right
    rw [Function.update_self, Function.update_of_ne hzl, Sym2.eq_swap]
  · by_cases hb : b = ℓ
    · subst hb
      have ha' : a = z := (hleaf a).1 hab.symm
      subst ha'
      right
      rw [Function.update_self, Function.update_of_ne hzl]
    · left
      rw [Function.update_of_ne ha, Function.update_of_ne hb] at huv ⊢
      refine ⟨huv, a, b, ?_, rfl, rfl⟩
      refine (deleteEdges_adj).2 ⟨hab, ?_⟩
      intro hmem
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ha h1
      · exact hb h2

/-- A tree outside `J` (marked by `ℓ = z`) loses no edge. -/
private lemma delete_diagonal {k : ℕ} (T : SimpleGraph (Fin k)) (z : Fin k) :
    T.deleteEdges {s(z, z)} = T := by
  ext a b
  rw [deleteEdges_adj]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    intro hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.ne (h1.trans h2.symm)
    · exact h.ne (h1.trans h2.symm)

set_option maxHeartbeats 1000000 in
private lemma card_packed_trees {n : ℕ} (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (g : (k : S) → Fin k → Fin n) (hg_inj : ∀ k, Function.Injective (g k))
    (hT : ∀ k : S, (T k).IsTree) (hg_disj : ∀ k l : S, (k : ℕ) < l →
      Disjoint ((T k).map (g k)).edgeSet ((T l).map (g l)).edgeSet) :
    (⨆ k : S, (T k).map (g k)).edgeFinset.card = ∑ k ∈ S, (k - 1) := by
  let P : SimpleGraph (Fin n) := ⨆ k : S, (T k).map (g k)
  change P.edgeFinset.card = _
  let E : S → Finset (Sym2 (Fin n)) := fun k => ((T k).map (g k)).edgeFinset
  have hE : P.edgeFinset = S.attach.biUnion E := by
    ext e
    simp only [E, mem_edgeFinset, mem_biUnion, mem_attach, true_and]
    induction e using Sym2.ind with
    | _ u v => simp only [P, mem_edgeSet, iSup_adj]
  have hdE : (S.attach : Set S).PairwiseDisjoint E := by
    intro k _ l _ hkl
    rw [Function.onFun, Finset.disjoint_left]
    intro e hk hl
    have hk' : e ∈ ((T k).map (g k)).edgeSet := mem_edgeFinset.1 hk
    have hl' : e ∈ ((T l).map (g l)).edgeSet := mem_edgeFinset.1 hl
    rcases lt_or_gt_of_ne (fun h => hkl (Subtype.ext h)) with hlt | hgt
    · exact Set.disjoint_left.1 (hg_disj k l hlt) hk' hl'
    · exact Set.disjoint_left.1 (hg_disj l k hgt) hl' hk'
  rw [hE, card_biUnion hdE]
  calc
    ∑ k ∈ S.attach, (E k).card = ∑ k ∈ S.attach, ((k : ℕ) - 1) := by
      apply sum_congr rfl
      intro k _
      have ht : (T k).edgeFinset.card + 1 = (k : ℕ) := by
        simpa only [Fintype.card_fin] using (hT k).card_edgeFinset
      calc
        (E k).card = (T k).edgeFinset.card := by
          have hm := card_edgeFinset_map (⟨g k, hg_inj k⟩ : Fin k ↪ Fin n) (T k)
          convert hm using 1 <;>
            exact OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.edge_count_congr rfl
        _ = (k : ℕ) - 1 := by omega
    _ = ∑ k ∈ S, (k - 1) := sum_attach S fun k => k - 1

/-- Embed the trees with at most one leaf removed per tree. Keep a dense reserve
graph among the unused edges and distribute the leaf parents over its vertices. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1 / 1000 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
        (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
        S ⊆ Icc 2 n → 7 * n / 8 ≤ S.card →
        (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
        (∑ k ∈ S, (k - 1)) = H.edgeFinset.card →
        ∀ a : ℝ, (9 / 10 : ℝ) ≤ a → a ≤ 39 / 40 →
        (∀ v : Fin n, |(H.degree v : ℝ) - a * n| ≤ 8 * η * n) →
        (∀ u v : Fin n, u ≠ v →
          |((univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card : ℝ) -
            a ^ 2 * n| ≤ 20 * η * n) →
        ∃ (A : Finset (Fin n)) (J : Finset S) (L : SimpleGraph (Fin n)) (ℓ z : (k : S) → Fin k)
          (f : (k : S) → Fin k → Fin n),
          (∀ k, Function.Injective (f k)) ∧
          (∀ k ∈ J, (∀ w, (T k).Adj (ℓ k) w ↔ w = z k) ∧ f k (z k) ∈ A ∧
            ∀ v, v ≠ ℓ k → v ≠ z k → f k v ∉ A) ∧
          (∀ k ∉ J, ℓ k = z k) ∧
          (∀ k l : S, (k : ℕ) < l →
            Disjoint (((T k).deleteEdges {s(ℓ k, z k)}).map (f k)).edgeSet
              (((T l).deleteEdges {s(ℓ l, z l)}).map (f l)).edgeSet) ∧
          let C : SimpleGraph (Fin n) :=
            ⨆ k : S, ((T k).deleteEdges {s(ℓ k, z k)}).map (f k)
          C ≤ H ∧ L ≤ H \ C ∧
          (∀ u v, L.Adj u v → u ∈ A) ∧
          (∀ u ∈ A, 7 * (A.card - 1) ≤ 8 * L.degree u) ∧
          (∀ u ∈ A, 7 * (A.card - 1) ≤ 16 * (J.filter (fun k => f k (z k) = u)).card ∧
            16 * (J.filter (fun k => f k (z k) = u)).card ≤ 9 * (A.card - 1)) ∧
          J.card ≤ L.edgeFinset.card

/-- Assign distinct reserve edges to the parent slots at their endpoints. -/
def H2 : Prop :=
  ∀ (n : ℕ) (ι : Type) (J : Finset ι) (A : Finset (Fin n)) (L : SimpleGraph (Fin n))
    (x : ι → Fin n),
    (∀ u v, L.Adj u v → u ∈ A) →
    (∀ u ∈ A, 7 * (A.card - 1) ≤ 8 * L.degree u) →
    (∀ j ∈ J, x j ∈ A) →
    (∀ u ∈ A, 7 * (A.card - 1) ≤ 16 * (J.filter (fun j => x j = u)).card ∧
      16 * (J.filter (fun j => x j = u)).card ≤ 9 * (A.card - 1)) →
    J.card ≤ L.edgeFinset.card →
    ∃ y : ι → Fin n, (∀ j ∈ J, L.Adj (x j) (y j)) ∧ Set.InjOn (fun j => s(x j, y j)) J

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.H1 := by
  intro h1 h2 d hd η hη hηmax
  obtain ⟨N, hN⟩ := h1 d hd η hη hηmax
  refine ⟨N, fun n hn H _ S T hS hSc hT hsum a ha ha' hdegH hcodH => ?_⟩
  obtain ⟨A, J, L, ℓ, z, f, hinj, hJ, hnJ, hdisj, hC_le, hLC, hLA, hdeg, hload, hcard⟩ :=
    hN n hn H S T hS hSc hT hsum a ha ha' hdegH hcodH
  set C : SimpleGraph (Fin n) :=
    ⨆ k : S, ((T k).deleteEdges {s(ℓ k, z k)}).map (f k) with hC
  have hLadj : ∀ u v, L.Adj u v → H.Adj u v ∧ ¬ C.Adj u v :=
    fun u v h => (sdiff_adj H C u v).1 (hLC h)
  obtain ⟨y, hyL, hyinj⟩ := h2 n S J A L (fun k => f k (z k)) hLA
    hdeg (fun k hk => (hJ k hk).2.1) hload hcard
  -- the new maps: absorbing trees get their leaf back
  let g : (k : S) → Fin k → Fin n := fun k =>
    if k ∈ J then Function.update (f k) (ℓ k) (y k) else f k
  -- every edge of a new image is an old (trimmed) edge, or the leaf edge of an absorbing tree
  have hcases : ∀ (k : S) (u v : Fin n), ((T k).map (g k)).Adj u v →
      (((T k).deleteEdges {s(ℓ k, z k)}).map (f k)).Adj u v ∨
        (k ∈ J ∧ s(u, v) = s(f k (z k), y k)) := by
    intro k u v h
    by_cases hk : k ∈ J
    · have hgk : g k = Function.update (f k) (ℓ k) (y k) := if_pos hk
      rw [hgk] at h
      rcases updated_leaf_edge_cases (T k) (ℓ k) (z k) (f k) (y k) (hJ k hk).1 h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨hk, h'⟩
    · have hgk : g k = f k := if_neg hk
      rw [hgk] at h
      left
      rw [hnJ k hk, delete_diagonal]
      exact h
  -- trimmed images are covered by `C`
  have hcov : ∀ (k : S) (u v : Fin n),
      (((T k).deleteEdges {s(ℓ k, z k)}).map (f k)).Adj u v → C.Adj u v := by
    intro k u v h
    rw [hC, iSup_adj]
    exact ⟨k, h⟩
  -- leaf edges are edges of `L`, so no trimmed image covers them
  have hleafL : ∀ k ∈ J, ∀ u v : Fin n, s(u, v) = s(f k (z k), y k) → L.Adj u v := by
    intro k hk u v huv
    have hm : s(f k (z k), y k) ∈ L.edgeSet := (mem_edgeSet L).2 (hyL k hk)
    rw [← huv] at hm
    exact (mem_edgeSet L).1 hm
  have hg_inj : ∀ k, Function.Injective (g k) := by
    intro k
    by_cases hk : k ∈ J
    · have hgk : g k = Function.update (f k) (ℓ k) (y k) := if_pos hk
      rw [hgk]
      obtain ⟨hleaf, hzA, hout⟩ := hJ k hk
      have hyA : y k ∈ A := hLA _ _ (hyL k hk).symm
      have hzy : f k (z k) ≠ y k := (hyL k hk).ne
      have hy_ne : ∀ b, b ≠ ℓ k → y k ≠ f k b := by
        intro b hb hyb
        by_cases hbz : b = z k
        · subst hbz
          exact hzy hyb.symm
        · exact hout b hb hbz (hyb ▸ hyA)
      intro a b hab
      by_cases ha : a = ℓ k
      · by_cases hb : b = ℓ k
        · rw [ha, hb]
        · subst ha
          rw [Function.update_self, Function.update_of_ne hb] at hab
          exact absurd hab (hy_ne b hb)
      · by_cases hb : b = ℓ k
        · subst hb
          rw [Function.update_self, Function.update_of_ne ha] at hab
          exact absurd hab.symm (hy_ne a ha)
        · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
          exact hinj k hab
    · have hgk : g k = f k := if_neg hk
      rw [hgk]
      exact hinj k
  have hg_disj : ∀ k l : S, (k : ℕ) < l →
      Disjoint ((T k).map (g k)).edgeSet ((T l).map (g l)).edgeSet := by
    intro k l hkl
    have hkl' : k ≠ l := fun h => (lt_irrefl (k : ℕ)) (h ▸ hkl)
    rw [Set.disjoint_left]
    intro e
    induction e using Sym2.ind with
    | _ u v =>
    intro hk hl
    have hk' := hcases k u v ((mem_edgeSet _).1 hk)
    have hl' := hcases l u v ((mem_edgeSet _).1 hl)
    rcases hk' with hk' | ⟨hkJ, hke⟩ <;> rcases hl' with hl' | ⟨hlJ, hle⟩
    · exact Set.disjoint_left.1 (hdisj k l hkl) ((mem_edgeSet _).2 hk') ((mem_edgeSet _).2 hl')
    · exact (hLadj u v (hleafL l hlJ u v hle)).2 (hcov k u v hk')
    · exact (hLadj u v (hleafL k hkJ u v hke)).2 (hcov l u v hl')
    · exact hkl' (hyinj (Finset.mem_coe.2 hkJ) (Finset.mem_coe.2 hlJ) (hke.symm.trans hle))

  let P : SimpleGraph (Fin n) := ⨆ k : S, (T k).map (g k)
  have hP_le : P ≤ H := by
    apply iSup_le
    intro k u v hk
    rcases hcases k u v hk with hold | ⟨hkJ, he⟩
    · exact hC_le (hcov k u v hold)
    · exact (hLadj _ _ (hleafL k hkJ u v he)).1
  have hP_card : P.edgeFinset.card = H.edgeFinset.card :=
    (card_packed_trees S T g hg_inj (fun k => (hT k k.2).1) hg_disj).trans hsum
  have heq : P.edgeFinset = H.edgeFinset :=
    Finset.eq_of_subset_of_card_le (edgeFinset_mono hP_le) hP_card.ge
  refine ⟨g, hg_inj, hg_disj, le_antisymm hP_le ?_⟩
  apply edgeFinset_subset_edgeFinset.1
  rw [heq]

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1
