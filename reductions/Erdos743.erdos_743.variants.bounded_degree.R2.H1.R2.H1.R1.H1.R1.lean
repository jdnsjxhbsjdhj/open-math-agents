import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1
import Mathlib

/-! Remove small trees by a low-load packing before completing the remaining packing. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

/-- Pack the trees with at most n / 100 vertices with low load at each host vertex. -/
def H1 : Prop :=
  ∀ (n d : ℕ), 1000 ≤ n → 1000 * d ≤ n → ∀ (G : SimpleGraph (Fin n))
    (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
    (∀ v, 8 * n ≤ 10 * G.degree v) →
    S ⊆ Icc 2 (n / 100) →
    (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
    ∃ f : (k : ℕ) → Fin k → Fin n,
      (∀ k ∈ S, Function.Injective (f k)) ∧
      (∀ k ∈ S, ∀ l ∈ S, k ≠ l → Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
      (⨆ k : S, (T k).map (f k)) ≤ G ∧
      ∀ v, (⨆ k : S, (T k).map (f k)).degree v ≤ n / 1000 + d

/-- Exact packing for linear-order trees, with at least three fifths of n in the middle band. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
    S ⊆ Icc (n / 100 + 1) n →
    3 * n / 5 ≤ (S ∩ Icc ((n + 7) / 8) (7 * n / 8)).card →
    (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
    ∑ k ∈ S, (k - 1) = G.edgeFinset.card →
    ∀ a : ℝ, (9 / 10 : ℝ) ≤ a → a ≤ 39 / 40 →
      (∀ v, |(G.degree v : ℝ) - a * n| ≤ (1 / 100 : ℝ) * n) →
      (∀ u v : Fin n, u ≠ v →
        |((univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)).card : ℝ) -
          a ^ 2 * n| ≤ (3 / 125 : ℝ) * n) →
      ∃ f : (k : ℕ) → Fin k → Fin n,
        (∀ k ∈ S, Function.Injective (f k)) ∧
        (∀ k ∈ S, ∀ l ∈ S, k ≠ l → Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
        (⨆ k : S, (T k).map (f k)) ≤ G

lemma packing_edges {n : ℕ} {S : Finset ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}
    {f : (k : ℕ) → Fin k → Fin n}
    (hinj : ∀ k ∈ S, Function.Injective (f k))
    (hdisj : ∀ k ∈ S, ∀ l ∈ S, k ≠ l →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet)
    (ht : ∀ k ∈ S, (T k).IsTree) :
    (⨆ k : S, (T k).map (f k)).edgeFinset.card = ∑ k ∈ S, (k - 1) := by
  let E : S → Finset (Sym2 (Fin n)) := fun k => ((T k).map (f k)).edgeFinset
  have he : (⨆ k : S, (T k).map (f k)).edgeFinset = S.attach.biUnion E := by
    ext e
    simp only [E, mem_edgeFinset, mem_biUnion, mem_attach, true_and]
    induction e using Sym2.ind with
    | _ u v => simp only [mem_edgeSet, iSup_adj]
  have hd : (S.attach : Set S).PairwiseDisjoint E := by
    intro k _ l _ hkl
    exact Finset.disjoint_left.mpr fun e hk hl =>
      Set.disjoint_left.mp (hdisj k k.2 l l.2 (fun h => hkl (Subtype.ext h)))
        (mem_edgeFinset.mp hk) (mem_edgeFinset.mp hl)
  rw [he, card_biUnion hd]
  rw [← sum_attach S (fun k => k - 1)]
  apply sum_congr rfl
  intro k _
  have hk : (T k).edgeFinset.card + 1 = (k : ℕ) := by
    simpa only [Fintype.card_fin] using (ht k k.2).card_edgeFinset
  have hm := card_edgeFinset_map (⟨f k, hinj k k.2⟩ : Fin k ↪ Fin n) (T k)
  have hm' : (E k).card = (T k).edgeFinset.card := by
    convert hm using 1 <;>
      exact OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.edge_count_congr rfl
  omega

private lemma codegree_drop {n : ℕ} (G L : SimpleGraph (Fin n)) (u v : Fin n)
    [DecidableRel G.Adj] [DecidableRel (G \ L).Adj] :
    let C := univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)
    let D := univ.filter (fun w : Fin n => (G \ L).Adj u w ∧ (G \ L).Adj v w)
    D.card ≤ C.card ∧ C.card ≤ D.card + L.degree u + L.degree v := by
  dsimp only
  let C := univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)
  let D := univ.filter (fun w : Fin n => (G \ L).Adj u w ∧ (G \ L).Adj v w)
  change D.card ≤ C.card ∧ C.card ≤ D.card + L.degree u + L.degree v
  have hsub : D ⊆ C := by
    intro w hw
    have h := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, h.1.1, h.2.1⟩
  refine ⟨card_le_card hsub, ?_⟩
  have hcover : C \ D ⊆ L.neighborFinset u ∪ L.neighborFinset v := by
    intro w hw
    obtain ⟨hwC, hwD⟩ := mem_sdiff.mp hw
    obtain ⟨hu, hv⟩ := (mem_filter.mp hwC).2
    simp only [mem_union, mem_neighborFinset]
    by_contra! hab
    exact hwD (mem_filter.mpr ⟨mem_univ _, ⟨hu, hab.1⟩, ⟨hv, hab.2⟩⟩)
  have hh := (card_le_card hcover).trans (card_union_le (s := L.neighborFinset u)
    (t := L.neighborFinset v))
  simp only [card_neighborFinset_eq_degree] at hh
  have he := card_sdiff_add_card_eq_card hsub
  omega

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1.H1 := by
  intro small large d hd η hη hηmax
  obtain ⟨N, hN⟩ := large d hd
  refine ⟨max (1000 * d) (max N 1000), ?_⟩
  intro n hn H _ S T hS hSc hT hsum a ha ha' hdeg hcod
  have hnd : 1000 * d ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn0 : 1000 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  let J := S.filter fun k => k ≤ n / 100
  let K := S \ J
  have hJS : J ⊆ S := filter_subset _ _
  have hKS : K ⊆ S := sdiff_subset
  have hJ : J ⊆ Icc 2 (n / 100) := by
    intro k hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hS (hJS hk))).1, (mem_filter.mp hk).2⟩
  have hK : K ⊆ Icc (n / 100 + 1) n := by
    intro k hk
    refine mem_Icc.mpr ⟨?_, (mem_Icc.mp (hS (hKS hk))).2⟩
    by_contra! h
    exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨hKS hk, by omega⟩)
  have hmin (v : Fin n) : 8 * n ≤ 10 * H.degree v := by
    have h := (abs_le.mp (hdeg v)).1
    have h₁ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)
    have h₂ := mul_le_mul_of_nonneg_right hηmax (Nat.cast_nonneg n)
    exact_mod_cast (show (8 : ℝ) * n ≤ 10 * H.degree v by linarith)
  obtain ⟨f, hfi, hfd, hfC, hfdeg⟩ := small n d hn0 hnd H J T
    (fun v => by rw [OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.degree_congr v (show H = H from rfl)]; exact hmin v)
    hJ (fun k hk => hT k (hJS hk))
  let C : SimpleGraph (Fin n) := ⨆ k : J, (T k).map (f k)
  let R := H \ C
  have hC (v : Fin n) : (C.degree v : ℝ) ≤ (1 / 500 : ℝ) * n := by
    have h : 500 * C.degree v ≤ n := by
      have hv := hfdeg v
      change C.degree v ≤ n / 1000 + d at hv
      omega
    have h' : (500 : ℝ) * C.degree v ≤ n := by exact_mod_cast h
    linarith
  have hsplit : (∑ k ∈ K, (k - 1)) + ∑ k ∈ J, (k - 1) = ∑ k ∈ S, (k - 1) := by
    rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hJS]
  have hbudget : ∑ k ∈ K, (k - 1) = R.edgeFinset.card := by
    have hc := packing_edges hfi hfd (fun k hk => (hT k (hJS hk)).1)
    change C.edgeFinset.card = _ at hc
    have hh : R.edgeFinset.card + C.edgeFinset.card = H.edgeFinset.card := by
      convert (show
        (H \ C).edgeFinset.card + C.edgeFinset.card = H.edgeFinset.card by
          rw [edgeFinset_sdiff]
          exact card_sdiff_add_card_eq_card (edgeFinset_mono hfC)) using 2 <;>
        exact OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.edge_count_congr rfl
    omega
  let M := Icc ((n + 7) / 8) (7 * n / 8)
  let U := Icc 2 n
  have hU : U.card = n - 1 := by simp [U]
  have hM : M.card = 7 * n / 8 + 1 - (n + 7) / 8 := by simp [M]
  have hmiss : (U \ S).card + S.card = U.card := card_sdiff_add_card_eq_card hS
  have hmid : 3 * n / 5 ≤ (K ∩ M).card := by
    have hsub : M \ (U \ S) ⊆ K ∩ M := by
      intro k hk
      obtain ⟨hkm, hkn⟩ := mem_sdiff.mp hk
      have hm := mem_Icc.mp hkm
      have hkU : k ∈ U := mem_Icc.mpr ⟨by omega, by omega⟩
      have hkS : k ∈ S := by by_contra hh; exact hkn (mem_sdiff.mpr ⟨hkU, hh⟩)
      have hkJ : k ∉ J := fun h => by have := (mem_filter.mp h).2; omega
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hkS, hkJ⟩, hkm⟩
    have hh := card_le_card_sdiff_add_card (s := M) (t := U \ S)
    have hh' := card_le_card hsub
    omega
  have hRd (v : Fin n) : |(R.degree v : ℝ) - a * n| ≤ (1 / 100 : ℝ) * n := by
    have hv : R.degree v + C.degree v = H.degree v := by
      convert (show (H \ C).degree v + C.degree v = H.degree v by
        simp only [← card_neighborFinset_eq_degree, neighborFinset_sdiff]
        exact card_sdiff_add_card_eq_card (fun w hw =>
          (mem_neighborFinset H v w).mpr (hfC ((mem_neighborFinset C v w).mp hw)))) using 2 <;>
        exact OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.degree_congr v rfl
    have hv' : (R.degree v : ℝ) + C.degree v = H.degree v := by exact_mod_cast hv
    have h := abs_le.mp (hdeg v)
    have hh := mul_le_mul_of_nonneg_right hηmax (Nat.cast_nonneg n)
    have hz : (0 : ℝ) ≤ C.degree v := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith [h.1, hC v], by linarith [h.2]⟩
  have hRc (u v : Fin n) (huv : u ≠ v) :
      |((univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card : ℝ) - a ^ 2 * n| ≤
        (3 / 125 : ℝ) * n := by
    let B := (univ.filter (fun w => H.Adj u w ∧ H.Adj v w)).card
    let D := (univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card
    have hh : D ≤ B ∧ B ≤ D + C.degree u + C.degree v :=
      @codegree_drop n H C u v inferInstance (inferInstanceAs (DecidableRel R.Adj))
    have hb₁ : (D : ℝ) ≤ B := by exact_mod_cast hh.1
    have hb₂ : (B : ℝ) ≤ D + C.degree u + C.degree v := by exact_mod_cast hh.2
    have hb₃ : |(B : ℝ) - a ^ 2 * n| ≤ 20 * η * n := hcod u v huv
    have ht := mul_le_mul_of_nonneg_right hηmax (Nat.cast_nonneg n)
    change |(D : ℝ) - a ^ 2 * n| ≤ _
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hb₃).1, hC u, hC v], by linarith [(abs_le.mp hb₃).2]⟩
  obtain ⟨g, hgi, hgd, hgR⟩ := hN n hnN R K T hK hmid (fun k hk => hT k (hKS hk)) (by convert hbudget using 1 <;> exact OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.edge_count_congr rfl) a ha ha'
    (fun v => by convert hRd v using 4 <;> exact OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.degree_congr v rfl)
    (fun u v huv => by convert hRc u v huv using 5 <;> ext w <;> simp only [mem_filter])
  let e : (k : S) → Fin k → Fin n := fun k => if (k : ℕ) ∈ J then f k else g k
  have heJ (k : S) (hk : (k : ℕ) ∈ J) : e k = f k := if_pos hk
  have heK (k : S) (hk : (k : ℕ) ∉ J) : e k = g k := if_neg hk
  have hcross (k l : S) (hk : (k : ℕ) ∈ J) (hl : (l : ℕ) ∈ K) :
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (g l)).edgeSet := by
    rw [Set.disjoint_left]
    intro edge
    induction edge using Sym2.ind with
    | _ u v =>
      intro h₁ h₂
      have hc : C.Adj u v := iSup_adj.mpr ⟨⟨k, hk⟩, h₁⟩
      have hr : R.Adj u v := hgR (iSup_adj.mpr ⟨⟨l, hl⟩, h₂⟩)
      exact hr.2 hc
  refine ⟨∅, ∅, ⊥, fun k => ⟨0, by have := (mem_Icc.mp (hS k.2)).1; omega⟩,
    fun k => ⟨0, by have := (mem_Icc.mp (hS k.2)).1; omega⟩, e, ?_, by simp, by simp, ?_, ?_⟩
  · intro k
    by_cases hk : (k : ℕ) ∈ J
    · rw [heJ k hk]
      exact hfi k hk
    · rw [heK k hk]
      exact hgi k (mem_sdiff.mpr ⟨k.2, hk⟩)
  · intro k l hkl
    have hdiag (k : S) (u : Fin k) : (T k).deleteEdges {s(u, u)} = T k := by
      ext x y
      rw [deleteEdges_adj]
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      exact ⟨And.left, fun h => ⟨h, fun hh => h.ne (by rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)⟩⟩
    rw [hdiag, hdiag]
    by_cases hk : (k : ℕ) ∈ J <;> by_cases hl : (l : ℕ) ∈ J
    · rw [heJ k hk, heJ l hl]
      exact hfd k hk l hl hkl.ne
    · rw [heJ k hk, heK l hl]
      exact hcross k l hk (mem_sdiff.mpr ⟨l.2, hl⟩)
    · rw [heK k hk, heJ l hl]
      exact (hcross l k hl (mem_sdiff.mpr ⟨k.2, hk⟩)).symm
    · rw [heK k hk, heK l hl]
      exact hgd k (mem_sdiff.mpr ⟨k.2, hk⟩) l (mem_sdiff.mpr ⟨l.2, hl⟩) hkl.ne
  · dsimp only
    refine ⟨?_, bot_le, by simp, by simp, by simp, by simp⟩
    apply iSup_le
    intro k u v h
    have hadj : ((T k).map (e k)).Adj u v := map_monotone _ (deleteEdges_le _) h
    by_cases hk : (k : ℕ) ∈ J
    · rw [heJ k hk] at hadj
      exact hfC (iSup_adj.mpr ⟨⟨k, hk⟩, hadj⟩)
    · rw [heK k hk] at hadj
      exact (hgR (iSup_adj.mpr ⟨⟨k, mem_sdiff.mpr ⟨k.2, hk⟩⟩, hadj⟩)).1

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1
