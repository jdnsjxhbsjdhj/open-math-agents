import OMAReductions.R_graham_haggkvist_conjecture_R1

-- Reduction graham-haggkvist-conjecture.R1.H2.R2 of step graham-haggkvist-conjecture.R1.H2
-- Credit: @emirhanbakir

/-!
# Unconditional resolution of the m = 3 case of Graham-Haggkvist

Proves unconditionally that every finite 6-regular simple graph decomposes into edge-disjoint
copies of any non-star tree with 3 edges (necessarily isomorphic to P_4):
1. Eulerian orientation of G giving in-degree = out-degree = 3 at every vertex.
2. Hall 1-factorization of the oriented edges into three edge-disjoint bijections
   sigma0, sigma1, sigma2 : V ≃ V.
3. Cycle-pairing lemma on each orbit of sigma0, choosing a pairing (L v, R v) of
   (sigma1 v, sigma2 v) at every vertex v so that R v ≠ L (sigma0 v); the paths
   (R v, v, sigma0 v, L (sigma0 v)) are simple P_4s partitioning E(G).
4. Isomorphism of every non-star tree on Fin 4 with the canonical 3-edge path P_4.

Splits the remaining non-bipartite non-star connected cases into:
- H1: m = 4 (8-regular connected non-bipartite graphs, non-star trees on Fin 5).
- H2: m >= 5 (2m-regular connected non-bipartite graphs, non-star trees on Fin (m + 1)).
-/

namespace OMA.R_graham_haggkvist_conjecture_R1_H2_R2

open scoped BigOperators
open OMA.S_graham_haggkvist_conjecture
open OMA.R_graham_haggkvist_conjecture_R1

/-- Non-bipartite non-star connected case for m = 4 (8-regular graphs, 4-edge non-star trees). -/
def H1 : Prop :=
  ∀ (T : SimpleGraph (Fin 5)), T.IsTree →
    (¬ ∃ c : Fin 5, ∀ x : Fin 5, x ≠ c → T.Adj c x) →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsEmpty (G.Coloring (Fin 2)) →
      (∀ v, (G.neighborSet v).ncard = 8) →
      HasTDecomposition T G

/-- Non-bipartite non-star connected case for m >= 5 (2m-regular graphs, m-edge non-star trees). -/
def H2 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → ∀ (T : SimpleGraph (Fin (m + 1))), T.IsTree →
    (¬ ∃ c : Fin (m + 1), ∀ x : Fin (m + 1), x ≠ c → T.Adj c x) →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsEmpty (G.Coloring (Fin 2)) →
      (∀ v, (G.neighborSet v).ncard = 2 * m) →
      HasTDecomposition T G

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/graham-haggkvist-conjecture.R1.lean#L32-L406 (via LTS Wiki)
private lemma exists_cycle_of_even_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v))
    (hne : G.edgeFinset.Nonempty) :
    ∃ (k : ℕ) (hk : 3 ≤ k) (c : Fin k → V),
      Function.Injective c ∧
      ∀ i : Fin k, G.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
  classical
  let P : ℕ → Prop := fun len =>
    ∃ L : List V, L.length = len ∧ L.Nodup ∧ L.IsChain G.Adj
  have hP2 : P 2 := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := (SimpleGraph.mem_edgeFinset).mp he
      have hne_uv : u ≠ v := G.ne_of_adj huv
      refine ⟨[u, v], rfl, ?_, ?_⟩
      · simp [hne_uv]
      · simp [huv]
  have hP_bdd : ∀ len, P len → len ≤ Fintype.card V := by
    rintro len ⟨L, rfl, hnd, _⟩
    simpa using hnd.length_le_card
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have hS_ne : S.Nonempty := by
    refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hP2⟩⟩
    have := hP_bdd 2 hP2
    omega
  let M := S.max' hS_ne
  have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
  have hPM : P M := (Finset.mem_filter.mp hM_mem).2
  have h2_le_M : 2 ≤ M := by
    have h2S : 2 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hP_bdd 2 hP2; omega), hP2⟩
    exact Finset.le_max' S 2 h2S
  have hM_max : ∀ len, P len → len ≤ M := by
    intro len hPlen
    have hlenS : len ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_bdd len hPlen)), hPlen⟩
    exact Finset.le_max' S len hlenS
  rcases hPM with ⟨L, hLlen, hLnd, hLch⟩
  match hL : L with
  | [] => simp at hLlen; omega
  | [x] => simp at hLlen; omega
  | x :: y :: rest =>
    subst hL
    have hxy : G.Adj x y := by
      cases hLch with
      | cons_cons h _ => exact h
    have hy_mem : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hxy
    have hdeg_pos : 0 < G.degree x := Finset.card_pos.mpr ⟨y, hy_mem⟩
    have hdeg_ge2 : 2 ≤ G.degree x := by
      rcases heven x with ⟨t, ht⟩
      omega
    have hex_z : ∃ z ∈ G.neighborFinset x, z ≠ y := by
      have hcard : 1 < (G.neighborFinset x).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        omega
      rcases Finset.exists_mem_ne hcard y with ⟨z, hz, hzy⟩
      exact ⟨z, hz, hzy⟩
    rcases hex_z with ⟨z, hz_nb, hzy⟩
    have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hz_nb
    have hzx : G.Adj z x := G.symm.symm _ _ hxz
    have hz_mem_L : z ∈ x :: y :: rest := by
      by_contra hz_not
      have hL'nd : (z :: x :: y :: rest).Nodup := List.nodup_cons.mpr ⟨hz_not, hLnd⟩
      have hL'ch : (z :: x :: y :: rest).IsChain G.Adj := List.IsChain.cons_cons hzx hLch
      have hP' : P (M + 1) := ⟨z :: x :: y :: rest, by simp [hLlen], hL'nd, hL'ch⟩
      have := hM_max (M + 1) hP'
      omega
    have hzx_ne : z ≠ x := G.ne_of_adj hzx
    have hz_idx_lt : (x :: y :: rest).idxOf z < (x :: y :: rest).length :=
      List.idxOf_lt_length_of_mem hz_mem_L
    set idx := (x :: y :: rest).idxOf z with hidx_def
    have hidx_get : (x :: y :: rest)[idx]'hz_idx_lt = z := List.getElem_idxOf hz_idx_lt
    have hidx_ne0 : idx ≠ 0 := by
      intro h0
      have : (x :: y :: rest)[0] = z := by simpa [h0] using hidx_get
      exact hzx_ne this.symm
    have hidx_ne1 : idx ≠ 1 := by
      intro h1
      have : (x :: y :: rest)[1] = z := by simpa [h1] using hidx_get
      exact hzy this.symm
    let k := idx + 1
    have hk3 : 3 ≤ k := by omega
    have hk_le : k ≤ (x :: y :: rest).length := by omega
    refine ⟨k, hk3, fun i => (x :: y :: rest)[i.1]'(by omega), ?_, ?_⟩
    · intro i j hij
      have hnodup_get := List.nodup_iff_injective_getElem.mp hLnd
      have hij' : (x :: y :: rest)[(⟨i.1, by omega⟩ : Fin (x :: y :: rest).length).1] =
          (x :: y :: rest)[(⟨j.1, by omega⟩ : Fin (x :: y :: rest).length).1] := hij
      have := hnodup_get hij'
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · intro i
      dsimp only
      by_cases hlast : i.1 + 1 = k
      · have hi_eq : i.1 = idx := by omega
        have hmod : (i.1 + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        have hleft : (x :: y :: rest)[i.1]'(by omega) = z := by
          simpa [hi_eq] using hidx_get
        have hright : (x :: y :: rest)[(i.1 + 1) % k]'(by omega) = x := by
          simp [hmod]
        rw [hleft, hright]
        exact hzx
      · have hlt_k : i.1 + 1 < k := by omega
        have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt hlt_k
        have hchain_get := List.isChain_iff_getElem.mp hLch
        have hres := hchain_get i.1 (by omega)
        simpa [hmod] using hres

private lemma exists_eulerian_orientation {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card ≤ m →
      (∀ v : V, Even (G.degree v)) →
      ∃ D : Finset (V × V),
        (∀ u v, G.Adj u v ↔ ((u, v) ∈ D ∨ (v, u) ∈ D)) ∧
        (∀ u v, ¬ ((u, v) ∈ D ∧ (v, u) ∈ D)) ∧
        (∀ v, (Finset.univ.filter (fun w => (v, w) ∈ D)).card =
              (Finset.univ.filter (fun w => (w, v) ∈ D)).card) := by
  intro m
  induction m with
  | zero =>
    intro G _ hcard _
    have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨∅, ?_, ?_, ?_⟩
    · intro u v
      simp only [Finset.notMem_empty, or_self, iff_false]
      intro hadj
      have : s(u, v) ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hadj
      rw [hempty] at this
      exact Finset.notMem_empty _ this
    · intro u v; simp
    · intro v; simp
  | succ m ih =>
    intro G _ hcard heven
    by_cases hempty : G.edgeFinset = ∅
    · refine ⟨∅, ?_, ?_, ?_⟩
      · intro u v
        simp only [Finset.notMem_empty, or_self, iff_false]
        intro hadj
        have : s(u, v) ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hadj
        rw [hempty] at this
        exact Finset.notMem_empty _ this
      · intro u v; simp
      · intro v; simp
    · have hne : G.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      rcases exists_cycle_of_even_deg G heven hne with ⟨k, hk3, c, hc_inj, hc_adj⟩
      let next : Fin k → Fin k := fun i => ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      let prev : Fin k → Fin k := fun i => ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      have hnext_prev : ∀ i : Fin k, next (prev i) = i := by
        intro i
        apply Fin.ext
        dsimp [next, prev]
        have hi := i.2
        by_cases h0 : i.1 = 0
        · have hsub : (0 + k - 1) % k = k - 1 := by
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h0, hsub, Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have h1 : (i.1 + k - 1) % k = i.1 - 1 := by
            have : i.1 + k - 1 = (i.1 - 1) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
      have hprev_next : ∀ i : Fin k, prev (next i) = i := by
        intro i
        apply Fin.ext
        dsimp [next, prev]
        have hi := i.2
        by_cases hlast : i.1 + 1 = k
        · have hmod0 : (i.1 + 1) % k = 0 := by rw [hlast, Nat.mod_self]
          rw [hmod0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hmod1 : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod1]
          have : i.1 + 1 + k - 1 = i.1 + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hnext_next_ne : ∀ i : Fin k, next (next i) ≠ i := by
        intro i h
        have hv : ((i.1 + 1) % k + 1) % k = i.1 := congrArg Fin.val h
        have hi := i.2
        have hmod2 : ((i.1 + 1) % k + 1) % k = (i.1 + 2) % k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod2] at hv
        by_cases h1 : i.1 + 2 < k
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · have : (i.1 + 2) % k = i.1 + 2 - k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [this] at hv; omega
      let EC : Finset (V × V) := Finset.univ.image (fun i : Fin k => (c i, c (next i)))
      let ECsym : Set (Sym2 V) := {e | ∃ i : Fin k, e = s(c i, c (next i))}
      let G' : SimpleGraph V := G.deleteEdges ECsym
      classical
      have hEC_mem : ∀ u v, (u, v) ∈ EC ↔ ∃ i : Fin k, u = c i ∧ v = c (next i) := by
        intro u v
        simp only [EC, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨i, h1, h2⟩; exact ⟨i, h1.symm, h2.symm⟩
        · rintro ⟨i, h1, h2⟩; exact ⟨i, h1.symm, h2.symm⟩
      have hEC_no_rev : ∀ u v, ¬ ((u, v) ∈ EC ∧ (v, u) ∈ EC) := by
        rintro u v ⟨huv, hvu⟩
        rcases (hEC_mem u v).mp huv with ⟨i, rfl, rfl⟩
        rcases (hEC_mem _ _).mp hvu with ⟨j, hj1, hj2⟩
        have h1 : next i = j := hc_inj hj1
        have h2 : i = next j := hc_inj hj2
        rw [← h1] at h2
        exact hnext_next_ne i h2.symm
      have hEC_sub_G : ∀ u v, (u, v) ∈ EC → G.Adj u v := by
        intro u v h
        rcases (hEC_mem u v).mp h with ⟨i, rfl, rfl⟩
        exact hc_adj i
      have hG'_adj : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ (u, v) ∉ EC ∧ (v, u) ∉ EC := by
        intro u v
        simp only [G', SimpleGraph.deleteEdges_adj, ECsym, Set.mem_ofPred_eq, not_exists]
        constructor
        · rintro ⟨hadj, hnot⟩
          refine ⟨hadj, ?_, ?_⟩
          · intro hmem
            rcases (hEC_mem u v).mp hmem with ⟨i, rfl, rfl⟩
            exact hnot i rfl
          · intro hmem
            rcases (hEC_mem v u).mp hmem with ⟨i, rfl, rfl⟩
            exact hnot i (Sym2.eq_swap)
        · rintro ⟨hadj, h1, h2⟩
          refine ⟨hadj, ?_⟩
          intro i heq
          rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact h1 ((hEC_mem u v).mpr ⟨i, hu, hv⟩)
          · exact h2 ((hEC_mem v u).mpr ⟨i, hv, hu⟩)
      have hG'_card_lt : G'.edgeFinset.card < G.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le ECsym) he
        · intro heq
          let i0 : Fin k := ⟨0, by omega⟩
          have hmem : s(c i0, c (next i0)) ∈ G.edgeFinset :=
            (SimpleGraph.mem_edgeFinset).mpr (hc_adj i0)
          rw [← heq, SimpleGraph.mem_edgeFinset] at hmem
          exact ((hG'_adj _ _).mp hmem).2.1 ((hEC_mem _ _).mpr ⟨i0, rfl, rfl⟩)
      have hEC_deg_out : ∀ v : V,
          (Finset.univ.filter (fun w => (v, w) ∈ EC)).card = if ∃ i, c i = v then 1 else 0 := by
        intro v
        by_cases hv : ∃ i, c i = v
        · rcases hv with ⟨i, rfl⟩
          rw [if_pos ⟨i, rfl⟩]
          have hset : Finset.univ.filter (fun w => (c i, w) ∈ EC) = {c (next i)} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hEC_mem]
            constructor
            · rintro ⟨j, hj1, rfl⟩
              rw [hc_inj hj1]
            · rintro rfl; exact ⟨i, rfl, rfl⟩
          rw [hset, Finset.card_singleton]
        · rw [if_neg hv]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ hmem
          rcases (hEC_mem v w).mp hmem with ⟨i, hi, _⟩
          exact hv ⟨i, hi.symm⟩
      have hEC_deg_in : ∀ v : V,
          (Finset.univ.filter (fun w => (w, v) ∈ EC)).card = if ∃ i, c i = v then 1 else 0 := by
        intro v
        by_cases hv : ∃ i, c i = v
        · rcases hv with ⟨i, rfl⟩
          rw [if_pos ⟨i, rfl⟩]
          have hset : Finset.univ.filter (fun w => (w, c i) ∈ EC) = {c (prev i)} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hEC_mem]
            constructor
            · rintro ⟨j, rfl, hj2⟩
              have : next j = i := (hc_inj hj2).symm
              rw [← hprev_next j, this]
            · rintro rfl; exact ⟨prev i, rfl, by rw [hnext_prev]⟩
          rw [hset, Finset.card_singleton]
        · rw [if_neg hv]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ hmem
          rcases (hEC_mem w v).mp hmem with ⟨i, _, hi⟩
          exact hv ⟨next i, hi.symm⟩
      have hG'_even : ∀ v : V, Even (G'.degree v) := by
        intro v
        have hpart : G.neighborFinset v =
            G'.neighborFinset v ∪
              (Finset.univ.filter (fun w => (v, w) ∈ EC)) ∪
              (Finset.univ.filter (fun w => (w, v) ∈ EC)) := by
          ext w
          simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
            Finset.mem_univ, true_and, hG'_adj]
          constructor
          · intro hadj
            by_cases h1 : (v, w) ∈ EC
            · exact Or.inl (Or.inr h1)
            · by_cases h2 : (w, v) ∈ EC
              · exact Or.inr h2
              · exact Or.inl (Or.inl ⟨hadj, h1, h2⟩)
          · rintro ((⟨hadj, _, _⟩ | h1) | h2)
            · exact hadj
            · exact hEC_sub_G v w h1
            · exact G.symm.symm _ _ (hEC_sub_G w v h2)
        have hdisj1 : Disjoint (G'.neighborFinset v) (Finset.univ.filter (fun w => (v, w) ∈ EC)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact ((hG'_adj v w).mp ((SimpleGraph.mem_neighborFinset G' v w).mp hw1)).2.1
            (Finset.mem_filter.mp hw2).2
        have hdisj2 : Disjoint (G'.neighborFinset v ∪ Finset.univ.filter (fun w => (v, w) ∈ EC))
            (Finset.univ.filter (fun w => (w, v) ∈ EC)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have h2 : (w, v) ∈ EC := (Finset.mem_filter.mp hw2).2
          rcases Finset.mem_union.mp hw1 with h1 | h1
          · exact ((hG'_adj v w).mp ((SimpleGraph.mem_neighborFinset G' v w).mp h1)).2.2 h2
          · exact hEC_no_rev v w ⟨(Finset.mem_filter.mp h1).2, h2⟩
        have hdeg_eq : G.degree v = G'.degree v +
            (Finset.univ.filter (fun w => (v, w) ∈ EC)).card +
            (Finset.univ.filter (fun w => (w, v) ∈ EC)).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
            hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
        rw [hEC_deg_out v, hEC_deg_in v] at hdeg_eq
        rcases heven v with ⟨t, ht⟩
        by_cases hv : ∃ i, c i = v
        · rw [if_pos hv] at hdeg_eq
          refine ⟨t - 1, ?_⟩
          omega
        · rw [if_neg hv] at hdeg_eq
          refine ⟨t, ?_⟩
          omega
      rcases ih G' (by omega) hG'_even with ⟨D', hD'_adj, hD'_asym, hD'_bal⟩
      have hdisj_D : Disjoint D' EC := by
        rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        have hga : G'.Adj u v := (hD'_adj u v).mpr (Or.inl h1)
        exact ((hG'_adj u v).mp hga).2.1 h2
      refine ⟨D' ∪ EC, ?_, ?_, ?_⟩
      · intro u v
        simp only [Finset.mem_union]
        constructor
        · intro hadj
          by_cases h1 : (u, v) ∈ EC
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : (v, u) ∈ EC
            · exact Or.inr (Or.inr h2)
            · rcases (hD'_adj u v).mp ((hG'_adj u v).mpr ⟨hadj, h1, h2⟩) with hd | hd
              · exact Or.inl (Or.inl hd)
              · exact Or.inr (Or.inl hd)
        · rintro ((h | h) | (h | h))
          · exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inl h))).1
          · exact hEC_sub_G u v h
          · exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inr h))).1
          · exact G.symm.symm _ _ (hEC_sub_G v u h)
      · rintro u v ⟨h1, h2⟩
        rcases Finset.mem_union.mp h1 with hd1 | he1 <;> rcases Finset.mem_union.mp h2 with hd2 | he2
        · exact hD'_asym u v ⟨hd1, hd2⟩
        · exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inl hd1))).2.2 he2
        · exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inr hd2))).2.1 he1
        · exact hEC_no_rev u v ⟨he1, he2⟩
      · intro v
        have hout : Finset.univ.filter (fun w => (v, w) ∈ D' ∪ EC) =
            Finset.univ.filter (fun w => (v, w) ∈ D') ∪ Finset.univ.filter (fun w => (v, w) ∈ EC) := by
          ext w; simp
        have hin : Finset.univ.filter (fun w => (w, v) ∈ D' ∪ EC) =
            Finset.univ.filter (fun w => (w, v) ∈ D') ∪ Finset.univ.filter (fun w => (w, v) ∈ EC) := by
          ext w; simp
        have hdo : Disjoint (Finset.univ.filter (fun w => (v, w) ∈ D'))
            (Finset.univ.filter (fun w => (v, w) ∈ EC)) := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          exact Finset.disjoint_left.mp hdisj_D (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hdi : Disjoint (Finset.univ.filter (fun w => (w, v) ∈ D'))
            (Finset.univ.filter (fun w => (w, v) ∈ EC)) := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          exact Finset.disjoint_left.mp hdisj_D (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        rw [hout, hin, Finset.card_union_of_disjoint hdo, Finset.card_union_of_disjoint hdi,
          hD'_bal v, hEC_deg_out v, hEC_deg_in v]

/-! ### Part 2: Unconditional star decomposition for all `m` (and hence all `m ≤ 2`) -/

/-! ### Part 2: Regular Eulerian orientation and Hall 1-factorization -/

private lemma eulerian_regular_orientation {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hreg : ∀ v : V, G.degree v = 2 * k) :
    ∃ D : Finset (V × V),
      (∀ u v, G.Adj u v ↔ ((u, v) ∈ D ∨ (v, u) ∈ D)) ∧
      (∀ u v, ¬ ((u, v) ∈ D ∧ (v, u) ∈ D)) ∧
      (∀ v, (Finset.univ.filter (fun w => (v, w) ∈ D)).card = k) ∧
      (∀ v, (Finset.univ.filter (fun w => (w, v) ∈ D)).card = k) := by
  have heven : ∀ v : V, Even (G.degree v) := fun v => ⟨k, by rw [hreg v]; omega⟩
  obtain ⟨D, hadj, hasym, hbal⟩ := exists_eulerian_orientation G.edgeFinset.card G le_rfl heven
  refine ⟨D, hadj, hasym, ?_, ?_⟩
  · intro v
    have hpart : G.neighborFinset v =
        Finset.univ.filter (fun w => (v, w) ∈ D) ∪ Finset.univ.filter (fun w => (w, v) ∈ D) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact hadj v w
    have hdisj : Disjoint (Finset.univ.filter (fun w => (v, w) ∈ D))
        (Finset.univ.filter (fun w => (w, v) ∈ D)) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hasym v w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hcard : G.degree v =
        (Finset.univ.filter (fun w => (v, w) ∈ D)).card +
        (Finset.univ.filter (fun w => (w, v) ∈ D)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj]
    have hbv := hbal v
    rw [hreg v] at hcard
    omega
  · intro v
    have hpart : G.neighborFinset v =
        Finset.univ.filter (fun w => (v, w) ∈ D) ∪ Finset.univ.filter (fun w => (w, v) ∈ D) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact hadj v w
    have hdisj : Disjoint (Finset.univ.filter (fun w => (v, w) ∈ D))
        (Finset.univ.filter (fun w => (w, v) ∈ D)) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hasym v w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hcard : G.degree v =
        (Finset.univ.filter (fun w => (v, w) ∈ D)).card +
        (Finset.univ.filter (fun w => (w, v) ∈ D)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj]
    have hbv := hbal v
    rw [hreg v] at hcard
    omega

private lemma exists_matching_of_regular_digraph {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (k : ℕ) (hk : 0 < k)
    (hout : ∀ v, (Finset.univ.filter (fun w => (v, w) ∈ D)).card = k)
    (hin : ∀ w, (Finset.univ.filter (fun v => (v, w) ∈ D)).card = k) :
    ∃ σ : V ≃ V, ∀ v : V, (v, σ v) ∈ D := by
  let t : V → Finset V := fun v => Finset.univ.filter (fun w => (v, w) ∈ D)
  have hhall : ∀ s : Finset V, s.card ≤ (s.biUnion t).card := by
    intro s
    let T := s.biUnion t
    have h1 : ∑ v ∈ s, (t v).card = s.card * k := by
      rw [Finset.sum_congr rfl (fun v _ => hout v), Finset.sum_const, smul_eq_mul]
    have h2 : ∑ v ∈ s, (t v).card = ∑ w ∈ T, (s.filter (fun v => (v, w) ∈ D)).card := by
      trans ∑ v ∈ s, ∑ w ∈ T, if (v, w) ∈ D then 1 else 0
      · apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext w
        simp only [Finset.mem_filter, T, Finset.mem_biUnion, t, Finset.mem_univ, true_and]
        exact ⟨fun hw => ⟨⟨v, hv, hw⟩, hw⟩, fun hw => hw.2⟩
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.sum_boole, Nat.cast_id]
    have h3 : ∑ w ∈ T, (s.filter (fun v => (v, w) ∈ D)).card ≤ T.card * k := by
      calc ∑ w ∈ T, (s.filter (fun v => (v, w) ∈ D)).card
          ≤ ∑ w ∈ T, (Finset.univ.filter (fun v => (v, w) ∈ D)).card := by
            apply Finset.sum_le_sum
            intro w _
            exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
        _ = ∑ _w ∈ T, k := Finset.sum_congr rfl (fun w _ => hin w)
        _ = T.card * k := by rw [Finset.sum_const, smul_eq_mul]
    have hmul : s.card * k ≤ T.card * k := by omega
    exact Nat.le_of_mul_le_mul_right hmul hk
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun v => ?_⟩
  exact (Finset.mem_filter.mp (hf_mem v)).2

private lemma one_factorization {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (k : ℕ) (D : Finset (V × V)),
      (∀ v, (Finset.univ.filter (fun w => (v, w) ∈ D)).card = k) →
      (∀ w, (Finset.univ.filter (fun v => (v, w) ∈ D)).card = k) →
      ∃ σ : Fin k → (V ≃ V),
        (∀ i v, (v, σ i v) ∈ D) ∧
        (∀ i j v, σ i v = σ j v → i = j) ∧
        (∀ u v, (u, v) ∈ D → ∃ i : Fin k, σ i u = v) := by
  intro k
  induction k with
  | zero =>
    intro D hout _
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun u v huv => ?_⟩
    have h0 := hout u
    have hmem : v ∈ Finset.univ.filter (fun w => (u, w) ∈ D) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩
    have hpos : 0 < (Finset.univ.filter (fun w => (u, w) ∈ D)).card := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  | succ k ih =>
    intro D hout hin
    obtain ⟨σ₀, hσ₀⟩ := exists_matching_of_regular_digraph D (k + 1) (Nat.succ_pos k) hout hin
    let E₀ : Finset (V × V) := Finset.univ.image (fun v => (v, σ₀ v))
    let D' : Finset (V × V) := D \ E₀
    have hmem_E₀ : ∀ u v, (u, v) ∈ E₀ ↔ v = σ₀ u := by
      intro u v
      simp only [E₀, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨x, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨u, rfl, rfl⟩
    have hout' : ∀ v, (Finset.univ.filter (fun w => (v, w) ∈ D')).card = k := by
      intro v
      have hsub : Finset.univ.filter (fun w => (v, w) ∈ D') =
          (Finset.univ.filter (fun w => (v, w) ∈ D)).erase (σ₀ v) := by
        ext w
        simp only [D', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          hmem_E₀, Finset.mem_erase]
        tauto
      have hmem_out : σ₀ v ∈ Finset.univ.filter (fun w => (v, w) ∈ D) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (σ₀ v), hσ₀ v⟩
      rw [hsub, Finset.card_erase_of_mem hmem_out, hout v]
      omega
    have hin' : ∀ w, (Finset.univ.filter (fun v => (v, w) ∈ D')).card = k := by
      intro w
      have hsub : Finset.univ.filter (fun v => (v, w) ∈ D') =
          (Finset.univ.filter (fun v => (v, w) ∈ D)).erase (σ₀.symm w) := by
        ext v
        simp only [D', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          hmem_E₀, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun hv => h2 (by rw [hv, Equiv.apply_symm_apply]), h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h2, fun hw => h1 (by rw [hw, Equiv.symm_apply_apply])⟩
      have hmem_symm : σ₀.symm w ∈ Finset.univ.filter (fun v => (v, w) ∈ D) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa using hσ₀ (σ₀.symm w)⟩
      rw [hsub, Finset.card_erase_of_mem hmem_symm, hin w]
      omega
    obtain ⟨σ', hσ'_mem, hσ'_inj, hσ'_cov⟩ := ih D' hout' hin'
    refine ⟨Fin.cons σ₀ σ', ?_, ?_, ?_⟩
    · intro i v
      refine Fin.cases (hσ₀ v) (fun j => ?_) i
      exact (Finset.mem_sdiff.mp (hσ'_mem j v)).1
    · intro i j v
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        intro hij <;> simp only [Fin.cons_zero, Fin.cons_succ] at hij
      · rfl
      · exfalso
        have hnot := (Finset.mem_sdiff.mp (hσ'_mem j' v)).2
        rw [hmem_E₀] at hnot
        exact hnot hij.symm
      · exfalso
        have hnot := (Finset.mem_sdiff.mp (hσ'_mem i' v)).2
        rw [hmem_E₀] at hnot
        exact hnot hij
      · exact congrArg Fin.succ (hσ'_inj i' j' v hij)
    · intro u v huv
      by_cases heq : v = σ₀ u
      · exact ⟨0, heq.symm⟩
      · have huv' : (u, v) ∈ D' := Finset.mem_sdiff.mpr ⟨huv, by rw [hmem_E₀]; exact heq⟩
        obtain ⟨j, hj⟩ := hσ'_cov u v huv'
        exact ⟨j.succ, hj⟩

/-! ### Part 3: Cycle-pairing lemma avoiding closed triangles -/

private def greedyFlip {V : Type} [DecidableEq V] (k : ℕ) (hk : 0 < k)
    (c' : Fin k → V) (a b : V → V) (x : V) : ℕ → Bool
  | 0 => decide (b (c' ⟨0, hk⟩) = x)
  | t + 1 =>
    let ft := greedyFlip k hk c' a b x t
    let prevR := if ft = true then a (c' ⟨t % k, Nat.mod_lt _ hk⟩) else b (c' ⟨t % k, Nat.mod_lt _ hk⟩)
    decide (a (c' ⟨(t + 1) % k, Nat.mod_lt _ hk⟩) = prevR)

private lemma cycle_orbit_pairing {V : Type} [DecidableEq V]
    (k : ℕ) (hk : 0 < k) (c : Fin k → V) (a b : V → V) (hab : ∀ v, a v ≠ b v) :
    ∃ flip : Fin k → Bool, ∀ i : Fin k,
      (if flip i then a (c i) else b (c i)) ≠
      (if flip ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩
        then b (c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩)
        else a (c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩)) := by
  let pair : Fin k → Finset V := fun i => {a (c i), b (c i)}
  let i0 : Fin k := ⟨0, hk⟩
  by_cases hall : ∀ i : Fin k, pair i = pair i0
  · refine ⟨fun i => decide (b (c i) = a (c i0)), fun i => ?_⟩
    let j : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩
    have hi_pair : ({a (c i), b (c i)} : Finset V) = {a (c i0), b (c i0)} := hall i
    have hj_pair : ({a (c j), b (c j)} : Finset V) = {a (c i0), b (c i0)} := hall j
    have hR : (if decide (b (c i) = a (c i0)) then a (c i) else b (c i)) = b (c i0) := by
      have hbi : b (c i) ∈ ({a (c i0), b (c i0)} : Finset V) := by
        rw [← hi_pair]; simp
      have hai : a (c i) ∈ ({a (c i0), b (c i0)} : Finset V) := by
        rw [← hi_pair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbi hai
      by_cases h : b (c i) = a (c i0)
      · rw [if_pos (decide_eq_true h)]
        rcases hai with ha1 | ha2
        · exact absurd (ha1.trans h.symm) (hab (c i))
        · exact ha2
      · rw [if_neg (by simp [h])]
        rcases hbi with hb1 | hb2
        · exact absurd hb1 h
        · exact hb2
    have hL : (if decide (b (c j) = a (c i0)) then b (c j) else a (c j)) = a (c i0) := by
      have hbj : b (c j) ∈ ({a (c i0), b (c i0)} : Finset V) := by
        rw [← hj_pair]; simp
      have haj : a (c j) ∈ ({a (c i0), b (c i0)} : Finset V) := by
        rw [← hj_pair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbj haj
      by_cases h : b (c j) = a (c i0)
      · rw [if_pos (decide_eq_true h)]; exact h
      · rw [if_neg (by simp [h])]
        rcases haj with ha1 | ha2
        · exact ha1
        · rcases hbj with hb1 | hb2
          · exact absurd hb1 h
          · exact absurd (ha2.trans hb2.symm) (hab (c j))
    dsimp only [j] at hL
    rw [hR, hL]
    exact (hab (c i0)).symm
  · push Not at hall
    have hex_nat : ∃ m : ℕ, ∃ hm : m < k, pair ⟨m, hm⟩ ≠ pair i0 := by
      obtain ⟨i, hi⟩ := hall
      exact ⟨i.1, i.2, hi⟩
    classical
    let s := Nat.find hex_nat
    have hs_spec := Nat.find_spec hex_nat
    have hs_lt : s < k := hs_spec.1
    have hs_ne : pair ⟨s, hs_lt⟩ ≠ pair i0 := hs_spec.2
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      apply hs_ne
      congr 1; exact Fin.ext hs0
    have hprev_eq : pair ⟨s - 1, by omega⟩ = pair i0 := by
      by_contra hne
      exact Nat.find_min hex_nat (by omega : s - 1 < s) ⟨by omega, hne⟩
    let c' : Fin k → V := fun t => c ⟨(t.1 + s) % k, Nat.mod_lt _ hk⟩
    have hpair_ne : ({a (c' ⟨0, hk⟩), b (c' ⟨0, hk⟩)} : Finset V) ≠
        {a (c' ⟨k - 1, by omega⟩), b (c' ⟨k - 1, by omega⟩)} := by
      have h0 : (⟨(0 + s) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨s, hs_lt⟩ := by
        apply Fin.ext; dsimp; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hs_lt
      have hk1 : (⟨(k - 1 + s) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨s - 1, by omega⟩ := by
        apply Fin.ext; dsimp
        have : k - 1 + s = k + (s - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      show pair ⟨(0 + s) % k, Nat.mod_lt _ hk⟩ ≠ pair ⟨(k - 1 + s) % k, Nat.mod_lt _ hk⟩
      rw [h0, hk1, hprev_eq]
      exact hs_ne
    have hcard0 : ({a (c' ⟨0, hk⟩), b (c' ⟨0, hk⟩)} : Finset V).card = 2 :=
      Finset.card_pair (hab (c' ⟨0, hk⟩))
    have hcard_last : ({a (c' ⟨k - 1, by omega⟩), b (c' ⟨k - 1, by omega⟩)} : Finset V).card = 2 :=
      Finset.card_pair (hab (c' ⟨k - 1, by omega⟩))
    have hex_x : ∃ x ∈ ({a (c' ⟨0, hk⟩), b (c' ⟨0, hk⟩)} : Finset V),
        x ∉ ({a (c' ⟨k - 1, by omega⟩), b (c' ⟨k - 1, by omega⟩)} : Finset V) := by
      by_contra hsub
      push Not at hsub
      have hle : ({a (c' ⟨0, hk⟩), b (c' ⟨0, hk⟩)} : Finset V) ⊆
          {a (c' ⟨k - 1, by omega⟩), b (c' ⟨k - 1, by omega⟩)} := fun x hx => hsub x hx
      exact hpair_ne (Finset.eq_of_subset_of_card_le hle (by omega))
    obtain ⟨x, hx0, hxlast⟩ := hex_x
    let f : ℕ → Bool := greedyFlip k hk c' a b x
    have hf0 : (if f 0 = true then b (c' ⟨0, hk⟩) else a (c' ⟨0, hk⟩)) = x := by
      have h0 : f 0 = decide (b (c' ⟨0, hk⟩) = x) := rfl
      rw [h0]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
      by_cases hb : b (c' ⟨0, hk⟩) = x
      · rw [if_pos (decide_eq_true hb)]; exact hb
      · rw [if_neg (by simp [hb])]
        rcases hx0 with ha | hb'
        · exact ha.symm
        · exact absurd hb'.symm hb
    have hf_step : ∀ (t : ℕ) (ht : t + 1 < k),
        (if f t = true then a (c' ⟨t, by omega⟩) else b (c' ⟨t, by omega⟩)) ≠
        (if f (t + 1) = true then b (c' ⟨t + 1, ht⟩) else a (c' ⟨t + 1, ht⟩)) := by
      intro t ht
      have hmod1 : (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨t, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hmod2 : (⟨(t + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨t + 1, ht⟩ :=
        Fin.ext (Nat.mod_eq_of_lt ht)
      set prevR := if f t = true then a (c' ⟨t, by omega⟩) else b (c' ⟨t, by omega⟩)
      have hft1 : f (t + 1) = decide (a (c' ⟨t + 1, ht⟩) = prevR) := by
        have hs : f (t + 1) = decide (a (c' ⟨(t + 1) % k, Nat.mod_lt _ hk⟩) =
            if f t = true then a (c' ⟨t % k, Nat.mod_lt _ hk⟩) else b (c' ⟨t % k, Nat.mod_lt _ hk⟩)) := rfl
        rw [hs, hmod1, hmod2]
      rw [hft1]
      by_cases ha : a (c' ⟨t + 1, ht⟩) = prevR
      · rw [if_pos (decide_eq_true ha), ← ha]
        exact hab (c' ⟨t + 1, ht⟩)
      · rw [if_neg (by simp [ha])]
        exact Ne.symm ha
    have hf_close :
        (if f (k - 1) = true then a (c' ⟨k - 1, by omega⟩) else b (c' ⟨k - 1, by omega⟩)) ≠
        (if f 0 = true then b (c' ⟨0, hk⟩) else a (c' ⟨0, hk⟩)) := by
      rw [hf0]
      intro heq
      apply hxlast
      rw [← heq]
      cases f (k - 1) <;> simp
    refine ⟨fun i => f ((i.1 + k - s) % k), fun i => ?_⟩
    let t := (i.1 + k - s) % k
    have ht_lt : t < k := Nat.mod_lt _ hk
    have hci : c' ⟨t, ht_lt⟩ = c i := by
      dsimp only [c']
      congr 1
      apply Fin.ext
      dsimp only [t]
      have h1 : ((i.1 + k - s) % k + s) % k = (i.1 + k - s + s) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : i.1 + k - s + s = i.1 + k := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hnext_idx : (((i.1 + 1) % k + k - s) % k) = (t + 1) % k := by
      dsimp only [t]
      have h1 : (i.1 + 1) % k + k - s = (i.1 + 1) % k + (k - s) := by omega
      have h2 : i.1 + k - s = i.1 + (k - s) := by omega
      rw [h1, h2]
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    let j : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩
    have hcj : c' ⟨(t + 1) % k, Nat.mod_lt _ hk⟩ = c j := by
      dsimp only [c', j]
      congr 1
      apply Fin.ext
      dsimp only
      rw [← hnext_idx]
      have h1 : (((i.1 + 1) % k + k - s) % k + s) % k = ((i.1 + 1) % k + k - s + s) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : (i.1 + 1) % k + k - s + s = (i.1 + 1) % k + k := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_mod]
    change (if f t = true then a (c i) else b (c i)) ≠
      (if f (((i.1 + 1) % k + k - s) % k) = true then b (c j) else a (c j))
    rw [hnext_idx, ← hci, ← hcj]
    by_cases hlast : t + 1 = k
    · have ht_eq : t = k - 1 := by omega
      have hmod0 : (t + 1) % k = 0 := by rw [hlast, Nat.mod_self]
      have hfin0 : (⟨(t + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext hmod0
      have hfin1 : (⟨t, ht_lt⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext ht_eq
      rw [hfin0, hfin1, hmod0, ht_eq]
      exact hf_close
    · have hlt : t + 1 < k := by omega
      have hmod : (t + 1) % k = t + 1 := Nat.mod_eq_of_lt hlt
      have hfin : (⟨(t + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨t + 1, hlt⟩ := Fin.ext hmod
      rw [hfin, hmod]
      exact hf_step t hlt

private lemma perm_cycle_pairing {V : Type} [Fintype V] [DecidableEq V]
    (σ₀ : V ≃ V) (a b : V → V) (hab : ∀ v, a v ≠ b v) :
    ∃ flip : V → Bool, ∀ v : V,
      (if flip v then a v else b v) ≠ (if flip (σ₀ v) then b (σ₀ v) else a (σ₀ v)) := by
  have hmain : ∀ (n : ℕ) (S : Finset V), S.card ≤ n → (∀ v ∈ S, σ₀ v ∈ S) →
      ∃ flip : V → Bool, ∀ v ∈ S,
        (if flip v then a v else b v) ≠ (if flip (σ₀ v) then b (σ₀ v) else a (σ₀ v)) := by
    intro n
    induction n with
    | zero =>
      intro S hcard _
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      exact ⟨fun _ => false, fun v hv => by rw [hS] at hv; exact (Finset.notMem_empty v hv).elim⟩
    | succ n ih =>
      intro S hcard hinv
      rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · exact ⟨fun _ => false, fun v hv => (Finset.notMem_empty v hv).elim⟩
      · have hex_per : ∃ m : ℕ, 0 < m ∧ (σ₀^[m]) u = u := by
          let f : ℕ → V := fun m => (σ₀^[m]) u
          have hlt : Fintype.card V < (Finset.range (Fintype.card V + 1)).card := by simp
          obtain ⟨i, hi, j, hj, hij, heq⟩ :=
            Finset.exists_ne_map_eq_of_card_lt_of_maps_to
              (s := Finset.range (Fintype.card V + 1)) (t := Finset.univ)
              (f := f) (by simp) (fun _ _ => Finset.mem_univ _)
          rcases lt_or_gt_of_ne hij with hlt_ij | hlt_ji
          · refine ⟨j - i, by omega, ?_⟩
            have h1 : (σ₀^[i]) ((σ₀^[j - i]) u) = (σ₀^[i]) u := by
              rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
              exact heq.symm
            exact (σ₀.injective.iterate i) h1
          · refine ⟨i - j, by omega, ?_⟩
            have h1 : (σ₀^[j]) ((σ₀^[i - j]) u) = (σ₀^[j]) u := by
              rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
              exact heq
            exact (σ₀.injective.iterate j) h1
        classical
        let k := Nat.find hex_per
        have hk_spec := Nat.find_spec hex_per
        have hk_pos : 0 < k := hk_spec.1
        have hk_eq : (σ₀^[k]) u = u := hk_spec.2
        let c : Fin k → V := fun i => (σ₀^[i.1]) u
        have hc_inj : Function.Injective c := by
          intro i j hij
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt_ij | hlt_ji
          · have h1 : (σ₀^[i.1]) ((σ₀^[j.1 - i.1]) u) = (σ₀^[i.1]) u := by
              rw [← Function.iterate_add_apply, show i.1 + (j.1 - i.1) = j.1 by omega]
              exact hij.symm
            exact Nat.find_min hex_per (by omega : j.1 - i.1 < k)
              ⟨by omega, (σ₀.injective.iterate i.1) h1⟩
          · have h1 : (σ₀^[j.1]) ((σ₀^[i.1 - j.1]) u) = (σ₀^[j.1]) u := by
              rw [← Function.iterate_add_apply, show j.1 + (i.1 - j.1) = i.1 by omega]
              exact hij
            exact Nat.find_min hex_per (by omega : i.1 - j.1 < k)
              ⟨by omega, (σ₀.injective.iterate j.1) h1⟩
        have hc_step : ∀ i : Fin k, σ₀ (c i) = c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ := by
          intro i
          dsimp only [c]
          rw [← Function.iterate_succ_apply' σ₀ i.1 u]
          by_cases hlast : i.1 + 1 = k
          · rw [hlast, Nat.mod_self]
            show (σ₀^[i.1 + 1]) u = u
            rw [hlast]
            exact hk_eq
          · rw [Nat.mod_eq_of_lt (by omega)]
        let C : Finset V := Finset.univ.image c
        have hC_sub : C ⊆ S := by
          intro v hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          dsimp only [c]
          induction i.1 with
          | zero => exact hu
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            exact hinv _ ihm
        have hu_mem_C : u ∈ C := Finset.mem_image.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _, rfl⟩
        have hC_inv : ∀ v, v ∈ C ↔ σ₀ v ∈ C := by
          intro v
          constructor
          · intro hv
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
            rw [hc_step i]
            exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          · intro hv
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
            let j : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hk_pos⟩
            have hj : σ₀ (c j) = c i := by
              rw [hc_step j]
              congr 1; apply Fin.ext; dsimp only [j]
              have h1 : ((i.1 + k - 1) % k + 1) % k = (i.1 + k - 1 + 1) % k := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [h1, show i.1 + k - 1 + 1 = i.1 + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt i.2]
            have hvc : v = c j := σ₀.injective (hi.symm.trans hj.symm)
            rw [hvc]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        let S' := S \ C
        have hS'_inv : ∀ v ∈ S', σ₀ v ∈ S' := by
          intro v hv
          rw [Finset.mem_sdiff] at hv ⊢
          exact ⟨hinv v hv.1, fun h => hv.2 ((hC_inv v).mpr h)⟩
        have hS'_card : S'.card ≤ n := by
          have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨u, hu_mem_C⟩
          have hsd : S'.card = S.card - C.card := by
            dsimp only [S']
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub]
          omega
        obtain ⟨flip_rest, hrest⟩ := ih S' hS'_card hS'_inv
        obtain ⟨flip_C, hC_ok⟩ := cycle_orbit_pairing k hk_pos c a b hab
        let flip : V → Bool := fun v =>
          if hv : ∃ i : Fin k, c i = v then flip_C (Classical.choose hv) else flip_rest v
        have hflip_C : ∀ i : Fin k, flip (c i) = flip_C i := by
          intro i
          have hex : ∃ j : Fin k, c j = c i := ⟨i, rfl⟩
          simp only [flip, dif_pos hex]
          congr 1
          exact hc_inj (Classical.choose_spec hex)
        have hflip_notC : ∀ v, v ∉ C → flip v = flip_rest v := by
          intro v hv
          have hnex : ¬ ∃ i : Fin k, c i = v := by
            rintro ⟨i, rfl⟩
            exact hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          simp only [flip, dif_neg hnex]
        refine ⟨flip, fun v hv => ?_⟩
        by_cases hvC : v ∈ C
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
          rw [hc_step i, hflip_C i, hflip_C]
          exact hC_ok i
        · have hvS' : v ∈ S' := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
          have hσv_notC : σ₀ v ∉ C := fun h => hvC ((hC_inv v).mpr h)
          rw [hflip_notC v hvC, hflip_notC (σ₀ v) hσv_notC]
          exact hrest v hvS'
  obtain ⟨flip, hflip⟩ := hmain (Fintype.card V) Finset.univ (by simp) (fun _ _ => Finset.mem_univ _)
  exact ⟨flip, fun v => hflip v (Finset.mem_univ v)⟩

/-! ### Part 4: Every non-star tree on Fin 4 is isomorphic to P_4 -/

private def P4 : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
             (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
             (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨by intro i j h; tauto⟩
  loopless := ⟨by intro i h; fin_cases i <;> simp at h⟩

private lemma P4_edgeSet_iff (e : Sym2 (Fin 4)) :
    e ∈ P4.edgeSet ↔ e = s((0 : Fin 4), 1) ∨ e = s((1 : Fin 4), 2) ∨ e = s((2 : Fin 4), 3) := by
  induction e using Sym2.ind with
  | _ i j =>
    change P4.Adj i j ↔ _
    fin_cases i <;> fin_cases j <;> simp [P4]

private lemma non_star_tree_fin4_iso_P4 (T : SimpleGraph (Fin 4)) (hT : T.IsTree)
    (hns : ¬ ∃ c : Fin 4, ∀ x : Fin 4, x ≠ c → T.Adj c x) :
    Nonempty (T ≃g P4) := by
  classical
  have hcardE : T.edgeFinset.card = 3 := by
    have h := hT.card_edgeFinset
    simp only [Fintype.card_fin] at h
    omega
  have hsum : ∑ v : Fin 4, T.degree v = 6 := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hcardE]
  have hdeg_pos : ∀ v : Fin 4, 1 ≤ T.degree v := by
    intro v
    have hne : ∃ w : Fin 4, w ≠ v := by
      by_cases hv : v = 0
      · exact ⟨1, by subst hv; decide⟩
      · exact ⟨0, Ne.symm hv⟩
    obtain ⟨w, hw⟩ := hne
    obtain ⟨p⟩ := hT.connected.preconnected v w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ u _ huv _ =>
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset T v u).mpr huv⟩
  have hdeg_le2 : ∀ v : Fin 4, T.degree v ≤ 2 := by
    intro v
    by_contra hgt
    have hge3 : 3 ≤ T.degree v := by omega
    have hsub : T.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      rw [Finset.mem_erase]
      exact ⟨(T.ne_of_adj ((SimpleGraph.mem_neighborFinset T v w).mp hw)).symm, Finset.mem_univ w⟩
    have hcard_erase : (Finset.univ.erase v : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    have heq : T.neighborFinset v = Finset.univ.erase v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hcard_erase]; omega)
    apply hns
    refine ⟨v, fun x hx => ?_⟩
    have hx_mem : x ∈ T.neighborFinset v := by
      rw [heq, Finset.mem_erase]
      exact ⟨hx, Finset.mem_univ x⟩
    exact (SimpleGraph.mem_neighborFinset T v x).mp hx_mem
  have hclosed_contra : ∀ (A : Finset (Fin 4)), (∀ x ∈ A, ∀ y, T.Adj x y → y ∈ A) →
      A.Nonempty → A = Finset.univ := by
    intro A hcl ⟨a, ha⟩
    ext b
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨p⟩ := hT.connected.preconnected a b
    induction p with
    | nil => exact ha
    | @cons x y z hxy _ ih => exact ih (hcl x ha y hxy)
  have hex_deg1 : ∃ v : Fin 4, T.degree v = 1 := by
    by_contra hall
    push Not at hall
    have hge2 : ∀ v : Fin 4, T.degree v = 2 := fun v => by
      have := hdeg_pos v; have := hdeg_le2 v; have := hall v; omega
    have h8 : ∑ v : Fin 4, T.degree v = 8 := by
      rw [Finset.sum_congr rfl (fun v _ => hge2 v)]
      decide
    omega
  obtain ⟨v0, hv0_deg⟩ := hex_deg1
  have hv0_card : (T.neighborFinset v0).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hv0_deg
  obtain ⟨v1, hv0_nb⟩ := Finset.card_eq_one.mp hv0_card
  have h01 : T.Adj v0 v1 := (SimpleGraph.mem_neighborFinset T v0 v1).mp (by rw [hv0_nb]; simp)
  have hv0_adj : ∀ y, T.Adj v0 y ↔ y = v1 := fun y => by
    rw [← SimpleGraph.mem_neighborFinset, hv0_nb, Finset.mem_singleton]
  have h01_ne : v0 ≠ v1 := T.ne_of_adj h01
  have hv1_deg : T.degree v1 = 2 := by
    have h1 := hdeg_pos v1
    have h2 := hdeg_le2 v1
    by_contra hne
    have hdeg1 : T.degree v1 = 1 := by omega
    have hv1_nb : T.neighborFinset v1 = {v0} := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        have h1w : T.Adj v1 w := (SimpleGraph.mem_neighborFinset T v1 w).mp hw
        have hmem0 : v0 ∈ T.neighborFinset v1 := (SimpleGraph.mem_neighborFinset T v1 v0).mpr h01.symm
        have hcard1 : (T.neighborFinset v1).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg1
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        rw [hz] at hmem0 hw
        simp only [Finset.mem_singleton] at hmem0 hw ⊢
        exact hw.trans hmem0.symm
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg1]; simp
    have huniv : ({v0, v1} : Finset (Fin 4)) = Finset.univ := by
      apply hclosed_contra {v0, v1}
      · intro x hx y hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with hx0 | hx1
        · rw [hx0] at hxy; exact Or.inr ((hv0_adj y).mp hxy)
        · rw [hx1] at hxy; left
          have hy : y ∈ T.neighborFinset v1 := (SimpleGraph.mem_neighborFinset T v1 y).mpr hxy
          rw [hv1_nb, Finset.mem_singleton] at hy
          exact hy
      · exact ⟨v0, by simp⟩
    have hcard2 := congrArg Finset.card huniv
    rw [Finset.card_pair h01_ne, Finset.card_fin] at hcard2
    omega
  have hex_v2 : ∃ v2 ∈ T.neighborFinset v1, v2 ≠ v0 := by
    have hcard : 1 < (T.neighborFinset v1).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hv1_deg]; omega
    exact Finset.exists_mem_ne hcard v0
  obtain ⟨v2, hv2_mem, h20_ne⟩ := hex_v2
  have h12 : T.Adj v1 v2 := (SimpleGraph.mem_neighborFinset T v1 v2).mp hv2_mem
  have h12_ne : v1 ≠ v2 := T.ne_of_adj h12
  have hv1_nb : T.neighborFinset v1 = {v0, v2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw0 | hw2
      · rw [hw0]; exact (SimpleGraph.mem_neighborFinset T v1 v0).mpr h01.symm
      · rw [hw2]; exact hv2_mem
    · rw [SimpleGraph.card_neighborFinset_eq_degree, hv1_deg, Finset.card_pair h20_ne.symm]
  have hv1_adj : ∀ y, T.Adj v1 y ↔ y = v0 ∨ y = v2 := fun y => by
    rw [← SimpleGraph.mem_neighborFinset, hv1_nb, Finset.mem_insert, Finset.mem_singleton]
  have hv2_deg : T.degree v2 = 2 := by
    have h1 := hdeg_pos v2
    have h2 := hdeg_le2 v2
    by_contra hne
    have hdeg1 : T.degree v2 = 1 := by omega
    have hv2_nb : T.neighborFinset v2 = {v1} := by
      have hcard1 : (T.neighborFinset v2).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg1
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
      have hmem1 : v1 ∈ T.neighborFinset v2 := (SimpleGraph.mem_neighborFinset T v2 v1).mpr h12.symm
      rw [hz, Finset.mem_singleton] at hmem1
      rw [hz, hmem1]
    have huniv : ({v0, v1, v2} : Finset (Fin 4)) = Finset.univ := by
      apply hclosed_contra {v0, v1, v2}
      · intro x hx y hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with hx0 | hx1 | hx2
        · rw [hx0] at hxy; exact Or.inr (Or.inl ((hv0_adj y).mp hxy))
        · rw [hx1] at hxy
          rcases (hv1_adj y).mp hxy with hy0 | hy2
          · exact Or.inl hy0
          · exact Or.inr (Or.inr hy2)
        · rw [hx2] at hxy
          have hy : y ∈ T.neighborFinset v2 := (SimpleGraph.mem_neighborFinset T v2 y).mpr hxy
          rw [hv2_nb, Finset.mem_singleton] at hy
          exact Or.inr (Or.inl hy)
      · exact ⟨v0, by simp⟩
    have hcard3 := congrArg Finset.card huniv
    have hle3 : ({v0, v1, v2} : Finset (Fin 4)).card ≤ 3 := by
      calc ({v0, v1, v2} : Finset (Fin 4)).card ≤ ({v1, v2} : Finset (Fin 4)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({v2} : Finset (Fin 4)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    rw [Finset.card_fin] at hcard3
    omega
  have hex_v3 : ∃ v3 ∈ T.neighborFinset v2, v3 ≠ v1 := by
    have hcard : 1 < (T.neighborFinset v2).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hv2_deg]; omega
    exact Finset.exists_mem_ne hcard v1
  obtain ⟨v3, hv3_mem, h31_ne⟩ := hex_v3
  have h23 : T.Adj v2 v3 := (SimpleGraph.mem_neighborFinset T v2 v3).mp hv3_mem
  have h23_ne : v2 ≠ v3 := T.ne_of_adj h23
  have h30_ne : v3 ≠ v0 := by
    intro heq
    subst heq
    have : v2 = v1 := (hv0_adj v2).mp h23.symm
    exact h12_ne this.symm
  let f : Fin 4 → Fin 4
    | 0 => v0
    | 1 => v1
    | 2 => v2
    | 3 => v3
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
    all_goals first | rfl | exact absurd hij h01_ne | exact absurd hij h20_ne.symm |
      exact absurd hij h30_ne.symm | exact absurd hij h01_ne.symm | exact absurd hij h12_ne |
      exact absurd hij h31_ne.symm | exact absurd hij h20_ne | exact absurd hij h12_ne.symm |
      exact absurd hij h23_ne | exact absurd hij h30_ne | exact absurd hij h31_ne |
      exact absurd hij h23_ne.symm
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hmap_adj : ∀ {i j : Fin 4}, T.Adj (e i) (e j) ↔ P4.Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [e, Equiv.ofBijective_apply, f, P4]
    · exact ⟨fun h => absurd rfl (T.ne_of_adj h), fun h => by simp at h⟩
    · exact ⟨fun _ => by decide, fun _ => h01⟩
    · exact ⟨fun h => absurd ((hv0_adj v2).mp h) h12_ne.symm, fun h => by simp at h⟩
    · exact ⟨fun h => absurd ((hv0_adj v3).mp h) h31_ne, fun h => by simp at h⟩
    · exact ⟨fun _ => by decide, fun _ => h01.symm⟩
    · exact ⟨fun h => absurd rfl (T.ne_of_adj h), fun h => by simp at h⟩
    · exact ⟨fun _ => by decide, fun _ => h12⟩
    · exact ⟨fun h => by rcases (hv1_adj v3).mp h with h1 | h1; exact absurd h1 h30_ne; exact absurd h1 h23_ne.symm, fun h => by simp at h⟩
    · exact ⟨fun h => absurd ((hv0_adj v2).mp h.symm) h12_ne.symm, fun h => by simp at h⟩
    · exact ⟨fun _ => by decide, fun _ => h12.symm⟩
    · exact ⟨fun h => absurd rfl (T.ne_of_adj h), fun h => by simp at h⟩
    · exact ⟨fun _ => by decide, fun _ => h23⟩
    · exact ⟨fun h => absurd ((hv0_adj v3).mp h.symm) h31_ne, fun h => by simp at h⟩
    · exact ⟨fun h => by rcases (hv1_adj v3).mp h.symm with h1 | h1; exact absurd h1 h30_ne; exact absurd h1 h23_ne.symm, fun h => by simp at h⟩
    · exact ⟨fun _ => by decide, fun _ => h23.symm⟩
    · exact ⟨fun h => absurd rfl (T.ne_of_adj h), fun h => by simp at h⟩
  exact ⟨(RelIso.mk e hmap_adj).symm⟩

/-! ### Part 5: Unconditional P_4-decomposition of every finite 6-regular simple graph -/

private lemma hasTDecomposition_P4_of_six_regular {V : Type} [Finite V]
    (G : SimpleGraph V) (hreg : ∀ v, (G.neighborSet v).ncard = 6) :
    HasTDecomposition P4 G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hdeg : ∀ v : V, G.degree v = 2 * 3 := by
    intro v
    have h := hreg v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree] at h
    omega
  obtain ⟨D, hD_adj, hD_asym, hD_out, hD_in⟩ := eulerian_regular_orientation G 3 hdeg
  obtain ⟨σ, hσ_mem, hσ_inj, hσ_cov⟩ := one_factorization 3 D hD_out hD_in
  let σ₀ : V ≃ V := σ 0
  let σ₁ : V ≃ V := σ 1
  let σ₂ : V ≃ V := σ 2
  have hσ_adj : ∀ i v, G.Adj v (σ i v) := fun i v => (hD_adj v (σ i v)).mpr (Or.inl (hσ_mem i v))
  have hσ12_ne : ∀ v, σ₁ v ≠ σ₂ v := fun v h => by
    have := hσ_inj 1 2 v h; exact absurd this (by decide)
  obtain ⟨flip, hflip⟩ := perm_cycle_pairing σ₀ σ₁ σ₂ hσ12_ne
  let L : V → V := fun v => if flip v then σ₂ v else σ₁ v
  let R : V → V := fun v => if flip v then σ₁ v else σ₂ v
  have hL_mem : ∀ v, (v, L v) ∈ D := fun v => by
    dsimp only [L]; split_ifs <;> exact hσ_mem _ v
  have hR_mem : ∀ v, (v, R v) ∈ D := fun v => by
    dsimp only [R]; split_ifs <;> exact hσ_mem _ v
  have hL_ne_σ₀ : ∀ v, L v ≠ σ₀ v := fun v h => by
    dsimp only [L] at h
    split_ifs at h
    · exact absurd (hσ_inj 2 0 v h) (by decide)
    · exact absurd (hσ_inj 1 0 v h) (by decide)
  have hR_ne_σ₀ : ∀ v, R v ≠ σ₀ v := fun v h => by
    dsimp only [R] at h
    split_ifs at h
    · exact absurd (hσ_inj 1 0 v h) (by decide)
    · exact absurd (hσ_inj 2 0 v h) (by decide)
  have hL_ne_R : ∀ v, L v ≠ R v := fun v => by
    dsimp only [L, R]; split_ifs
    · exact (hσ12_ne v).symm
    · exact hσ12_ne v
  have hRL_cov : ∀ v u, (u = σ₁ v ∨ u = σ₂ v) ↔ (u = L v ∨ u = R v) := fun v u => by
    dsimp only [L, R]; split_ifs <;> tauto
  let k := Fintype.card V
  let eV : Fin k ≃ V := (Fintype.equivFin V).symm
  let mapVert (v : V) : Fin 4 → V
    | 0 => R v
    | 1 => v
    | 2 => σ₀ v
    | 3 => L (σ₀ v)
  have hmap_adj : ∀ (v : V) (i j : Fin 4), P4.Adj i j → G.Adj (mapVert v i) (mapVert v j) := by
    intro v i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [mapVert]
    · simp [P4] at hij
    · exact ((hD_adj v (R v)).mpr (Or.inl (hR_mem v))).symm
    · simp [P4] at hij
    · simp [P4] at hij
    · exact (hD_adj v (R v)).mpr (Or.inl (hR_mem v))
    · simp [P4] at hij
    · exact hσ_adj 0 v
    · simp [P4] at hij
    · simp [P4] at hij
    · exact (hσ_adj 0 v).symm
    · simp [P4] at hij
    · exact (hD_adj (σ₀ v) (L (σ₀ v))).mpr (Or.inl (hL_mem (σ₀ v)))
    · simp [P4] at hij
    · simp [P4] at hij
    · exact ((hD_adj (σ₀ v) (L (σ₀ v))).mpr (Or.inl (hL_mem (σ₀ v)))).symm
    · simp [P4] at hij
  let φ : Fin k → (P4 →g G) := fun idx => ⟨mapVert (eV idx), fun {a b} h => hmap_adj (eV idx) a b h⟩
  have hφ_inj : ∀ idx : Fin k, Function.Injective ⇑(φ idx) := by
    intro idx i j hij
    set v := eV idx
    have h01 : R v ≠ v := (G.ne_of_adj ((hD_adj v (R v)).mpr (Or.inl (hR_mem v)))).symm
    have h02 : R v ≠ σ₀ v := hR_ne_σ₀ v
    have h03 : R v ≠ L (σ₀ v) := hflip v
    have h12 : v ≠ σ₀ v := G.ne_of_adj (hσ_adj 0 v)
    have h13 : v ≠ L (σ₀ v) := fun h => by
      have hL := hL_mem (σ₀ v)
      rw [← h] at hL
      exact hD_asym v (σ₀ v) ⟨hσ_mem 0 v, hL⟩
    have h23 : σ₀ v ≠ L (σ₀ v) := G.ne_of_adj ((hD_adj (σ₀ v) (L (σ₀ v))).mpr (Or.inl (hL_mem (σ₀ v))))
    have hij' : mapVert v i = mapVert v j := hij
    fin_cases i <;> fin_cases j <;> dsimp only [mapVert] at hij'
    all_goals first | rfl | exact absurd hij' h01 | exact absurd hij' h02 | exact absurd hij' h03 |
      exact absurd hij' h01.symm | exact absurd hij' h12 | exact absurd hij' h13 |
      exact absurd hij' h02.symm | exact absurd hij' h12.symm | exact absurd hij' h23 |
      exact absurd hij' h03.symm | exact absurd hij' h13.symm | exact absurd hij' h23.symm
  have hdir_of_edge : ∀ (idx : Fin k) (f : Sym2 (Fin 4)), f ∈ P4.edgeSet →
      (f = s((0 : Fin 4), 1) ∧ Sym2.map ⇑(φ idx) f = s(eV idx, R (eV idx))) ∨
      (f = s((1 : Fin 4), 2) ∧ Sym2.map ⇑(φ idx) f = s(eV idx, σ₀ (eV idx))) ∨
      (f = s((2 : Fin 4), 3) ∧ Sym2.map ⇑(φ idx) f = s(σ₀ (eV idx), L (σ₀ (eV idx)))) := by
    intro idx f hf
    rw [P4_edgeSet_iff] at hf
    rcases hf with rfl | rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      change s(R (eV idx), eV idx) = s(eV idx, R (eV idx))
      exact Sym2.eq_swap
    · right; left; exact ⟨rfl, rfl⟩
    · right; right; exact ⟨rfl, rfl⟩
  have hD_sym2_inj : ∀ u₁ w₁ u₂ w₂ : V, (u₁, w₁) ∈ D → (u₂, w₂) ∈ D →
      s(u₁, w₁) = s(u₂, w₂) → u₁ = u₂ ∧ w₁ = w₂ := by
    intro u₁ w₁ u₂ w₂ h1 h2 hs
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact (hD_asym u₁ w₁ ⟨h1, h2⟩).elim
  refine ⟨k, φ, hφ_inj, fun e he => ?_⟩
  induction e using Sym2.ind with
  | _ u w =>
    have hadj_uw : G.Adj u w := he
    have hex_dir : ∃ a b : V, (a, b) ∈ D ∧ s(a, b) = s(u, w) := by
      rcases (hD_adj u w).mp hadj_uw with h1 | h2
      · exact ⟨u, w, h1, rfl⟩
      · exact ⟨w, u, h2, Sym2.eq_swap⟩
    obtain ⟨a, b, hab_D, hab_eq⟩ := hex_dir
    obtain ⟨c_idx, hc_eq⟩ := hσ_cov a b hab_D
    have hex_pair : ∃ p : Fin k × Sym2 (Fin 4),
        p.2 ∈ P4.edgeSet ∧ Sym2.map ⇑(φ p.1) p.2 = s(u, w) := by
      fin_cases c_idx
      · refine ⟨(eV.symm a, s(1, 2)), (P4_edgeSet_iff _).mpr (Or.inr (Or.inl rfl)), ?_⟩
        change s(eV (eV.symm a), σ₀ (eV (eV.symm a))) = s(u, w)
        rw [Equiv.apply_symm_apply, show σ₀ a = b from hc_eq, hab_eq]
      · have hLR : b = L a ∨ b = R a := (hRL_cov a b).mp (Or.inl hc_eq.symm)
        rcases hLR with hL_eq | hR_eq
        · refine ⟨(eV.symm (σ₀.symm a), s(2, 3)), (P4_edgeSet_iff _).mpr (Or.inr (Or.inr rfl)), ?_⟩
          change s(σ₀ (eV (eV.symm (σ₀.symm a))), L (σ₀ (eV (eV.symm (σ₀.symm a))))) = s(u, w)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hL_eq, hab_eq]
        · refine ⟨(eV.symm a, s(0, 1)), (P4_edgeSet_iff _).mpr (Or.inl rfl), ?_⟩
          change s(R (eV (eV.symm a)), eV (eV.symm a)) = s(u, w)
          rw [Equiv.apply_symm_apply, ← hR_eq, Sym2.eq_swap, hab_eq]
      · have hLR : b = L a ∨ b = R a := (hRL_cov a b).mp (Or.inr hc_eq.symm)
        rcases hLR with hL_eq | hR_eq
        · refine ⟨(eV.symm (σ₀.symm a), s(2, 3)), (P4_edgeSet_iff _).mpr (Or.inr (Or.inr rfl)), ?_⟩
          change s(σ₀ (eV (eV.symm (σ₀.symm a))), L (σ₀ (eV (eV.symm (σ₀.symm a))))) = s(u, w)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hL_eq, hab_eq]
        · refine ⟨(eV.symm a, s(0, 1)), (P4_edgeSet_iff _).mpr (Or.inl rfl), ?_⟩
          change s(R (eV (eV.symm a)), eV (eV.symm a)) = s(u, w)
          rw [Equiv.apply_symm_apply, ← hR_eq, Sym2.eq_swap, hab_eq]
    obtain ⟨p₀, hp₀⟩ := hex_pair
    refine ⟨p₀, hp₀, ?_⟩
    intro p hp
    have hmatch : ∀ q : Fin k × Sym2 (Fin 4),
        q.2 ∈ P4.edgeSet → Sym2.map ⇑(φ q.1) q.2 = s(u, w) →
        (q.2 = s((0 : Fin 4), 1) ∧ eV q.1 = a ∧ R a = b) ∨
        (q.2 = s((1 : Fin 4), 2) ∧ eV q.1 = a ∧ σ₀ a = b) ∨
        (q.2 = s((2 : Fin 4), 3) ∧ σ₀ (eV q.1) = a ∧ L a = b) := by
      rintro ⟨q1, q2⟩ hq_mem hq_eq
      rcases hdir_of_edge q1 q2 hq_mem with ⟨rfl, hmap⟩ | ⟨rfl, hmap⟩ | ⟨rfl, hmap⟩
      · obtain ⟨h1, h2⟩ := hD_sym2_inj (eV q1) (R (eV q1)) a b (hR_mem _) hab_D
          (hmap.symm.trans (hq_eq.trans hab_eq.symm))
        exact Or.inl ⟨rfl, h1, h1 ▸ h2⟩
      · obtain ⟨h1, h2⟩ := hD_sym2_inj (eV q1) (σ₀ (eV q1)) a b (hσ_mem 0 _) hab_D
          (hmap.symm.trans (hq_eq.trans hab_eq.symm))
        exact Or.inr (Or.inl ⟨rfl, h1, h1 ▸ h2⟩)
      · obtain ⟨h1, h2⟩ := hD_sym2_inj (σ₀ (eV q1)) (L (σ₀ (eV q1))) a b (hL_mem _) hab_D
          (hmap.symm.trans (hq_eq.trans hab_eq.symm))
        exact Or.inr (Or.inr ⟨rfl, h1, h1 ▸ h2⟩)
    rcases hmatch p hp.1 hp.2 with ⟨hf1, hv1, hb1⟩ | ⟨hf1, hv1, hb1⟩ | ⟨hf1, hv1, hb1⟩ <;>
    rcases hmatch p₀ hp₀.1 hp₀.2 with ⟨hf2, hv2, hb2⟩ | ⟨hf2, hv2, hb2⟩ | ⟨hf2, hv2, hb2⟩
    · exact Prod.ext (eV.injective (hv1.trans hv2.symm)) (hf1.trans hf2.symm)
    · exact (hR_ne_σ₀ a (hb1.trans hb2.symm)).elim
    · exact (hL_ne_R a (hb2.trans hb1.symm)).elim
    · exact (hR_ne_σ₀ a (hb2.trans hb1.symm)).elim
    · exact Prod.ext (eV.injective (hv1.trans hv2.symm)) (hf1.trans hf2.symm)
    · exact (hL_ne_σ₀ a (hb2.trans hb1.symm)).elim
    · exact (hL_ne_R a (hb1.trans hb2.symm)).elim
    · exact (hL_ne_σ₀ a (hb1.trans hb2.symm)).elim
    · exact Prod.ext (eV.injective (σ₀.injective (hv1.trans hv2.symm))) (hf1.trans hf2.symm)

private lemma hasTDecomposition_of_iso {m : ℕ} {V : Type}
    {T₁ T₂ : SimpleGraph (Fin (m + 1))} (e : T₁ ≃g T₂) {G : SimpleGraph V}
    (h : HasTDecomposition T₂ G) : HasTDecomposition T₁ G := by
  obtain ⟨k, φ, hinj, hcov⟩ := h
  refine ⟨k, fun i => (φ i).comp e.toHom, fun i => (hinj i).comp e.injective, fun ed hed => ?_⟩
  obtain ⟨⟨i₀, f₀⟩, ⟨hf₀_mem, hf₀_eq⟩, huniq⟩ := hcov ed hed
  refine ⟨⟨i₀, Sym2.map e.symm f₀⟩, ⟨?_, ?_⟩, ?_⟩
  · induction f₀ using Sym2.ind with
    | _ x y => exact (e.symm.map_rel_iff).mpr hf₀_mem
  · rw [← hf₀_eq]
    induction f₀ using Sym2.ind with
    | _ x y => simp
  · rintro ⟨i, f⟩ ⟨hf_mem, hf_eq⟩
    have hmap_mem : Sym2.map e f ∈ T₂.edgeSet := by
      induction f using Sym2.ind with
      | _ x y => exact (e.map_rel_iff).mpr hf_mem
    have hmap_eq : Sym2.map ⇑(φ i) (Sym2.map e f) = ed := by
      rw [← hf_eq]
      induction f using Sym2.ind with
      | _ x y => rfl
    have heq := huniq ⟨i, Sym2.map e f⟩ ⟨hmap_mem, hmap_eq⟩
    have hi : i = i₀ := congrArg Prod.fst heq
    have hf : Sym2.map e f = f₀ := congrArg Prod.snd heq
    refine Prod.ext hi ?_
    rw [← hf]
    induction f using Sym2.ind with
    | _ x y => simp

private lemma hasTDecomposition_of_m_eq_three
    (T : SimpleGraph (Fin 4)) (hT : T.IsTree)
    (hns : ¬ ∃ c : Fin 4, ∀ x : Fin 4, x ≠ c → T.Adj c x)
    {V : Type} [Finite V] (G : SimpleGraph V) (hreg : ∀ v, (G.neighborSet v).ncard = 6) :
    HasTDecomposition T G := by
  obtain ⟨iso⟩ := non_star_tree_fin4_iso_P4 T hT hns
  exact hasTDecomposition_of_iso iso (hasTDecomposition_P4_of_six_regular G hreg)

end

theorem main : H1 → H2 → OMA.R_graham_haggkvist_conjecture_R1.H2 := by
  intro h1 h2 m hm T hT hns V _ G hconn hnb hreg
  by_cases hm3 : m = 3
  · subst hm3
    exact hasTDecomposition_of_m_eq_three T hT hns G (by simpa using hreg)
  · by_cases hm4 : m = 4
    · subst hm4
      exact h1 T hT hns V G hconn hnb (by simpa using hreg)
    · exact h2 m (by omega) T hT hns V G hconn hnb hreg

end OMA.R_graham_haggkvist_conjecture_R1_H2_R2
