import OMAReductions.R_Erdos583_erdos_583_R1_H2_R2_H1_R1

-- Credit: @kumagi
/-! A connected unicyclic graph with at least two even-degree vertices
has a spanning tree satisfying the earlier path budget. The only low-parity
case needs a cycle edge incident to an odd-degree vertex; deleting that
non-bridge does not decrease the number of even-degree vertices.
Thus the residual has at least two independent cycles. Separate the
bicyclic case (whose reduced cyclic core has only two independent cycles)
from the higher cycle-rank case. All previous assumptions remain. -/
open SimpleGraph Finset
open scoped Classical BigOperators
namespace OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1_H2_R1

open OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1

lemma deleteSingleEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) :
    let T := G.deleteEdges {s(u,v)}
    T.edgeFinset.card + 1 = G.edgeFinset.card := by
  classical
  dsimp only
  have he : (G.deleteEdges {s(u,v)}).edgeFinset = G.edgeFinset.erase s(u,v) := by
    ext e
    simp [edgeSet_deleteEdges,and_comm]
  rw [he]
  exact card_erase_add_one (mem_edgeFinset.mpr huv)

lemma deleteSingleTree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hm : G.edgeFinset.card = n)
    {u v : Fin n} (huv : G.Adj u v) (hbr : ¬ G.IsBridge s(u,v)) :
    (G.deleteEdges {s(u,v)}).IsTree := by
  classical
  refine isTree_iff_connected_and_card.mpr ⟨hG.connected_delete_edge_of_not_isBridge hbr,?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
  exact (deleteSingleEdges G huv).trans hm

lemma deleteSingleAtFirst {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) :
    let T := G.deleteEdges {s(u,v)}
    T.degree u + 1 = G.degree u := by
  classical
  let T := G.deleteEdges {s(u,v)}
  change T.degree u + 1 = G.degree u
  have hN : T.neighborFinset u = (G.neighborFinset u).erase v := by
    ext w
    simp only [mem_neighborFinset,mem_erase,T,deleteEdges_adj,Set.mem_singleton_iff]
    rw [Sym2.eq_iff]
    simp [huv.ne]
    tauto
  rw [← card_neighborFinset_eq_degree, hN]
  exact card_erase_add_one (G.mem_neighborFinset _ _ |>.mpr huv)

lemma deleteSingleAway {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v w : Fin n} (hwu : w≠u) (hwv : w≠v) :
    (G.deleteEdges {s(u,v)}).degree w = G.degree w := by
  classical
  let T := G.deleteEdges {s(u,v)}
  change T.degree w = G.degree w
  have hN : T.neighborFinset w = G.neighborFinset w := by
    ext x
    simp [T,mem_neighborFinset,deleteEdges_adj,Sym2.eq_iff,hwu,hwv]
  rw [← card_neighborFinset_eq_degree, hN, card_neighborFinset_eq_degree]

lemma deleteOddEdgeEvenCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) (hu : Odd (G.degree u)) :
    ((univ : Finset (Fin n)).filter fun w => Even (G.degree w)).card ≤
      ((univ : Finset (Fin n)).filter fun w => Even ((G.deleteEdges {s(u,v)}).degree w)).card := by
  classical
  let T := G.deleteEdges {s(u,v)}
  let E := (univ : Finset (Fin n)).filter fun w => Even (G.degree w)
  let F := (univ : Finset (Fin n)).filter fun w => Even (T.degree w)
  change E.card ≤ F.card
  have huE : u∉E := by
    simp [E,Nat.not_even_iff_odd.mpr hu]
  have huF : u∈F := by
    have hh : T.degree u + 1 = G.degree u := deleteSingleAtFirst G huv
    simp only [F, mem_filter, mem_univ, true_and]
    obtain ⟨a,ha⟩ := hu
    refine ⟨a,?_⟩
    omega
  have hsub : E.erase v ⊆ F.erase u := by
    intro w hw
    have hwv := (mem_erase.mp hw).1
    have hwE := (mem_erase.mp hw).2
    have hwu : w≠u := fun h => huE (h ▸ hwE)
    rw [mem_erase]
    refine ⟨hwu,?_⟩
    have hdeg : T.degree w = G.degree w := deleteSingleAway G hwu hwv
    simpa [E,F,hdeg] using hwE
  have hh := card_le_card hsub
  have hf := card_erase_add_one huF
  have he : E.card ≤ (E.erase v).card+1 := by
    by_cases hv : v∈E
    · exact (card_erase_add_one hv).ge
    · simp [erase_eq_of_notMem hv]
  omega


lemma oddCycleEdge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcyc : ¬ G.IsAcyclic)
    (hE : ((univ : Finset (Fin n)).filter fun w => Even (G.degree w)).card ≤ 2) :
    ∃ u v : Fin n, G.Adj u v ∧ ¬ G.IsBridge s(u,v) ∧ Odd (G.degree u) := by
  classical
  unfold SimpleGraph.IsAcyclic at hcyc
  push Not at hcyc
  obtain ⟨a,p,hp⟩ := hcyc
  let S := p.support.tail.toFinset
  have hs3 : 3 ≤ S.card := by
    have hcard : S.card = p.support.tail.length := List.toFinset_card_of_nodup hp.support_nodup
    rw [hcard,List.length_tail,p.length_support]
    have hh := hp.three_le_length
    omega
  let E := (univ : Finset (Fin n)).filter fun w => Even (G.degree w)
  have hn : ¬ S ⊆ E := by
    intro h
    have hh := card_le_card h
    change E.card ≤ 2 at hE
    omega
  obtain ⟨u,hu,huE⟩ := not_subset.mp hn
  have hou : Odd (G.degree u) := by
    apply Nat.not_even_iff_odd.mp
    simpa [E] using huE
  have huS : u ∈ p.support := List.mem_of_mem_tail (List.mem_toFinset.mp hu)
  obtain ⟨e,he,hue⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp huS
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hue
  have hadj := p.adj_of_mem_edges he
  have hbr : ¬ G.IsBridge s(u,v) := fun h => h.notMem_edges_of_isCycle hp he
  exact ⟨u,v,hadj,hbr,hou⟩

lemma unicyclicTreeBudget {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hcyc : ¬ G.IsAcyclic)
    (hm : G.edgeFinset.card = n)
    (hE : 2 ≤ ((univ : Finset (Fin n)).filter fun w => Even (G.degree w)).card) :
    ∃ (T : SimpleGraph (Fin n)) (hT : T≤G), T.IsTree ∧
      ((univ : Finset (Fin n)).filter fun w => Odd (T.degree w)).card/2+
      (G.edgeFinset\T.edgeFinset).card≤(n+1)/2 := by
  classical
  have hN : 2 ≤ n := by
    have hle := card_filter_le (s := (univ : Finset (Fin n))) (p := fun w => Even (G.degree w))
    simp only [card_univ,Fintype.card_fin] at hle
    omega
  by_cases hbig : 3 ≤ ((univ : Finset (Fin n)).filter fun w => Even (G.degree w)).card
  · obtain ⟨T,hle,hT⟩ := hG.exists_isTree_le
    refine ⟨T,hle,hT,?_⟩
    have ht : T.edgeFinset.card = n-1 := by
      have hh := hT.card_edgeFinset; simp only [Fintype.card_fin] at hh;omega
    have hs := card_sdiff_of_subset (edgeFinset_mono hle)
    have hpar := parityBudget G T hle
    have he := evenOddCount T
    obtain ⟨q,hq⟩ := T.even_card_odd_degree_vertices
    obtain ⟨r,hr⟩ := G.even_card_odd_degree_vertices
    have hge := evenOddCount G
    rw [hs,ht,hm]
    rw [ht,hm] at hpar
    omega
  · obtain ⟨u,v,huv,hbr,hu⟩ := oddCycleEdge G hcyc (by omega)
    let T := G.deleteEdges {s(u,v)}
    letI : DecidableRel T.Adj := fun a b => Classical.propDecidable (T.Adj a b)
    have hle : T≤G := G.deleteEdges_le _
    have hT : T.IsTree := deleteSingleTree G hG hm huv hbr
    refine ⟨T,hle,hT,?_⟩
    have ht : T.edgeFinset.card + 1 = G.edgeFinset.card := by
      have hh := deleteSingleEdges G huv
      dsimp only at hh
      convert hh using 2
      congr 1
      ext e
      simp [T]
    have hs := card_sdiff_of_subset (edgeFinset_mono hle)
    have hc := evenOddCount T
    have he : ((univ : Finset (Fin n)).filter fun w => Even (G.degree w)).card ≤
        ((univ : Finset (Fin n)).filter fun w => Even (T.degree w)).card := by
      have h := deleteOddEdgeEvenCount G huv hu
      convert h using 2
      ext x
      simp only [mem_filter,mem_univ,true_and]
      apply Iff.of_eq
      congr 1
      unfold SimpleGraph.degree
      congr 1
      ext z
      simp [T]
    have hb : ((univ : Finset (Fin n)).filter fun w => Odd (T.degree w)).card/2+
      (G.edgeFinset\T.edgeFinset).card≤(n+1)/2 := by omega
    exact hb


theorem noUnicyclicInResidual {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hcyc : ¬ G.IsAcyclic)
    (hE : 2 ≤ ((univ : Finset (Fin n)).filter fun w => Even (G.degree w)).card)
    (hbudget : ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T ≤ G → T.IsTree →
      (n+1)/2 < ((univ : Finset (Fin n)).filter fun w => Odd (T.degree w)).card/2+
      (G.edgeFinset\T.edgeFinset).card) :
    n+1 ≤ G.edgeFinset.card := by
  classical
  have hc := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card] at hc
  by_contra! h
  by_cases ht : G.edgeFinset.card + 1 = n
  · apply hcyc
    exact (isTree_iff_connected_and_card.mpr ⟨hG,by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
      exact ht⟩).isAcyclic
  · have hm : G.edgeFinset.card = n := by omega
    obtain ⟨T,hle,hT,hbud⟩ := unicyclicTreeBudget G hG hcyc hm hE
    exact (not_lt_of_ge hbud) (hbudget T hle hT)


/-- Bicyclic residual. -/
def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      ¬ G.IsAcyclic →
      (n + 1) / 2 < G.edgeFinset.card →
      (∀ w u₁ u₂ : Fin n, u₁ ≠ u₂ → G.degree u₁ = 1 → G.degree u₂ = 1 →
        ¬ (G.Adj w u₁ ∧ G.Adj w u₂)) →
      (∀ u w : Fin n, G.degree u = 1 → G.Adj w u → 3 ≤ G.degree w) →
      (∃ v : Fin n, Even (G.degree v)) →
      2 ≤ (Finset.univ.filter (fun v : Fin n => Even (G.degree v))).card →
      (Finset.univ.filter (fun v : Fin n => Even (G.degree v))).card <
        4 * (G.edgeFinset.card - (n - 1)) →
      (∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T ≤ G → T.IsTree →
        (n + 1) / 2 < (Finset.univ.filter (fun v : Fin n => Odd (T.degree v))).card / 2 +
          (G.edgeFinset \ T.edgeFinset).card) →
      G.edgeFinset.card = n+1 →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2


/-- At least three independent cycles. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      ¬ G.IsAcyclic →
      (n + 1) / 2 < G.edgeFinset.card →
      (∀ w u₁ u₂ : Fin n, u₁ ≠ u₂ → G.degree u₁ = 1 → G.degree u₂ = 1 →
        ¬ (G.Adj w u₁ ∧ G.Adj w u₂)) →
      (∀ u w : Fin n, G.degree u = 1 → G.Adj w u → 3 ≤ G.degree w) →
      (∃ v : Fin n, Even (G.degree v)) →
      2 ≤ (Finset.univ.filter (fun v : Fin n => Even (G.degree v))).card →
      (Finset.univ.filter (fun v : Fin n => Even (G.degree v))).card <
        4 * (G.edgeFinset.card - (n - 1)) →
      (∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T ≤ G → T.IsTree →
        (n + 1) / 2 < (Finset.univ.filter (fun v : Fin n => Odd (T.degree v))).card / 2 +
          (G.edgeFinset \ T.edgeFinset).card) →
      n+2 ≤ G.edgeFinset.card →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2


theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 n hn G inst hconn hacyc hdense htwin hleaf heven htwo hsmall hbudget
  classical
  have hlarge := noUnicyclicInResidual G hconn hacyc htwo hbudget
  by_cases hb : G.edgeFinset.card = n+1
  · exact h1 n hn G hconn hacyc hdense htwin hleaf heven htwo hsmall hbudget hb
  · exact h2 n hn G hconn hacyc hdense htwin hleaf heven htwo hsmall hbudget (by omega)

end OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1_H2_R1
