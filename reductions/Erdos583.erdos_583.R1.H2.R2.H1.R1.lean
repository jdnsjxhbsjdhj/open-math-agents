import OMAReductions.R_Erdos583_erdos_583_R1_H2_R2
import Mathlib
-- Credit: @kumagi
/-! Split off the spanning-tree path-budget cases. The tree endpoint bound
is a separate classical tree-decomposition statement. The residual requires
that no spanning tree meets the budget; many even-degree vertices guarantee
one does. -/
open SimpleGraph Finset
open scoped Classical BigOperators
namespace OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1
theorem extendDecomposition {V:Type*}[Fintype V][DecidableEq V]
 (G T:SimpleGraph V)[DecidableRel G.Adj][DecidableRel T.Adj]
 (hT:T≤G)(D:Finset T.Subgraph)
 (hpaths:∀ H∈D,Erdos583.IsPathSubgraph H)(hdec:T.IsDecomposition D):
 ∃ E:Finset G.Subgraph,(∀ H∈E,Erdos583.IsPathSubgraph H)∧G.IsDecomposition E ∧
   E.card≤D.card+(G.edgeFinset\T.edgeFinset).card:=by
 classical
 let f:T→g G:=SimpleGraph.Hom.ofLE hT
 have hf:Function.Injective f:=fun _ _ h=>h
 let D':Finset G.Subgraph:=D.image (Subgraph.map f)
 let L:Finset (Sym2 V):=G.edgeFinset\T.edgeFinset
 have hex:∀ e:L,∃ H:G.Subgraph,Erdos583.IsPathSubgraph H∧H.edgeSet={e.val}:=by
   rintro ⟨e,he⟩
   change ∃ H:G.Subgraph,Erdos583.IsPathSubgraph H∧H.edgeSet={e}
   have hG: e∈G.edgeSet:=mem_edgeFinset.mp (mem_sdiff.mp he).1
   refine Sym2.ind (fun u v hG=>?_) e hG
   have hadj:G.Adj u v:=G.mem_edgeSet.mp hG
   refine ⟨hadj.toWalk.toSubgraph,⟨u,v,hadj.toWalk,hadj.isPath_toWalk,rfl⟩,?_⟩
   rw [SimpleGraph.Walk.edgeSet_toSubgraph]
   simp
 let g(e:L):G.Subgraph:=(hex e).choose
 let E':Finset G.Subgraph:=univ.image g
 have hEdge (H:T.Subgraph):(H.map f).edgeSet=H.edgeSet:=by
   rw [Subgraph.edgeSet_map]
   have hmap:Sym2.map f=id:=by
     funext e
     refine Sym2.ind (fun a b=>?_ ) e
     rfl
   rw [hmap,Set.image_id]
 have hDp (H:G.Subgraph)(hH:H∈D'):Erdos583.IsPathSubgraph H:=by
   obtain ⟨J,hJ,rfl⟩:=mem_image.mp hH
   obtain ⟨u,v,p,hp,rfl⟩:=hpaths J hJ
   exact ⟨f u,f v,p.map f,(Walk.isPath_map_iff_of_injective hf).mpr hp,(Walk.toSubgraph_map f p).symm⟩
 have hEp (H:G.Subgraph)(hH:H∈E'):Erdos583.IsPathSubgraph H:=by
   obtain ⟨e,_,rfl⟩:=mem_image.mp hH
   exact (hex e).choose_spec.1
 have hDdis (H J:G.Subgraph)(hH:H∈D')(hJ:J∈D')(hne:H≠J):Disjoint H.edgeSet J.edgeSet:=by
   obtain ⟨H',hH',rfl⟩:=mem_image.mp hH
   obtain ⟨J',hJ',rfl⟩:=mem_image.mp hJ
   rw [hEdge,hEdge]
   exact hdec.1 hH' hJ' (fun h=>hne (congrArg (Subgraph.map f) h))
 have hEdis (H J:G.Subgraph)(hH:H∈E')(hJ:J∈E')(hne:H≠J):Disjoint H.edgeSet J.edgeSet:=by
   obtain ⟨i,_,rfl⟩:=mem_image.mp hH
   obtain ⟨j,_,rfl⟩:=mem_image.mp hJ
   rw [(hex i).choose_spec.2,(hex j).choose_spec.2]
   exact Set.disjoint_singleton.mpr (fun h=>hne (congrArg g (Subtype.ext h)))
 have hCross (H J:G.Subgraph)(hH:H∈D')(hJ:J∈E'):Disjoint H.edgeSet J.edgeSet:=by
   obtain ⟨H',_,rfl⟩:=mem_image.mp hH
   obtain ⟨e,_,rfl⟩:=mem_image.mp hJ
   rw [hEdge,(hex e).choose_spec.2]
   apply Set.disjoint_left.mpr
   intro z hz hz'
   have he:z=e.val:=Set.mem_singleton_iff.mp hz'
   subst z
   exact (mem_sdiff.mp e.property).2 (mem_edgeFinset.mpr (H'.edgeSet_subset hz))
 refine ⟨D'∪E',?_,⟨?_,?_⟩,?_⟩
 · intro H hH
   rcases mem_union.mp hH with h|h
   · exact hDp _ h
   · exact hEp _ h
 · intro H hH J hJ hne
   rcases mem_union.mp hH with hH|hH <;> rcases mem_union.mp hJ with hJ|hJ
   · exact hDdis H J hH hJ hne
   · exact hCross H J hH hJ
   · exact (hCross J H hJ hH).symm
   · exact hEdis H J hH hJ hne
 · ext e
   simp only [Set.mem_iUnion,exists_prop]
   constructor
   · rintro ⟨H,_,he⟩
     exact H.edgeSet_subset he
   · intro he
     by_cases ht:e∈T.edgeSet
     · have H:e∈⋃ H∈D,H.edgeSet:=hdec.2 ▸ ht
       simp only [Set.mem_iUnion,exists_prop] at H
       obtain ⟨J,hJ,heJ⟩:=H
       refine ⟨J.map f,mem_union.mpr (Or.inl (mem_image.mpr ⟨J,hJ,rfl⟩)),?_⟩
       rw [hEdge];exact heJ
     · let z:L:=⟨e,mem_sdiff.mpr ⟨mem_edgeFinset.mpr he,fun h=>ht (mem_edgeFinset.mp h)⟩⟩
       refine ⟨g z,mem_union.mpr (Or.inr (mem_image.mpr ⟨z,mem_univ _,rfl⟩)),?_⟩
       rw [(hex z).choose_spec.2]
       exact Set.mem_singleton _
 · calc
     (D'∪E').card≤D'.card+E'.card:=card_union_le _ _
     _≤D.card+L.card:=Nat.add_le_add card_image_le (by exact card_image_le.trans (by simp))
theorem parityBudget {n:Nat}(G T:SimpleGraph (Fin n))[DecidableRel G.Adj][DecidableRel T.Adj]
 (hT:T≤G):
 2*T.edgeFinset.card+((univ:Finset (Fin n)).filter (fun v=>Even (G.degree v))).card
   ≤2*G.edgeFinset.card+((univ:Finset (Fin n)).filter (fun v=>Even (T.degree v))).card:=by
 have hd (v:Fin n):T.degree v≤G.degree v:=by
   rw [←card_neighborFinset_eq_degree,←card_neighborFinset_eq_degree]
   exact card_le_card fun x hx=>(G.mem_neighborFinset _ _).mpr (hT ((T.mem_neighborFinset _ _).mp hx))
 have H:(∑ v:Fin n,(T.degree v+(if Even (G.degree v) then 1 else 0:Nat)))≤
     ∑ v:Fin n,(G.degree v+(if Even (T.degree v) then 1 else 0:Nat)):=by
   apply sum_le_sum
   intro v _
   have Hv:=hd v
   by_cases he:T.degree v=G.degree v
   · rw [he]
   · split <;> split <;> omega
 rw [sum_add_distrib,sum_add_distrib,sum_degrees_eq_twice_card_edges,sum_degrees_eq_twice_card_edges] at H
 have hGsum :(∑ v:Fin n,(if Even (G.degree v) then 1 else 0:Nat))=((univ:Finset (Fin n)).filter fun v=>Even (G.degree v)).card:=by
   rw [card_eq_sum_ones,Finset.sum_filter]
 have hTsum :(∑ v:Fin n,(if Even (T.degree v) then 1 else 0:Nat))=((univ:Finset (Fin n)).filter fun v=>Even (T.degree v)).card:=by
   rw [card_eq_sum_ones,Finset.sum_filter]
 rw [hGsum,hTsum] at H
 exact H

theorem evenOddCount {n:Nat}(G:SimpleGraph (Fin n))[DecidableRel G.Adj]:
 ((univ:Finset (Fin n)).filter (fun v=>Even (G.degree v))).card+
 ((univ:Finset (Fin n)).filter (fun v=>Odd (G.degree v))).card=n:=by
 classical
 let A:Finset (Fin n):=univ.filter (fun v=>Even (G.degree v))
 let B:Finset (Fin n):=univ.filter (fun v=>Odd (G.degree v))
 have he:A∪B=univ:=by
   ext x
   simp [A,B,Nat.even_or_odd]
 have hd:Disjoint A B:=by
   apply Finset.disjoint_left.mpr
   intro x hx hy
   exact (Nat.not_even_iff_odd.mpr ((mem_filter.mp hy).2)) ((mem_filter.mp hx).2)
 have H:=card_union_of_disjoint hd
 rw [he,card_univ,Fintype.card_fin] at H
 exact H.symm

theorem goodTreeOfManyEven {n:Nat}(G:SimpleGraph (Fin n))[DecidableRel G.Adj]
 (hG:G.Connected)
 (he:4*(G.edgeFinset.card-(n-1))≤((univ:Finset (Fin n)).filter (fun v=>Even (G.degree v))).card):
 ∃ T:SimpleGraph (Fin n),∃ hT:T≤G,T.IsTree ∧
   ((univ:Finset (Fin n)).filter (fun v=>Odd (T.degree v))).card/2+
     (G.edgeFinset\T.edgeFinset).card≤(n+1)/2:=by
 classical
 obtain ⟨T,hle,hT⟩:=hG.exists_isTree_le
 letI:DecidableRel T.Adj:=Classical.decRel _
 refine ⟨T,hle,hT,?_⟩
 have hte:T.edgeFinset.card=n-1:=by have H:=hT.card_edgeFinset; simp only [Fintype.card_fin] at H;omega
 have hs:=card_sdiff_of_subset (edgeFinset_mono hle)
 have hE:=parityBudget G T hle
 have hOdd:=evenOddCount T
 have ht:=card_le_card (edgeFinset_mono hle)
 rw [hs,hte]
 rw [hte] at hE ht
 omega


/-- Decompose a tree with at most half its odd-degree vertices in paths. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
    ∃ D : Finset T.Subgraph, (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      T.IsDecomposition D ∧ D.card ≤
        (Finset.univ.filter (fun v : Fin n => Odd (T.degree v))).card / 2

/-- Original residual with too few even vertices and no budget-fitting tree. -/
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
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2


theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R1_H2_R2.H1 := by
  intro h1 h2 n hn G inst hconn hacyc hdense htwin hleaf heven htwo
  classical
  by_cases hgood : ∃ (T : SimpleGraph (Fin n)) (hle : T ≤ G),
      T.IsTree ∧ (Finset.univ.filter (fun v : Fin n => Odd (T.degree v))).card / 2 +
       (G.edgeFinset \ T.edgeFinset).card ≤ (n + 1) / 2
  · obtain ⟨T,hle,hT,hbud⟩ := hgood
    obtain ⟨D,hpaths,hdecT,hcard⟩ := h1 n T hT
    obtain ⟨E,hpathsE,hdecE,hcardE⟩ := extendDecomposition G T hle D hpaths hdecT
    exact ⟨E,hpathsE,hdecE,by omega⟩
  · have hEven : (Finset.univ.filter (fun v : Fin n => Even (G.degree v))).card <
        4 * (G.edgeFinset.card - (n - 1)) := by
      by_contra! h
      exact hgood (goodTreeOfManyEven G hconn h)
    apply h2 n hn G hconn hacyc hdense htwin hleaf heven htwo hEven
    intro T instT hle hT
    have hi : instT = (fun a b => Classical.propDecidable (T.Adj a b)) := Subsingleton.elim _ _
    subst instT
    by_contra! h
    exact hgood ⟨T,hle,hT,h⟩
end OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1
