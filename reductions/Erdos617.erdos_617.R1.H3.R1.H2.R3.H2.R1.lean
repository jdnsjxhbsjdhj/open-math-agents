import OMAReductions.R_Erdos617_erdos_617_R1_H3_R1_H2_R3
import Mathlib
-- Credit: @kumagi
/-! The low maximum-degree case follows from the bounded-degree
independence conclusion of Brooks' theorem, separated as a finite
graph hypothesis. In the remaining case colour zero has both a
degree above r and a degree below r. It also has a connected
component of more than 2r vertices containing a nonempty induced
subgraph of minimum degree at least r: if every component were
small or (r−1)-degenerate, independent sets in the components
would sum to more than r vertices. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R3_H2_R1
def H1 : Prop :=
  ∀ r:Nat,7≤r→∀ (G:SimpleGraph (Fin (r^2+1))) [DecidableRel G.Adj],
  (∀ v,G.degree v≤r)→
  (∀ A:Finset (Fin (r^2+1)),G.IsClique (A:Set (Fin (r^2+1)))→A.card≤r)→
  ∃ A:Finset (Fin (r^2+1)),A.card=r+1 ∧ G.IsIndepSet (A:Set (Fin (r^2+1)))

def H2 : Prop :=
  ∀ (r : ℕ) (_ : r ≥ 7) (coloring : Sym2 (Fin (r ^ 2 + 1)) → Fin r),
    (r - 1) * (r ^ 2 + 1)
        < ((Finset.univ : Finset (Fin (r ^ 2 + 1) × Fin (r ^ 2 + 1))).filter
      (fun p => p.1 ≠ p.2 ∧ coloring s(p.1, p.2) = ⟨0, by omega⟩)).card →
    ((Finset.univ : Finset (Fin (r ^ 2 + 1) × Fin (r ^ 2 + 1))).filter
      (fun p => p.1 ≠ p.2 ∧ coloring s(p.1, p.2) = ⟨0, by omega⟩)).card ≤ r * (r ^ 2 + 1) →
    let G : SimpleGraph (Fin (r^2+1)) :=
      { Adj := fun u v=>u≠v ∧ coloring s(u,v)=⟨0,by omega⟩
        symm := Std.Symm.mk (by intro u v h;exact ⟨h.1.symm,by rw [Sym2.eq_swap];exact h.2⟩),
        loopless := Std.Irrefl.mk (by intro u h;exact h.1 rfl) }
    (∃ v,r<G.degree v)→(∃ v,G.degree v<r)→
    (∃ c:G.ConnectedComponent,∃ B:Finset (Fin (r^2+1)),
      B.Nonempty ∧ (∀ x∈B,G.connectedComponentMk x=c) ∧
      2*r<(univ.filter (fun x=>G.connectedComponentMk x=c)).card ∧
      (∀ x∈B,r≤(B.filter (G.Adj x)).card))→
    ∃ (S : Finset (Fin (r ^ 2 + 1))) (k : Fin r),
      S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k


theorem greedyIndependent {V:Type*}[DecidableEq V](G:SimpleGraph V)
 (r:Nat)(A:Finset V)
 (h:∀ B⊆A,B.Nonempty→∃ v∈B,(B.filter (G.Adj v)).card<r):
 ∃ I⊆A,G.IsIndepSet (I:Set V) ∧ A.card≤r*I.card:=by
 classical
 induction A using Finset.strongInduction with
 | H A ih =>
   by_cases hA:A.Nonempty
   · obtain ⟨v,hv,hd⟩:=h A (subset_refl _) hA
     let R:=insert v (A.filter (G.Adj v))
     let B:=A\R
     have hR:R⊆A:=insert_subset hv (filter_subset _ _)
     have hvR:v∈R:=mem_insert_self _ _
     have hvN:v∉A.filter (G.Adj v):=by simp
     have hcR:R.card≤r:=by
       unfold R;rw [card_insert_of_notMem hvN];omega
     have hB:B⊂A:=by
       refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
       intro he
       exact (mem_sdiff.mp (show v∈B by rw [he];exact hv)).2 hvR
     obtain ⟨I,hIB,hi,hcard⟩:=ih B hB (fun C hC hne=>h C (hC.trans sdiff_subset) hne)
     have hvI:v∉I:=fun hx=>(mem_sdiff.mp (hIB hx)).2 hvR
     have hI:G.IsIndepSet (↑(insert v I):Set V):=by
       intro x hx y hy hne had
       simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hx hy
       rcases hx with rfl|hx <;> rcases hy with rfl|hy
       · exact hne rfl
       · have H:=mem_sdiff.mp (hIB hy)
         exact H.2 (mem_insert_of_mem (mem_filter.mpr ⟨H.1,had⟩))
       · have H:=mem_sdiff.mp (hIB hx)
         exact H.2 (mem_insert_of_mem (mem_filter.mpr ⟨H.1,had.symm⟩))
       · exact hi hx hy hne had
     refine ⟨insert v I,insert_subset hv (hIB.trans sdiff_subset),hI,?_⟩
     rw [card_insert_of_notMem hvI,Nat.mul_succ]
     have he:B.card=A.card-R.card:=card_sdiff_of_subset hR
     have hle:=card_le_card hR
     omega
   · have he:A=∅:=not_nonempty_iff_eq_empty.mp hA
     subst A
     exact ⟨∅,subset_refl _,by simp,by simp⟩

theorem smallBlockIndependent {V:Type*}[DecidableEq V](G:SimpleGraph V)
 (r:Nat)(hr:0<r)(A:Finset V)(hsize:A.card≤2*r)
 (hc:∀ S:Finset V,G.IsClique (S:Set V)→S.card≤r):
 ∃ I⊆A,G.IsIndepSet (I:Set V)∧A.card≤r*I.card:=by
 classical
 by_cases hA:A.Nonempty
 · obtain ⟨x,hx⟩:=hA
   by_cases hL:A.card≤r
   · refine ⟨{x},singleton_subset_iff.mpr hx,by simp,?_⟩
     simpa using hL
   · have hN:¬G.IsClique (A:Set V):=fun h=>hL (hc _ h)
     obtain ⟨u,hu,v,hv,huv,hn⟩:∃ u∈A,∃ v∈A,u≠v∧¬G.Adj u v:=by
       by_contra! h
       exact hN (fun i hi j hj hne=>h i hi j hj hne)
     refine ⟨{u,v},insert_subset hu (singleton_subset_iff.mpr hv),?_,?_⟩
     · intro i hi j hj hne had
       simp only [mem_coe,mem_insert,mem_singleton] at hi hj
       rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
       · exact hne rfl
       · exact hn had
       · exact hn had.symm
       · exact hne rfl
     · rw [card_pair huv];omega
 · have he:A=∅:=not_nonempty_iff_eq_empty.mp hA
   subst A
   exact ⟨∅,subset_refl _,by simp,by simp⟩

theorem componentAssembly {V W:Type*}[Fintype V][Fintype W][DecidableEq V][DecidableEq W]
 (G:SimpleGraph V)(f:V→W)(r:Nat)
 (hcross:∀ x y,G.Adj x y→f x=f y)
 (hlocal:∀ w:W,∃ I⊆univ.filter (fun v=>f v=w),G.IsIndepSet (I:Set V)∧
   (univ.filter (fun v=>f v=w)).card≤r*I.card):
 ∃ I:Finset V,G.IsIndepSet (I:Set V)∧Fintype.card V≤r*I.card:=by
 classical
 choose I hIf hIi hIc using hlocal
 have hDis:((univ:Finset W):Set W).PairwiseDisjoint I:=by
   intro x hx y hy hne
   apply Finset.disjoint_left.mpr
   intro z hx hy
   exact hne (((mem_filter.mp (hIf x hx)).2).symm.trans (mem_filter.mp (hIf y hy)).2)
 let A:Finset V:=univ.biUnion I
 have hA:G.IsIndepSet (A:Set V):=by
   intro x hx y hy hne had
   obtain ⟨a,_,ha⟩:=mem_biUnion.mp hx
   obtain ⟨b,_,hb⟩:=mem_biUnion.mp hy
   have hab:a=b:=((mem_filter.mp (hIf a ha)).2).symm.trans ((hcross x y had).trans (mem_filter.mp (hIf b hb)).2)
   subst b
   exact hIi a ha hb hne had
 refine ⟨A,hA,?_⟩
 have hh:∑ w:W,(univ.filter (fun v:V=>f v=w)).card=Fintype.card V:=by
   simpa using (card_eq_sum_card_fiberwise (f:=f) (s:=(univ:Finset V)) (t:=(univ:Finset W)) (by simp)).symm
 have hC:A.card=∑ w:W,(I w).card:=card_biUnion (fun i hi j hj hne=>hDis hi hj hne)
 rw [←hh,hC,Finset.mul_sum]
 exact sum_le_sum fun w _=>hIc w

theorem largeComponentCore {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)
 (r:Nat)(hr:0<r)(hn:r*r<Fintype.card V)
 (ha:∀ A:Finset V,G.IsIndepSet (A:Set V)→A.card≤r)
 (hc:∀ A:Finset V,G.IsClique (A:Set V)→A.card≤r):
 ∃ c:G.ConnectedComponent,∃ B:Finset V,
    B.Nonempty ∧ (∀ x∈B,G.connectedComponentMk x=c) ∧
    2*r<(univ.filter (fun x=>G.connectedComponentMk x=c)).card ∧
    ∀ x∈B,r≤(B.filter (G.Adj x)).card:=by
 classical
 letI:Fintype G.ConnectedComponent:=Fintype.ofFinite _
 by_contra! H
 have hloc (c:G.ConnectedComponent):∃ I⊆univ.filter (fun v=>G.connectedComponentMk v=c),
     G.IsIndepSet (I:Set V)∧(univ.filter (fun v=>G.connectedComponentMk v=c)).card≤r*I.card:=by
   let A:Finset V:=univ.filter (fun v=>G.connectedComponentMk v=c)
   by_cases hA:A.card≤2*r
   · exact smallBlockIndependent G r hr A hA hc
   · apply greedyIndependent G r A
     intro D hD hnD
     have hcomp:∀ x∈D,G.connectedComponentMk x=c:=fun x hx=>(mem_filter.mp (hD hx)).2
     change ¬((univ.filter (fun x=>G.connectedComponentMk x=c)).card≤2*r) at hA
     exact H c D hnD hcomp (not_le.mp hA)
 obtain ⟨I,hi,hcI⟩:=componentAssembly G G.connectedComponentMk r (fun x y h=>ConnectedComponent.connectedComponentMk_eq_of_adj h) hloc
 have hh:=ha I hi
 exact (not_lt_of_ge ((hcI.trans (Nat.mul_le_mul_left r hh)))) hn


theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R3.H2 := by
 classical
 intro h1 h2 r hr c hlo hhi
 by_contra hn
 let k:Fin r:=⟨0,by omega⟩
 let G:SimpleGraph (Fin (r^2+1)):=
   { Adj:=fun u v=>u≠v ∧ c s(u,v)=k,
      symm:=Std.Symm.mk (by intro u v h;exact ⟨h.1.symm,by rw [Sym2.eq_swap];exact h.2⟩),
      loopless:=Std.Irrefl.mk (by intro u h;exact h.1 rfl) }
 have ha (A:Finset (Fin (r^2+1)))(hi:G.IsIndepSet (A:Set (Fin (r^2+1)))):A.card≤r:=by
   by_contra! h
   obtain ⟨S,hSA,hS⟩:=exists_subset_card_eq (show r+1≤A.card by omega)
   apply hn
   refine ⟨S,k,hS,?_⟩
   intro u hu v hv huv he
   exact hi (hSA hu) (hSA hv) huv ⟨huv,he⟩
 have hc (A:Finset (Fin (r^2+1)))(hi:G.IsClique (A:Set (Fin (r^2+1)))):A.card≤r:=by
   by_contra! h
   obtain ⟨S,hSA,hS⟩:=exists_subset_card_eq (show r+1≤A.card by omega)
   let j:Fin r:=⟨1,by omega⟩
   apply hn
   refine ⟨S,j,hS,?_⟩
   intro u hu v hv huv he
   have H:=hi (hSA hu) (hSA hv) huv
   change u≠v ∧ c s(u,v)=k at H
   have he':k=j:=H.2.symm.trans he
   exact (by decide : (0:Nat)≠1) (congrArg Fin.val he')
 by_cases hmax:∀ v,G.degree v≤r
 · obtain ⟨S,hS,hi⟩:=h1 r hr G hmax hc
   exact (by have H:=ha S hi;omega)
 push_neg at hmax
 have hsum:(∑ v:Fin (r^2+1),G.degree v)≤r*(r^2+1):=by
   have H: (∑ v:Fin (r^2+1),G.degree v)=
     ((univ:Finset (Fin (r^2+1)×Fin (r^2+1))).filter (fun p=>p.1≠p.2∧c s(p.1,p.2)=k)).card:=by
     rw [card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type]
     apply sum_congr rfl
     intro v _
     rw [←card_neighborFinset_eq_degree,neighborFinset_eq_filter,card_eq_sum_ones,Finset.sum_filter]
   rw [H];exact hhi
 have hmin:∃ v,G.degree v<r:=by
   by_contra! H
   obtain ⟨x,hx⟩:=hmax
   have hstrict:(∑ v:Fin (r^2+1),r)<∑ v:Fin (r^2+1),G.degree v:=by
     apply sum_lt_sum
     · intro i _;exact H i
     · exact ⟨x,mem_univ _,hx⟩
   have hs:(∑ _v:Fin (r^2+1),r)=r*(r^2+1):=by simp [Nat.mul_comm]
   omega
 have hCore:=largeComponentCore G r (by omega) (by simp [pow_two]) ha hc
 apply hn
 apply h2 r hr c hlo hhi hmax hmin
 obtain ⟨C,B,hB,hcomp,hcard,hdeg⟩:=hCore
 refine ⟨C,B,hB,hcomp,hcard,?_⟩
 intro x hx
 let L:Finset (Fin (r^2+1)):=@Finset.filter _ (G.Adj x) (fun a=>Classical.propDecidable (G.Adj x a)) B
 have hL:r≤L.card:=hdeg x hx
 have he:L=B.filter (fun y=>x≠y∧c s(x,y)=k):=by
   ext y
   simp [L,G]
 change r≤(B.filter (fun y=>x≠y∧c s(x,y)=k)).card
 rw [←he]
 exact hL
end OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R3_H2_R1
