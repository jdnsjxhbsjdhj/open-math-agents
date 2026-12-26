import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Every vertex has degree four to six by the neighborhood support budget.
No three vertices can share a neighborhood, using the elementary R(3,4)
upper bound. Contract all equal neighborhoods in the twin-containing case: the
resulting twin-free maximal triangle-free core has nine to seventeen vertices,
with fibers of size one or two. Separate its classification from the twin-free
eighteen-vertex case. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_maximal_common :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y), ∃ z,P.Adj x z ∧ P.Adj y z := by
  have maximal_common (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y):∃ z,P.Adj x z ∧ P.Adj y z:=by
    classical
    obtain ⟨s,hx,hy,hX,hY⟩:=P.exists_of_maximal_cliqueFree_not_adj (n:=2) hm hne hn
    have hs:s.card=1:=by
      have h:=hX.card_eq
      rw [card_insert_of_notMem hx] at h
      omega
    obtain ⟨z,hz⟩:=card_pos.mp (show 0<s.card by omega)
    refine ⟨z,hX.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (fun he=>hx (he.symm ▸ hz)),hY.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (fun he=>hy (he.symm ▸ hz))⟩
  exact @maximal_common

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_countAdj_cross :
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  ∀ (P:SimpleGraph (Fin 18)) (A B:Finset (Fin 18)), (∑ u∈A,countAdj P B u)=∑ v∈B,countAdj P A v := by
  intro countAdj
  have countAdj_cross (P:SimpleGraph (Fin 18)) (A B:Finset (Fin 18)):
      (∑ u∈A,countAdj P B u)=∑ v∈B,countAdj P A v:=by
    classical
    calc
      _ = ∑ u∈A,∑ v∈B,if P.Adj u v then (1:Nat) else 0:=by
        apply Finset.sum_congr rfl
        intro u hu
        simp [countAdj,Finset.sum_boole]
      _ = ∑ v∈B,∑ u∈A,if P.Adj u v then (1:Nat) else 0:=Finset.sum_comm
      _ = _:=by
        apply Finset.sum_congr rfl
        intro v hv
        calc
          _=∑ u∈A,if P.Adj v u then (1:Nat) else 0:=by
            apply Finset.sum_congr rfl;intro u hu
            by_cases h:P.Adj u v
            · simp [h,h.symm]
            · have h':¬P.Adj v u:=fun ha=>h ha.symm
              simp [h,h']
          _=_:=by simp [countAdj,Finset.sum_boole]
  exact @countAdj_cross

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_first_degree_upper :
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
    (v:Fin 18), P.degree v ≤ 6 := by
  have first_degree_upper (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
      (v:Fin 18):P.degree v ≤ 6:=by
    classical
    have hI:P.IsIndepSet (P.neighborFinset v:Set (Fin 18)):=by
      simpa only [coe_neighborFinset] using P.isIndepSet_neighborSet_of_triangleFree ht v
    simpa only [card_neighborFinset_eq_degree] using hα _ hI
  exact @first_degree_upper

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_first_neighbor_support :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
    (v:Fin 18), (
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    (∀ x∈X,1≤(S.filter (P.Adj x)).card) ∧
    (∀ w∈S,((X.filter fun x=>S.filter (P.Adj x)={w})).card+S.card ≤ 7) ∧
    (∑ x∈X,(S.filter (P.Adj x)).card)≤5*S.card) := by
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  have maximal_common : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y), ∃ z,P.Adj x z ∧ P.Adj y z := @packed_maximal_common
  have countAdj_cross : ∀ (P:SimpleGraph (Fin 18)) (A B:Finset (Fin 18)), (∑ u∈A,countAdj P B u)=∑ v∈B,countAdj P A v := @packed_countAdj_cross
  have first_degree_upper : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
      (v:Fin 18), P.degree v ≤ 6 := @packed_first_degree_upper
  have first_neighbor_support (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
      (v:Fin 18) : (
      let S:=P.neighborFinset v
      let X:=univ\insert v S
      (∀ x∈X,1≤(S.filter (P.Adj x)).card) ∧
      (∀ w∈S,((X.filter fun x=>S.filter (P.Adj x)={w})).card+S.card ≤ 7) ∧
      (∑ x∈X,(S.filter (P.Adj x)).card)≤5*S.card) :=by
    classical
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    have hvS:v∉S:=by simp [S]
    have hI:P.IsIndepSet (S:Set (Fin 18)):=by
      simpa only [S,coe_neighborFinset] using P.isIndepSet_neighborSet_of_triangleFree hm.1 v
    have hx (x:Fin 18) (hx:x∈X):x≠v ∧ ¬P.Adj v x:=by
      have H: x∉insert v S:=(mem_sdiff.mp hx).2
      simpa [mem_insert,S,mem_neighborFinset] using H
    refine ⟨?_,?_,?_⟩
    · intro x h
      obtain ⟨hn,ha⟩:=hx x h
      obtain ⟨w,hvw,hxw⟩:=maximal_common P hm hn.symm ha
      exact card_pos.mpr ⟨w,mem_filter.mpr ⟨(P.mem_neighborFinset _ _).mpr hvw,hxw⟩⟩
    · intro w hw
      let T:=X.filter fun x=>S.filter (P.Adj x)={w}
      have hdis:Disjoint T (S.erase w):=by
        apply Finset.disjoint_left.mpr
        intro x ht hs
        exact (mem_sdiff.mp (mem_filter.mp ht).1).2 (mem_insert_of_mem (mem_erase.mp hs).2)
      have hT (x:Fin 18) (ht:x∈T):P.Adj w x:=by
        have H: w∈S.filter (P.Adj x):=by rw [(mem_filter.mp ht).2];simp
        exact (mem_filter.mp H).2.symm
      have hInd:P.IsIndepSet ((T∪S.erase w:Finset (Fin 18)):Set (Fin 18)):=by
        intro a ha b hb hne had
        rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with h'|h'
        · exact (P.isIndepSet_neighborSet_of_triangleFree hm.1 _ (hT a h) (hT b h') hne had)
        · have H:b∈S.filter (P.Adj a):=mem_filter.mpr ⟨(mem_erase.mp h').2,had⟩
          rw [(mem_filter.mp h).2] at H
          exact (mem_erase.mp h').1 (mem_singleton.mp H)
        · have H:a∈S.filter (P.Adj b):=mem_filter.mpr ⟨(mem_erase.mp h).2,had.symm⟩
          rw [(mem_filter.mp h').2] at H
          exact (mem_erase.mp h).1 (mem_singleton.mp H)
        · exact hI (mem_erase.mp h).2 (mem_erase.mp h').2 hne had
      have H:=hα _ hInd
      rw [card_union_of_disjoint hdis,card_erase_of_mem hw] at H
      change T.card+(S.card-1)≤6 at H
      change T.card+S.card≤7
      have hpos:0 < S.card:=card_pos.mpr ⟨w,hw⟩
      omega
    · change (∑ x∈X,countAdj P S x)≤5*S.card
      rw [countAdj_cross P X S]
      calc
        _ ≤ ∑ w∈S,(5:Nat) := ?_
        _ = _ := by simp [Nat.mul_comm]
      apply Finset.sum_le_sum
      intro w hw
      have hv:P.Adj w v:=((P.mem_neighborFinset _ _).mp hw).symm
      have hs:insert v (X.filter (P.Adj w))⊆P.neighborFinset w:=by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact (P.mem_neighborFinset _ _).mpr hv
        · exact (P.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
      have hvX:v∉X.filter (P.Adj w):=fun h=>(mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_self _ _)
      have H:=card_le_card hs
      rw [card_insert_of_notMem hvX,card_neighborFinset_eq_degree] at H
      have h6:=first_degree_upper P hm.1 hα w
      change (X.filter (P.Adj w)).card ≤ 5
      omega
  exact @first_neighbor_support

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_first_degree_lower :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
    (v:Fin 18), 4 ≤ P.degree v := by
  have first_neighbor_support : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
      (v:Fin 18), (
      let S:=P.neighborFinset v
      let X:=univ\insert v S
      (∀ x∈X,1≤(S.filter (P.Adj x)).card) ∧
      (∀ w∈S,((X.filter fun x=>S.filter (P.Adj x)={w})).card+S.card ≤ 7) ∧
      (∑ x∈X,(S.filter (P.Adj x)).card)≤5*S.card) := @packed_first_neighbor_support
  have first_degree_lower (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
      (v:Fin 18):4 ≤ P.degree v:=by
    classical
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    let ar (x:Fin 18):Nat:=(S.filter (P.Adj x)).card
    have hvS:v∉S:=by simp [S]
    have hSc:S.card=P.degree v:=card_neighborFinset_eq_degree P v
    have hX:X.card=17-S.card:=by
      unfold X;rw [card_sdiff_of_subset (subset_univ _),card_insert_of_notMem hvS,card_univ]
      simp
    obtain ⟨hpos,hfib,hbudget⟩:=first_neighbor_support P hm hα v
    change (∀ x∈X,1 ≤ ar x) at hpos
    change (∀ w∈S,((X.filter fun x=>S.filter (P.Adj x)={w})).card+S.card ≤ 7) at hfib
    change (∑ x∈X,ar x)≤5*S.card at hbudget
    by_contra! h
    have hSc3:S.card ≤ 3:=by omega
    have hsum:X.card≤∑ x∈X,ar x:=by
      calc
        _=∑ x∈X,(1:Nat):=by simp
        _ ≤ _:=sum_le_sum hpos
    have hS3:S.card=3:=by omega
    let L:=X.filter fun x=>ar x=1
    let H:=X\L
    have hLsub:L⊆X:=filter_subset _ _
    have hpart:L∪H=X:=union_sdiff_of_subset hLsub
    have hdis:Disjoint L H:=disjoint_sdiff
    have hcard:L.card+H.card=X.card:=by rw [←card_union_of_disjoint hdis,hpart]
    have hLsum:∑ x∈L,ar x=L.card:=by
      calc
        _=∑ x∈L,(1:Nat):=sum_congr rfl fun x hx=>(mem_filter.mp hx).2
        _=_:=by simp
    have hHsum:2*H.card≤∑ x∈H,ar x:=by
      calc
        _=∑ x∈H,(2:Nat):=by simp [Nat.mul_comm]
        _ ≤ _:=sum_le_sum fun x hx=>by
          have hp:=hpos x (mem_sdiff.mp hx).1
          have hn:ar x≠1:=fun he=>(mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
          omega
    rw [←hpart,sum_union hdis,hLsum] at hbudget
    have hLge:13 ≤ L.card:=by omega
    let T (w:Fin 18):Finset (Fin 18):=X.filter fun x=>S.filter (P.Adj x)={w}
    have hcover:L⊆S.biUnion T:=by
      intro x hx
      obtain ⟨w,hw⟩:=card_eq_one.mp (mem_filter.mp hx).2
      have hwS:w∈S:=(mem_filter.mp (show w∈S.filter (P.Adj x) by rw [hw];simp)).1
      exact mem_biUnion.mpr ⟨w,hwS,mem_filter.mpr ⟨(mem_filter.mp hx).1,hw⟩⟩
    have hTsum:∑ w∈S,(T w).card ≤ 12:=by
      calc
        _≤∑ w∈S,(4:Nat):=sum_le_sum fun w hw=>by have H:=hfib w hw;change (T w).card+S.card ≤ 7 at H;omega
        _=_:=by simp [hS3]
    have hLle: L.card ≤ 12:=(card_le_card hcover).trans ((card_biUnion_le).trans hTsum)
    omega
  exact @first_degree_lower

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_first_ramsey3 :
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (A:Finset (Fin 18)) (hA:6≤A.card), ∃ B⊆A,B.card=3 ∧ P.IsIndepSet (B:Set (Fin 18)) := by
  have first_ramsey3 (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (A:Finset (Fin 18)) (hA:6≤A.card):
      ∃ B⊆A,B.card=3 ∧ P.IsIndepSet (B:Set (Fin 18)):=by
    classical
    obtain ⟨v,hv⟩:=card_pos.mp (show 0<A.card by omega)
    let N:=A.filter (P.Adj v)
    by_cases hN:3≤N.card
    · obtain ⟨B,hBN,hB⟩:=exists_subset_card_eq hN
      refine ⟨B,hBN.trans (filter_subset _ _),hB,?_⟩
      exact (P.isIndepSet_neighborSet_of_triangleFree ht v).mono (fun x hx=>(mem_filter.mp (hBN hx)).2)
    let C:=A\insert v N
    have hvN:v∉N:=fun h=>P.irrefl (mem_filter.mp h).2
    have hsub:insert v N⊆A:=insert_subset hv (filter_subset _ _)
    have hc:3≤C.card:=by
      rw [show C=A\insert v N from rfl,card_sdiff_of_subset hsub,card_insert_of_notMem hvN]
      omega
    obtain ⟨D,hDC,hD⟩:=exists_subset_card_eq hc
    have hnon:∃ x∈D,∃ y∈D,x≠y ∧ ¬P.Adj x y:=by
      by_contra! h
      exact ht D ⟨(by
        intro x hx y hy hne
        exact h x hx y hy hne),hD⟩
    obtain ⟨x,hx,y,hy,hne,hna⟩:=hnon
    have hxC:=hDC hx
    have hyC:=hDC hy
    have hxA: x∈A:=(mem_sdiff.mp hxC).1
    have hyA: y∈A:=(mem_sdiff.mp hyC).1
    have hxv:x≠v:=fun he=>(mem_sdiff.mp hxC).2 (he.symm ▸ mem_insert_self _ _)
    have hyv:y≠v:=fun he=>(mem_sdiff.mp hyC).2 (he.symm ▸ mem_insert_self _ _)
    have hnx:¬P.Adj v x:=fun ha=>(mem_sdiff.mp hxC).2 (mem_insert_of_mem (mem_filter.mpr ⟨hxA,ha⟩))
    have hny:¬P.Adj v y:=fun ha=>(mem_sdiff.mp hyC).2 (mem_insert_of_mem (mem_filter.mpr ⟨hyA,ha⟩))
    refine ⟨{v,x,y},insert_subset hv (insert_subset hxA (singleton_subset_iff.mpr hyA)),?_,?_⟩
    · simp [hxv.symm,hyv.symm,hne]
    · intro a ha b hb hab had
      simp only [mem_coe,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
      all_goals first | exact hab rfl | exact hnx had | exact hnx had.symm | exact hny had | exact hny had.symm | exact hna had | exact hna had.symm
  exact @first_ramsey3

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_first_ramsey4 :
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (A:Finset (Fin 18)) (hA:9≤A.card), ∃ B⊆A,B.card=4 ∧ P.IsIndepSet (B:Set (Fin 18)) := by
  have first_ramsey3 : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (A:Finset (Fin 18)) (hA:6≤A.card), ∃ B⊆A,B.card=3 ∧ P.IsIndepSet (B:Set (Fin 18)) := @packed_first_ramsey3
  have first_ramsey4 (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (A:Finset (Fin 18)) (hA:9≤A.card):
      ∃ B⊆A,B.card=4 ∧ P.IsIndepSet (B:Set (Fin 18)):=by
    classical
    obtain ⟨C,hCA,hC⟩:=exists_subset_card_eq hA
    by_cases hbig:∃ v∈C,4≤(C.filter (P.Adj v)).card
    · obtain ⟨v,hv,hN⟩:=hbig
      obtain ⟨B,hBN,hB⟩:=exists_subset_card_eq hN
      exact ⟨B,hBN.trans ((filter_subset _ _).trans hCA),hB,
        (P.isIndepSet_neighborSet_of_triangleFree ht v).mono (fun x hx=>(mem_filter.mp (hBN hx)).2)⟩
    by_cases hsmall:∃ v∈C,(C.filter (P.Adj v)).card≤2
    · obtain ⟨v,hv,hN⟩:=hsmall
      let D:=C\insert v (C.filter (P.Adj v))
      have hvN:v∉C.filter (P.Adj v):=fun h=>P.irrefl (mem_filter.mp h).2
      have hsub:insert v (C.filter (P.Adj v))⊆C:=insert_subset hv (filter_subset _ _)
      have hD:6≤D.card:=by rw [show D=C\insert v (C.filter (P.Adj v)) from rfl,card_sdiff_of_subset hsub,card_insert_of_notMem hvN,hC];omega
      obtain ⟨B,hBD,hB,hI⟩:=first_ramsey3 P ht D hD
      have hvB:v∉B:=fun h=>(mem_sdiff.mp (hBD h)).2 (mem_insert_self _ _)
      have hBsub:B⊆C:=hBD.trans sdiff_subset
      have hno (x:Fin 18) (hx:x∈B):¬P.Adj v x:=fun ha=>(mem_sdiff.mp (hBD hx)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hBsub hx,ha⟩))
      refine ⟨insert v B,(insert_subset hv hBsub).trans hCA,by rw [card_insert_of_notMem hvB,hB],?_⟩
      intro x hx y hy hne had
      change x∈insert v B at hx
      change y∈insert v B at hy
      rcases mem_insert.mp hx with hx|hx <;> rcases mem_insert.mp hy with hy|hy
      · exact hne (hx.trans hy.symm)
      · exact hno _ hy (by simpa only [hx] using had)
      · exact hno _ hx (by simpa only [hy] using had.symm)
      · exact hI hx hy hne had
    push Not at hbig hsmall
    have hreg (v:Fin 18) (hv:v∈C):(C.filter (P.Adj v)).card=3:=by
      have h1:=hbig v hv
      have h2:=hsmall v hv
      omega
    let Q:=P.induce (C:Set (Fin 18))
    have hq (v:C):Q.degree v=3:=by
      have he: (Q.neighborFinset v).map ⟨Subtype.val,Subtype.val_injective⟩=C.filter (P.Adj v.val):=by
        ext x
        simp only [mem_map,mem_neighborFinset,mem_filter]
        constructor
        · rintro ⟨z,hz,rfl⟩
          exact ⟨z.property,hz⟩
        · rintro ⟨hx,ha⟩
          exact ⟨⟨x,hx⟩,ha,rfl⟩
      have H:=congrArg Finset.card he
      rw [card_map,card_neighborFinset_eq_degree,hreg _ v.property] at H
      exact H
    have H:=Q.sum_degrees_eq_twice_card_edges
    have hh:(∑ v:C,Q.degree v)=27:=by
      simp [hq,hC]
    change (∑ v:C,Q.degree v)=2*Q.edgeFinset.card at H
    rw [hh] at H
    omega
  exact @first_ramsey4

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_no_triple_twins :
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card≤6)
    (u v w:Fin 18) (huv:u≠v) (huw:u≠w) (hvw:v≠w)
    (hv:∀ x,P.Adj u x↔P.Adj v x) (hw:∀ x,P.Adj u x↔P.Adj w x), False := by
  have first_degree_upper : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
      (v:Fin 18), P.degree v ≤ 6 := @packed_first_degree_upper
  have first_ramsey4 : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (A:Finset (Fin 18)) (hA:9≤A.card), ∃ B⊆A,B.card=4 ∧ P.IsIndepSet (B:Set (Fin 18)) := @packed_first_ramsey4
  have no_triple_twins (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card≤6)
      (u v w:Fin 18) (huv:u≠v) (huw:u≠w) (hvw:v≠w)
      (hv:∀ x,P.Adj u x↔P.Adj v x) (hw:∀ x,P.Adj u x↔P.Adj w x):False:=by
    classical
    let T:Finset (Fin 18):={u,v,w}
    have hT:T.card=3:=by simp [T,huv,huw,hvw]
    let N:=P.neighborFinset u
    have hN:N.card≤6:=by rw [show N=P.neighborFinset u from rfl,card_neighborFinset_eq_degree];exact first_degree_upper P ht hα u
    have hdis:Disjoint T N:=by
      apply Finset.disjoint_left.mpr
      intro x hx hxN
      have had:P.Adj u x:=(P.mem_neighborFinset _ _).mp hxN
      simp only [T,mem_insert,mem_singleton] at hx
      rcases hx with hx|hx|hx
      · exact P.irrefl (by simpa only [hx] using had)
      · exact P.irrefl ((hv v).mp (by simpa only [hx] using had))
      · exact P.irrefl ((hw w).mp (by simpa only [hx] using had))
    let X:=univ\(T∪N)
    have hX:9≤X.card:=by
      rw [show X=univ\(T∪N) from rfl,card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hdis,hT,card_univ]
      simp
      omega
    obtain ⟨B,hBX,hB,hI⟩:=first_ramsey4 P ht X hX
    have hd:Disjoint T B:=by
      apply Finset.disjoint_left.mpr
      intro x hx hxB
      exact (mem_sdiff.mp (hBX hxB)).2 (mem_union_left _ hx)
    have hno (x:Fin 18) (hx:x∈T) (y:Fin 18) (hy:y∈B):¬P.Adj x y:=by
      have hn:y∉N:=fun h=>(mem_sdiff.mp (hBX hy)).2 (mem_union_right _ h)
      have hna:¬P.Adj u y:=fun h=>hn ((P.mem_neighborFinset _ _).mpr h)
      simp only [T,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact hna
      · exact fun h=>hna ((hv _).mpr h)
      · exact fun h=>hna ((hw _).mpr h)
    have hTI:P.IsIndepSet (T:Set (Fin 18)):=by
      intro x hx y hy hne had
      have hyn:y∉N:=fun h=>Finset.disjoint_left.mp hdis hy h
      have hyu:¬P.Adj u y:=fun h=>hyn ((P.mem_neighborFinset _ _).mpr h)
      simp only [T,mem_coe,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact hyu had
      · exact hyu ((hv _).mpr had)
      · exact hyu ((hw _).mpr had)
    have hJ:P.IsIndepSet ((T∪B:Finset (Fin 18)):Set (Fin 18)):=by
      intro a ha b hb hne had
      rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with h'|h'
      · exact hTI h h' hne had
      · exact hno _ h _ h' had
      · exact hno _ h' _ h had.symm
      · exact hI h h' hne had
    have H:=hα _ hJ
    rw [card_union_of_disjoint hd,hT,hB] at H
    omega
  exact @no_triple_twins

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_first_twin_quotient :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card≤6)
    (htwin:∃ u v:Fin 18,u≠v ∧ ∀ x,P.Adj u x↔P.Adj v x), ∃ (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n),
      9≤n ∧ n≤17 ∧ Function.Surjective f ∧
      (∀ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2) ∧
      (∀ i j:Fin n,(∀ k,Q.Adj i k↔Q.Adj j k) → i=j) ∧
      Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q ∧
      P=Q.comap f := by
  have maximal_common : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y), ∃ z,P.Adj x z ∧ P.Adj y z := @packed_maximal_common
  have no_triple_twins : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card≤6)
      (u v w:Fin 18) (huv:u≠v) (huw:u≠w) (hvw:v≠w)
      (hv:∀ x,P.Adj u x↔P.Adj v x) (hw:∀ x,P.Adj u x↔P.Adj w x), False := @packed_no_triple_twins
  have first_twin_quotient (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card≤6)
      (htwin:∃ u v:Fin 18,u≠v ∧ ∀ x,P.Adj u x↔P.Adj v x):
      ∃ (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n),
        9≤n ∧ n≤17 ∧ Function.Surjective f ∧
        (∀ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2) ∧
        (∀ i j:Fin n,(∀ k,Q.Adj i k↔Q.Adj j k) → i=j) ∧
        Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q ∧
        P=Q.comap f:=by
    classical
    let r (x:Fin 18):Fin 18→Bool:=fun y=>decide (P.Adj x y)
    let R:=univ.image r
    let n:=R.card
    let e:Fin n≃R:=Fintype.equivOfCardEq (by simp [n])
    let f (x:Fin 18):Fin n:=e.symm ⟨r x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
    have hrex (i:Fin n):∃ x:Fin 18,r x=(e i).val:=by
      obtain ⟨x,_,hx⟩:=mem_image.mp (e i).property
      exact ⟨x,hx⟩
    let g (i:Fin n):Fin 18:=Classical.choose (hrex i)
    have hg (i:Fin n):r (g i)=(e i).val:=Classical.choose_spec (hrex i)
    have hfe (x:Fin 18):(e (f x)).val=r x:=by simp [f]
    have hfg (i:Fin n):f (g i)=i:=by
      apply e.injective
      exact Subtype.ext ((hfe _).trans (hg i))
    have hsurj:Function.Surjective f:=fun i=>⟨g i,hfg i⟩
    have hginj:Function.Injective g:=fun i j h=>by rw [←hfg i,←hfg j,h]
    have hrows (x y:Fin 18):f x=f y↔∀ z,P.Adj x z↔P.Adj y z:=by
      constructor
      · intro he z
        have hh:r x=r y:=(hfe x).symm.trans ((congrArg (fun i=>(e i).val) he).trans (hfe y))
        have hz:=congrFun hh z
        exact decide_eq_decide.mp hz
      · intro h
        apply e.injective
        apply Subtype.ext
        rw [hfe,hfe]
        funext z
        exact decide_eq_decide.mpr (h z)
    have hrowg (x:Fin 18) (z:Fin 18):P.Adj x z↔P.Adj (g (f x)) z:=
      (hrows _ _).mp (hfg (f x)).symm z
    let Q:=P.comap g
    have hAdj (x y:Fin 18):P.Adj x y↔Q.Adj (f x) (f y):=by
      change _↔P.Adj (g (f x)) (g (f y))
      rw [hrowg x y,P.adj_comm (g (f x)) y,hrowg y (g (f x)),P.adj_comm]
    have ht:Q.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=P) (⟨g,hginj⟩:Fin n↪Fin 18)).isContained hm.1
    have hQmax:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q:=by
      refine ⟨ht,?_⟩
      intro D hD hle
      intro i j hij
      by_contra hna
      have hne:i≠j:=hij.ne
      have hn':¬P.Adj (g i) (g j):=hna
      obtain ⟨w,hiw,hjw⟩:=maximal_common P hm (hginj.ne hne) hn'
      have hiw':Q.Adj i (f w):=by simpa only [hfg] using (hAdj (g i) w).mp hiw
      have hjw':Q.Adj j (f w):=by simpa only [hfg] using (hAdj (g j) w).mp hjw
      exact D.isIndepSet_neighborSet_of_triangleFree hD (f w) (hle hiw').symm (hle hjw').symm hne hij
    have hQtf (i j:Fin n) (h:∀ k,Q.Adj i k↔Q.Adj j k):i=j:=by
      have hh:∀ x,P.Adj (g i) x↔P.Adj (g j) x:=by
        intro x
        rw [hAdj (g i) x,hAdj (g j) x,hfg,hfg]
        exact h _
      have heq: f (g i)=f (g j):=(hrows _ _).mpr hh
      simpa only [hfg] using heq
    have hfib (z:Fin n):((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2:=by
      by_contra! h
      obtain ⟨T,hTsub,hT⟩:=exists_subset_card_eq (show 3≤((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card by omega)
      let t:Fin 3≃T:=Fintype.equivOfCardEq (by simp [hT])
      have htq (i:Fin 3):f (t i).val=z:=(mem_filter.mp (hTsub (t i).property)).2
      have hi (i j:Fin 3) (hne:i≠j):(t i).val≠(t j).val:=fun h=>hne (t.injective (Subtype.ext h))
      exact no_triple_twins P hm.1 hα (t 0).val (t 1).val (t 2).val (hi 0 1 (by decide)) (hi 0 2 (by decide)) (hi 1 2 (by decide))
        ((hrows _ _).mp ((htq 0).trans (htq 1).symm)) ((hrows _ _).mp ((htq 0).trans (htq 2).symm))
    have hlow:9≤n:=by
      have hc:18=∑ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card:=by
        simpa using (card_eq_sum_card_fiberwise (f:=f) (s:=(univ:Finset (Fin 18))) (t:=(univ:Finset (Fin n))) (by simp))
      have H:(∑ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card)≤∑ _z:Fin n,(2:Nat):=
        sum_le_sum (fun z _=>hfib z)
      simp at H
      omega
    have hhigh:n≤17:=by
      have hc:n≤18:=by
        change R.card≤18
        exact (card_image_le).trans (by simp)
      by_contra! h
      have heq:n=18:=by omega
      have hinj:Function.Injective f:=by
        apply (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [heq]))).mpr
        exact hsurj
      obtain ⟨u,v,hne,he⟩:=htwin
      exact hne (hinj ((hrows _ _).mpr he))
    refine ⟨n,Q,f,hlow,hhigh,hsurj,hfib,hQtf,hQmax,?_⟩
    ext x y
    exact hAdj x y
  exact @first_twin_quotient
def H1 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →
  (∀ v, 4 ≤ P.degree v ∧ P.degree v ≤ 6) →
  (∀ u v, (∀ x, P.Adj u x ↔ P.Adj v x) → u=v) →
  ∃ q∈([0x9a056606c244428c22514a45243c0186141121,0x1026c0193542ab0d45282965528b8020808400c,0x46194a2564640e115266142d14dc0303122121] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true
def H2 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ n : ℕ, 9 ≤ n → n ≤ 17 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2) →
  let P := Q.comap f
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →
  (∀ v, 4 ≤ P.degree v ∧ P.degree v ≤ 6) →
  ∃ q∈([0x1613219570c23d09828633c808844428445a08,0xc0f2319864a06d0398f31f07a00202020e100,0x6660a6524b512c8698694cd33380408006121,0x25d01ad04bc0d730eb0e922b0ba050a100001,0x3099309660d38332401803482130660c084033,0x1f80005c20d822c319258e29a001060971a0cf2] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  classical
  have first_degree_upper : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
      (v:Fin 18), P.degree v ≤ 6 := @packed_first_degree_upper
  have first_degree_lower : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
      (v:Fin 18), 4 ≤ P.degree v := @packed_first_degree_lower
  have first_twin_quotient : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card≤6)
      (htwin:∃ u v:Fin 18,u≠v ∧ ∀ x,P.Adj u x↔P.Adj v x), ∃ (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n),
        9≤n ∧ n≤17 ∧ Function.Surjective f ∧
        (∀ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2) ∧
        (∀ i j:Fin n,(∀ k,Q.Adj i k↔Q.Adj j k) → i=j) ∧
        Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q ∧
        P=Q.comap f := @packed_first_twin_quotient
  intro h1 h2 P hm hn hα
  have hdeg : ∀ v,4≤P.degree v ∧ P.degree v≤6:=fun v=>⟨first_degree_lower P hm hα v,first_degree_upper P hm.1 hα v⟩
  by_cases ht : ∃ u v:Fin 18,u≠v ∧ ∀ x,P.Adj u x↔P.Adj v x
  · obtain ⟨n,Q,f,hlo,hhi,hsurj,hfib,htf,hQ,heq⟩:=first_twin_quotient P hm hα ht
    rw [heq] at hm hn hα hdeg ⊢
    obtain ⟨q,hq,e,he⟩:=h2 n hlo hhi Q hQ htf f hsurj hfib hm hn hα hdeg
    have hsub : ([0x1613219570c23d09828633c808844428445a08, 0xc0f2319864a06d0398f31f07a00202020e100, 0x6660a6524b512c8698694cd33380408006121, 0x25d01ad04bc0d730eb0e922b0ba050a100001, 0x3099309660d38332401803482130660c084033, 0x1f80005c20d822c319258e29a001060971a0cf2] : List Nat).Sublist [0x1613219570c23d09828633c808844428445a08, 0x9a056606c244428c22514a45243c0186141121, 0x1026c0193542ab0d45282965528b8020808400c, 0xc0f2319864a06d0398f31f07a00202020e100, 0x6660a6524b512c8698694cd33380408006121, 0x25d01ad04bc0d730eb0e922b0ba050a100001, 0x3099309660d38332401803482130660c084033, 0x46194a2564640e115266142d14dc0303122121, 0x1f80005c20d822c319258e29a001060971a0cf2] := by decide
    exact ⟨q,hsub.subset hq,e,he⟩
  · have htf : ∀ u v,(∀ x,P.Adj u x↔P.Adj v x)→u=v:=by
      intro u v h
      by_contra hne
      exact ht ⟨u,v,hne,h⟩
    obtain ⟨q,hq,e,he⟩:=h1 P hm hn hα hdeg htf
    have hsub : ([0x9a056606c244428c22514a45243c0186141121, 0x1026c0193542ab0d45282965528b8020808400c, 0x46194a2564640e115266142d14dc0303122121] : List Nat).Sublist [0x1613219570c23d09828633c808844428445a08, 0x9a056606c244428c22514a45243c0186141121, 0x1026c0193542ab0d45282965528b8020808400c, 0xc0f2319864a06d0398f31f07a00202020e100, 0x6660a6524b512c8698694cd33380408006121, 0x25d01ad04bc0d730eb0e922b0ba050a100001, 0x3099309660d38332401803482130660c084033, 0x46194a2564640e115266142d14dc0303122121, 0x1f80005c20d822c319258e29a001060971a0cf2] := by decide
    exact ⟨q,hsub.subset hq,e,he⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
