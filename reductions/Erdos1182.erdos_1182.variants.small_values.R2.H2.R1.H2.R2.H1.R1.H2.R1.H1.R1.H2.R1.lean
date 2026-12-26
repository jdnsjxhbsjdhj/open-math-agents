import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! The twin-free quotient has positive weights one or two, total weight 18,
weighted independence at most six and weighted degrees four to six.
Nine classes are impossible because all would have weight two. Ten classes
are impossible by a doubled-neighborhood counting argument. Eleven classes
would contain seven doubled and four single classes; the separate finite
seven-vertex mandatory-support lemma forces one doubled vertex to meet all
four single classes and at least two double classes, violating degree six.
The remaining two graph hypotheses concern at least five doubled classes
(12 or 13 core vertices), or at most four doubled classes (14 to 17 vertices).
The finite lemma is separated for independent verification. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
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
set_option maxRecDepth 20000 in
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
set_option maxRecDepth 20000 in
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
set_option maxRecDepth 20000 in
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
set_option maxRecDepth 20000 in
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
set_option maxRecDepth 20000 in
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
set_option maxRecDepth 20000 in
theorem core_ramsey3 (n:Nat) (P:SimpleGraph (Fin n)) (ht:P.CliqueFree 3)
    (A:Finset (Fin n)) (hA:6≤A.card):
    ∃ B⊆A,B.card=3 ∧ P.IsIndepSet (B:Set (Fin n)):=by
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

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem coreWeightFacts (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n)
    (hsurj:Function.Surjective f)
    (hfib:∀ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2)
    (hα:∀ A:Finset (Fin 18),(Q.comap f).IsIndepSet (A:Set (Fin 18))→A.card≤6)
    (hdeg:∀ v,4≤(Q.comap f).degree v ∧ (Q.comap f).degree v≤6):
    let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
    (∀ i,1≤w i ∧ w i≤2) ∧ (∑ i:Fin n,w i)=18 ∧
    (∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6) ∧
    (∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6):=by
  classical
  let P:=Q.comap f
  let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    obtain ⟨x,hx⟩:=hsurj i
    exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,hfib i⟩
  · simpa [w] using (card_eq_sum_card_fiberwise (f:=f) (s:=(univ:Finset (Fin 18))) (t:=(univ:Finset (Fin n))) (by simp)).symm
  · intro A ha
    let T:Finset (Fin 18):=univ.filter fun x=>f x∈A
    have hcard:(∑ i∈A,w i)=T.card:=sum_card_fiberwise_eq_card_filter univ A f
    have hI:P.IsIndepSet (T:Set (Fin 18)):=by
      intro x hx y hy hne had
      have hxy:Q.Adj (f x) (f y):=had
      exact ha (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy.ne hxy
    exact hcard.trans_le (hα _ hI)
  · intro i
    obtain ⟨x,hx⟩:=hsurj i
    let T:Finset (Fin 18):=univ.filter fun y=>f y∈Q.neighborFinset i
    have hcard:(∑ j∈Q.neighborFinset i,w j)=T.card:=sum_card_fiberwise_eq_card_filter univ _ f
    have he:T=P.neighborFinset x:=by
      ext y
      simp only [T,mem_filter,mem_univ,true_and,mem_neighborFinset,P,comap_adj,hx]
    rw [hcard,he,card_neighborFinset_eq_degree]
    exact hdeg x

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem coreClassCounts (n:Nat) (w:Fin n→Nat) (hw:∀ i,1≤w i ∧ w i≤2)
    (hsum:∑ i:Fin n,w i=18):
    let D:Finset (Fin n):=univ.filter fun i=>w i=2
    let C:Finset (Fin n):=univ.filter fun i=>w i=1
    D.card=18-n ∧ C.card=2*n-18 ∧ Disjoint D C:=by
  classical
  let D:Finset (Fin n):=univ.filter fun i=>w i=2
  let C:Finset (Fin n):=univ.filter fun i=>w i=1
  have hd:Disjoint D C:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h2: w x=2:=(mem_filter.mp hx).2
    have h1: w x=1:=(mem_filter.mp hy).2
    omega
  have hp:D∪C=univ:=by
    ext i
    simp only [D,C,mem_union,mem_filter,mem_univ,true_and,iff_true]
    have hh:=hw i
    omega
  have hc:D.card+C.card=n:=by rw [←card_union_of_disjoint hd,hp,card_univ];simp
  have hD:∑ i∈D,w i=2*D.card:=by
    calc
      _=∑ i∈D,(2:Nat):=sum_congr rfl fun i hi=>(mem_filter.mp hi).2
      _=_:=by simp [Nat.mul_comm]
  have hC:∑ i∈C,w i=C.card:=by
    calc
      _=∑ i∈C,(1:Nat):=sum_congr rfl fun i hi=>(mem_filter.mp hi).2
      _=_:=by simp
  rw [←hp,sum_union hd,hD,hC] at hsum
  change D.card=18-n ∧ C.card=2*n-18 ∧ Disjoint D C
  exact ⟨by omega,by omega,hd⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem coreDoubleAlpha (n:Nat) (Q:SimpleGraph (Fin n)) (w:Fin n→Nat)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6)
    (D:Finset (Fin n)) (hD:∀ i∈D,w i=2):
    ∀ A⊆D,Q.IsIndepSet (A:Set (Fin n))→A.card≤3:=by
  intro A hAD hI
  have h:=hα A hI
  have he:∑ i∈A,w i=2*A.card:=by
    calc
      _=∑ i∈A,(2:Nat):=sum_congr rfl fun i hi=>hD i (hAD hi)
      _=_:=by simp [Nat.mul_comm]
  rw [he] at h
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem coreDoubleDegree (n:Nat) (Q:SimpleGraph (Fin n)) (w:Fin n→Nat)
    (hdeg:∀ i,(∑ j∈Q.neighborFinset i,w j)≤6)
    (D C:Finset (Fin n)) (hD:∀ i∈D,w i=2) (hC:∀ i∈C,w i=1)
    (hd:Disjoint D C):
    ∀ v,2*(D.filter (Q.Adj v)).card+(C.filter (Q.Adj v)).card≤6:=by
  classical
  intro v
  let T:=D.filter (Q.Adj v)
  let U:=C.filter (Q.Adj v)
  have hT:∑ i∈T,w i=2*T.card:=by
    calc
      _=∑ i∈T,(2:Nat):=sum_congr rfl fun i hi=>hD i (mem_filter.mp hi).1
      _=_:=by simp [Nat.mul_comm]
  have hU:∑ i∈U,w i=U.card:=by
    calc
      _=∑ i∈U,(1:Nat):=sum_congr rfl fun i hi=>hC i (mem_filter.mp hi).1
      _=_:=by simp
  have hds:Disjoint T U:=hd.mono (filter_subset _ _) (filter_subset _ _)
  have hsub:T∪U⊆Q.neighborFinset v:=by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact (Q.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
    · exact (Q.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
  have H:=sum_le_sum_of_subset_of_nonneg hsub (fun i hi hni=>Nat.zero_le (w i))
  rw [sum_union hds,hT,hU] at H
  exact H.trans (hdeg v)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem coreSingleComplement (n:Nat) (Q:SimpleGraph (Fin n)) (w:Fin n→Nat)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6)
    (D:Finset (Fin n)) (hD:∀ i∈D,w i=2)
    (v:Fin n) (hv:w v=1):
    ∀ A⊆D\(D.filter (Q.Adj v)),Q.IsIndepSet (A:Set (Fin n))→A.card≤2:=by
  classical
  intro A hA hI
  have hvA:v∉A:=fun h=>by have he:=hD v (mem_sdiff.mp (hA h)).1;omega
  have hno (x:Fin n) (hx:x∈A):¬Q.Adj v x:=fun ha=>(mem_sdiff.mp (hA hx)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hA hx)).1,ha⟩)
  have hI':Q.IsIndepSet ((insert v A:Finset (Fin n)):Set (Fin n)):=by
    intro x hx y hy hne had
    change x∈insert v A at hx
    change y∈insert v A at hy
    simp only [mem_insert] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact hne rfl
    · exact hno _ hy had
    · exact hno _ hx had.symm
    · exact hI hx hy hne had
  have H:=hα _ hI'
  rw [sum_insert hvA,hv] at H
  have he:∑ i∈A,w i=2*A.card:=by
    calc
      _=∑ i∈A,(2:Nat):=sum_congr rfl fun i hi=>hD i (mem_sdiff.mp (hA hi)).1
      _=_:=by simp [Nat.mul_comm]
  rw [he] at H
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem core_indep2 (n:Nat) (Q:SimpleGraph (Fin n)) (ht:Q.CliqueFree 3)
    (A:Finset (Fin n)) (hA:3≤A.card):∃ B⊆A,B.card=2 ∧ Q.IsIndepSet (B:Set (Fin n)):=by
  classical
  obtain ⟨T,hTA,hT⟩:=exists_subset_card_eq hA
  have hnon:∃ x∈T,∃ y∈T,x≠y ∧ ¬Q.Adj x y:=by
    by_contra! h
    exact ht T ⟨(by intro x hx y hy hne;exact h x hx y hy hne),hT⟩
  obtain ⟨x,hx,y,hy,hne,hna⟩:=hnon
  refine ⟨{x,y},(insert_subset hx (singleton_subset_iff.mpr hy)).trans hTA,card_pair hne,?_⟩
  intro a ha b hb hab had
  simp only [mem_coe,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  all_goals first | exact hab rfl | exact hna had | exact hna had.symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem coreLocalMin (n k r:Nat) (Q:SimpleGraph (Fin n))
    (S:Finset (Fin n))
    (hRam:∀ T:Finset (Fin n),r≤T.card→∃ U⊆T,U.card=k ∧ Q.IsIndepSet (U:Set (Fin n)))
    (hα:∀ A⊆S,Q.IsIndepSet (A:Set (Fin n))→A.card≤k)
    (v:Fin n) (hv:v∈S):S.card≤r+(S.filter (Q.Adj v)).card:=by
  classical
  let T:=S\insert v (S.filter (Q.Adj v))
  have hvN:v∉S.filter (Q.Adj v):=fun h=>Q.irrefl (mem_filter.mp h).2
  have hsub:insert v (S.filter (Q.Adj v))⊆S:=insert_subset hv (filter_subset _ _)
  by_contra! h
  have hT:r≤T.card:=by
    rw [show T=S\insert v (S.filter (Q.Adj v)) from rfl,card_sdiff_of_subset hsub,card_insert_of_notMem hvN]
    omega
  obtain ⟨U,hUT,hU,hI⟩:=hRam T hT
  have hvU:v∉U:=fun h=>(mem_sdiff.mp (hUT h)).2 (mem_insert_self _ _)
  have hUS:U⊆S:=hUT.trans sdiff_subset
  have hno (u:Fin n) (hu:u∈U):¬Q.Adj v u:=fun ha=>(mem_sdiff.mp (hUT hu)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hUS hu,ha⟩))
  have hI':Q.IsIndepSet ((insert v U:Finset (Fin n)):Set (Fin n)):=by
    intro x hx y hy hne had
    change x∈insert v U at hx
    change y∈insert v U at hy
    simp only [mem_insert] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact hne rfl
    · exact hno _ hy had
    · exact hno _ hx had.symm
    · exact hI hx hy hne had
  have H:=hα _ (insert_subset hv hUS) hI'
  rw [card_insert_of_notMem hvU,hU] at H
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem coreCross (n:Nat) (Q:SimpleGraph (Fin n)) (A B:Finset (Fin n)):
    (∑ u∈A,(B.filter (Q.Adj u)).card)=∑ v∈B,(A.filter (Q.Adj v)).card:=by
  classical
  calc
    _ = ∑ u∈A,∑ v∈B,if Q.Adj u v then (1:Nat) else 0:=by
      apply sum_congr rfl
      intro u hu
      simp [Finset.sum_boole]
    _ = ∑ v∈B,∑ u∈A,if Q.Adj u v then (1:Nat) else 0:=sum_comm
    _ = _:=by
      apply sum_congr rfl
      intro v hv
      calc
        _=∑ u∈A,if Q.Adj v u then (1:Nat) else 0:=sum_congr rfl fun u hu=>by simp [Q.adj_comm]
        _=_:=by simp [Finset.sum_boole]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem coreTenImpossible (n:Nat) (Q:SimpleGraph (Fin n)) (w:Fin n→Nat)
    (hn:n=10) (ht:Q.CliqueFree 3)
    (hw:∀ i,1≤w i ∧ w i≤2) (hsum:∑ i:Fin n,w i=18)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6)
    (hdeg:∀ i,(∑ j∈Q.neighborFinset i,w j)≤6):False:=by
  classical
  let D:Finset (Fin n):=univ.filter fun i=>w i=2
  let C:Finset (Fin n):=univ.filter fun i=>w i=1
  obtain ⟨hD0,hC0,hDC⟩:=coreClassCounts n w hw hsum
  change D.card=18-n at hD0
  change C.card=2*n-18 at hC0
  change Disjoint D C at hDC
  have hD:D.card=8:=by omega
  have hC:C.card=2:=by omega
  have hDw:∀ i∈D,w i=2:=fun i hi=>(mem_filter.mp hi).2
  have hCw:∀ i∈C,w i=1:=fun i hi=>(mem_filter.mp hi).2
  have hDα:=coreDoubleAlpha n Q w hα D hDw
  have hcap:=coreDoubleDegree n Q w hdeg D C hDw hCw hDC
  obtain ⟨v,hv⟩:=card_pos.mp (show 0<C.card by omega)
  let A:=D.filter (Q.Adj v)
  let B:=D\A
  have hAD:A⊆D:=filter_subset _ _
  have hBD:B⊆D:=sdiff_subset
  have hdis:Disjoint A B:=disjoint_sdiff
  have hpart:A∪B=D:=union_sdiff_of_subset hAD
  have hcard:A.card+B.card=D.card:=by rw [←card_union_of_disjoint hdis,hpart]
  have hAupper:A.card≤3:=by have H:=hcap v;change 2*A.card+(C.filter (Q.Adj v)).card≤6 at H;omega
  have hBα:=coreSingleComplement n Q w hα D hDw v (hCw _ hv)
  change ∀ T⊆B,Q.IsIndepSet (T:Set (Fin n))→T.card≤2 at hBα
  have hBupper:B.card≤5:=by
    by_contra! h
    obtain ⟨T,hTB,hT,hI⟩:=core_ramsey3 n Q ht B (by omega)
    have H:=hBα T hTB hI
    omega
  have hA:A.card=3:=by omega
  have hB:B.card=5:=by omega
  have hAI:Q.IsIndepSet (A:Set (Fin n)):=by
    intro x hx y hy hne had
    exact Q.isIndepSet_neighborSet_of_triangleFree ht v (mem_filter.mp hx).2 (mem_filter.mp hy).2 hne had
  have hsumdeg (x:Fin n):(D.filter (Q.Adj x)).card=(A.filter (Q.Adj x)).card+(B.filter (Q.Adj x)).card:=by
    have he:D.filter (Q.Adj x)=A.filter (Q.Adj x)∪B.filter (Q.Adj x):=by rw [←hpart,filter_union]
    rw [he,card_union_of_disjoint (hdis.mono (filter_subset _ _) (filter_subset _ _))]
  have hAmin (x:Fin n) (hx:x∈A):2≤(B.filter (Q.Adj x)).card:=by
    have hh:=coreLocalMin n 3 6 Q D (core_ramsey3 n Q ht) hDα x (hAD hx)
    have hzero:(A.filter (Q.Adj x)).card=0:=by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have ha:Q.Adj x y:=(mem_filter.mp hy).2
      exact hAI hx (mem_filter.mp hy).1 ha.ne ha
    rw [hD,hsumdeg,hzero] at hh
    omega
  have hBmax (y:Fin n) (hy:y∈B):(A.filter (Q.Adj y)).card≤1:=by
    have hh:=coreLocalMin n 2 3 Q B (core_indep2 n Q ht) hBα y hy
    have H:=hcap y
    rw [hB] at hh
    rw [hsumdeg] at H
    omega
  have hl:6≤∑ x∈A,(B.filter (Q.Adj x)).card:=by
    calc
      6=∑ x∈A,(2:Nat):=by simp [hA]
      _≤_:=sum_le_sum hAmin
  have hu:(∑ y∈B,(A.filter (Q.Adj y)).card)≤5:=by
    calc
      _≤∑ y∈B,(1:Nat):=sum_le_sum hBmax
      _=5:=by simp [hB]
  rw [coreCross] at hl
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem packed_coreLowerTen (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n)
    (hlo:9≤n) (hsurj:Function.Surjective f)
    (hfib:∀ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2)
    (ht:(Q.comap f).CliqueFree 3)
    (hα:∀ A:Finset (Fin 18),(Q.comap f).IsIndepSet (A:Set (Fin 18))→A.card≤6):
    10≤n:=by
  classical
  by_contra! h
  have hn:n=9:=by omega
  let P:=Q.comap f
  let g (i:Fin n):Fin 18:=Classical.choose (hsurj i)
  have hfg (i:Fin n):f (g i)=i:=Classical.choose_spec (hsurj i)
  have hgi:Function.Injective g:=fun i j he=>by rw [←hfg i,←hfg j,he]
  let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
  have hw:∑ i:Fin n,w i=18:=by
    simpa [w] using (card_eq_sum_card_fiberwise (f:=f) (s:=(univ:Finset (Fin 18))) (t:=(univ:Finset (Fin n))) (by simp)).symm
  have hwall (i:Fin n):w i=2:=by
    by_contra hne
    have hle:w i≤1:=by have hh:=hfib i;change w i≤2 at hh;omega
    let B:Finset (Fin n):=univ.erase i
    have hb:B.card=8:=by rw [show B=univ.erase i from rfl,card_erase_of_mem (mem_univ _),card_univ];simp [hn]
    have hB:∑ j∈B,w j≤2*B.card:=by
      calc
        _≤∑ j∈B,(2:Nat):=sum_le_sum fun j _=>hfib j
        _=_:=by simp [Nat.mul_comm]
    have hi:i∉B:=notMem_erase _ _
    have hu:insert i B=univ:=insert_erase (mem_univ _)
    rw [←hu,sum_insert hi] at hw
    omega
  let S:Finset (Fin 18):=univ.image g
  have hS:S.card=9:=by rw [show S=univ.image g from rfl,card_image_of_injective _ hgi];simp [hn]
  obtain ⟨T,hTS,hT,hI⟩:=packed_first_ramsey4 P ht S (by omega)
  let U:=T.image f
  have hfinj: Set.InjOn f (T:Set (Fin 18)):=by
    intro a ha b hb he
    obtain ⟨i,_,rfl⟩:=mem_image.mp (hTS ha)
    obtain ⟨j,_,rfl⟩:=mem_image.mp (hTS hb)
    rw [hfg,hfg] at he
    exact congrArg g he
  have hU:U.card=4:=by rw [show U=T.image f from rfl,card_image_of_injOn hfinj,hT]
  let A:Finset (Fin 18):=univ.filter fun x=>f x∈U
  have hA:A.card=8:=by
    have hh:=card_eq_sum_card_fiberwise (f:=f) (s:=A) (t:=U) (by intro x hx;exact (mem_filter.mp hx).2)
    rw [hh]
    calc
      _=∑ i∈U,w i:=by
        apply sum_congr rfl
        intro i hi
        congr 1
        ext x
        simp only [A,w,mem_filter,mem_univ,true_and]
        exact ⟨fun h=>h.2,fun h=>⟨h.symm ▸ hi,h⟩⟩
      _=8:=by simp [hwall,hU]
  have hAI:P.IsIndepSet (A:Set (Fin 18)):=by
    intro a ha b hb hab had
    obtain ⟨i,hi,hei⟩:=mem_image.mp (mem_filter.mp ha).2
    obtain ⟨j,hj,hej⟩:=mem_image.mp (mem_filter.mp hb).2
    change Q.Adj (f a) (f b) at had
    by_cases h:i=j
    · rw [←hei,←hej,h] at had
      exact Q.irrefl had
    · apply hI hi hj h
      change Q.Adj (f i) (f j)
      rwa [hei,hej]
  have H:=hα A hAI
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem f6DegreeFourSingleton (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤6)
    (v:Fin 18) (hv:P.degree v=4):
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    6≤(X.filter fun x=>(S.filter (P.Adj x)).card=1).card:=by
  classical
  let S:=P.neighborFinset v
  let X:=univ\insert v S
  let ar (x:Fin 18):Nat:=(S.filter (P.Adj x)).card
  have hvS:v∉S:=by simp [S]
  have hS:S.card=4:=by simpa [S,card_neighborFinset_eq_degree] using hv
  have hX:X.card=13:=by rw [show X=univ\insert v S from rfl,card_sdiff_of_subset (subset_univ _),card_insert_of_notMem hvS,hS,card_univ];rfl
  obtain ⟨hpos,_,hbudget⟩:=packed_first_neighbor_support P hm hα v
  change (∀ x∈X,1≤ar x) at hpos
  change (∑ x∈X,ar x)≤5*S.card at hbudget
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
      _≤_:=sum_le_sum fun x hx=>by
        have hp:=hpos x (mem_sdiff.mp hx).1
        have hn:ar x≠1:=fun he=>(mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
        omega
  rw [←hpart,sum_union hdis,hLsum,hS] at hbudget
  change 6≤L.card
  omega

def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 13 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2) →
  let P := Q.comap f
  let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →
  (∀ v, 4 ≤ P.degree v ∧ P.degree v ≤ 6) →
  (∀ i,1≤w i ∧ w i≤2) → (∑ i:Fin n,w i)=18 →
  (∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6) →
  (∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6) →
  (∀ v,P.degree v=4→
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    6≤(X.filter fun x=>(S.filter (P.Adj x)).card=1).card) →
  False

def H2 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ n : ℕ, 14 ≤ n → n ≤ 17 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2) →
  let P := Q.comap f
  let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →
  (∀ v, 4 ≤ P.degree v ∧ P.degree v ≤ 6) →
  (∀ i,1≤w i ∧ w i≤2) → (∑ i:Fin n,w i)=18 →
  (∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6) →
  (∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6) →
  (∀ v,P.degree v=4→
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    6≤(X.filter fun x=>(S.filter (P.Adj x)).card=1).card) →
  ∃ q∈([0x1613219570c23d09828633c808844428445a08,0xc0f2319864a06d0398f31f07a00202020e100,0x6660a6524b512c8698694cd33380408006121,0x25d01ad04bc0d730eb0e922b0ba050a100001,0x3099309660d38332401803482130660c084033,0x1f80005c20d822c319258e29a001060971a0cf2] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true

def H3 : Prop :=
  let good (Q:SimpleGraph (Fin 7)) (A:Finset (Fin 7)) :=
    2≤A.card ∧ A.card≤3 ∧ Q.IsIndepSet (A:Set (Fin 7)) ∧
    (∀ B⊆univ\A,Q.IsIndepSet (B:Set (Fin 7))→B.card≤2)
  ∀ Q:SimpleGraph (Fin 7), Q.CliqueFree 3 →
    (∀ A:Finset (Fin 7),Q.IsIndepSet (A:Set (Fin 7))→A.card≤3) →
    (∀ v,Q.degree v≤3) →
    (∃ A:Finset (Fin 7),good Q A) →
    ∃ v:Fin 7,2≤Q.degree v ∧ ∀ A:Finset (Fin 7),good Q A→v∈A

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem coreElevenImpossible (hcert:H3) (n:Nat)
    (Q:SimpleGraph (Fin n)) (w:Fin n→Nat)
    (hn:n=11) (ht:Q.CliqueFree 3)
    (hw:∀ i,1≤w i ∧ w i≤2) (hsum:∑ i:Fin n,w i=18)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6)
    (hdeg:∀ i,(∑ j∈Q.neighborFinset i,w j)≤6):False:=by
  classical
  let D:Finset (Fin n):=univ.filter fun i=>w i=2
  let C:Finset (Fin n):=univ.filter fun i=>w i=1
  obtain ⟨hD0,hC0,hDC⟩:=coreClassCounts n w hw hsum
  change D.card=18-n at hD0
  change C.card=2*n-18 at hC0
  change Disjoint D C at hDC
  have hD:D.card=7:=by omega
  have hC:C.card=4:=by omega
  have hDw:∀ i∈D,w i=2:=fun i hi=>(mem_filter.mp hi).2
  have hCw:∀ i∈C,w i=1:=fun i hi=>(mem_filter.mp hi).2
  have hDα:=coreDoubleAlpha n Q w hα D hDw
  have hcap:=coreDoubleDegree n Q w hdeg D C hDw hCw hDC
  let e:Fin 7≃D:=Fintype.equivOfCardEq (by simp [hD])
  let g:Fin 7↪Fin n:=⟨fun i=>(e i).val,fun i j he=>e.injective (Subtype.ext he)⟩
  let P:=Q.comap g
  have hgD (i:Fin 7):g i∈D:=(e i).property
  have hgInd (A:Finset (Fin 7)) (hI:P.IsIndepSet (A:Set (Fin 7))):
      Q.IsIndepSet (A.map g:Set (Fin n)):=by
    intro u hu v hv hne had
    obtain ⟨i,hi,rfl⟩:=mem_map.mp hu
    obtain ⟨j,hj,rfl⟩:=mem_map.mp hv
    exact hI hi hj (fun he=>hne (congrArg g he)) had
  have htP:P.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=Q) g).isContained ht
  have hαP (A:Finset (Fin 7)) (hI:P.IsIndepSet (A:Set (Fin 7))):A.card≤3:=by
    have hAD:A.map g⊆D:=by
      intro u hu
      obtain ⟨i,hi,rfl⟩:=mem_map.mp hu
      exact hgD i
    have H:=hDα _ hAD (hgInd A hI)
    rwa [card_map] at H
  have hcard (y:Fin n):((univ:Finset (Fin 7)).filter fun i=>Q.Adj y (g i)).card=(D.filter (Q.Adj y)).card:=by
    let T:Finset (Fin 7):=univ.filter fun i=>Q.Adj y (g i)
    have he:T.map g=D.filter (Q.Adj y):=by
      ext z
      simp only [T,mem_map,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨hgD i,hi⟩
      · rintro ⟨hz,hz'⟩
        let i:=e.symm ⟨z,hz⟩
        have hi:g i=z:=by
          change (e (e.symm ⟨z,hz⟩)).val=z
          rw [e.apply_symm_apply]
        exact ⟨i,hi.symm ▸ hz',hi⟩
    rw [←he,card_map]
  have hdegP (i:Fin 7):P.degree i=(D.filter (Q.Adj (g i))).card:=by
    rw [←hcard,←card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_neighborFinset,P,comap_adj]
  have hdegP3 (i:Fin 7):P.degree i≤3:=by
    have H:=hcap (g i)
    rw [←hdegP] at H
    omega
  let B (y:Fin n):Finset (Fin 7):=univ.filter fun i=>Q.Adj y (g i)
  have hB (y:Fin n) (hy:y∈C):
      2≤(B y).card ∧ (B y).card≤3 ∧ P.IsIndepSet (B y:Set (Fin 7)) ∧
      (∀ A⊆univ\B y,P.IsIndepSet (A:Set (Fin 7))→A.card≤2):=by
    have hcomp:=coreSingleComplement n Q w hα D hDw y (hCw _ hy)
    have hcompP:∀ A⊆univ\B y,P.IsIndepSet (A:Set (Fin 7))→A.card≤2:=by
      intro A hA hI
      have hsub:A.map g⊆D\(D.filter (Q.Adj y)):=by
        intro z hz
        obtain ⟨i,hi,rfl⟩:=mem_map.mp hz
        refine mem_sdiff.mpr ⟨hgD i,?_⟩
        intro h
        exact (mem_sdiff.mp (hA hi)).2 (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
      have H:=hcomp _ hsub (hgInd A hI)
      rwa [card_map] at H
    have hBupper:(B y).card≤3:=by
      have H:=hcap y
      have he:(B y).card=(D.filter (Q.Adj y)).card:=hcard y
      rw [←he] at H
      omega
    have hBlower:2≤(B y).card:=by
      by_contra! h
      let A:Finset (Fin 7):=univ\B y
      have hA:A.card≥6:=by rw [show A=univ\B y from rfl,card_sdiff_of_subset (subset_univ _),card_univ];simp;omega
      obtain ⟨U,hUA,hU,hUI⟩:=core_ramsey3 7 P htP A hA
      have H:=hcompP _ hUA hUI
      omega
    refine ⟨hBlower,hBupper,?_,hcompP⟩
    intro i hi j hj hne had
    exact Q.isIndepSet_neighborSet_of_triangleFree ht y (mem_filter.mp hi).2 (mem_filter.mp hj).2 (g.injective.ne hne) had
  obtain ⟨y,hy⟩:=card_pos.mp (show 0<C.card by omega)
  obtain ⟨v,hv,hall⟩:=hcert P htP hαP hdegP3 ⟨B y,hB y hy⟩
  have hsub:C⊆C.filter (Q.Adj (g v)):=by
    intro z hz
    exact mem_filter.mpr ⟨hz,((mem_filter.mp (hall (B z) (hB z hz))).2).symm⟩
  have hc:=card_le_card hsub
  have H:=hcap (g v)
  rw [←hdegP] at H
  rw [hC] at hc
  change 2≤P.degree v at hv
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 n hlo hhi Q hQ htf f hsurj hfib P hm hn hα hdeg
  have h10:=packed_coreLowerTen n Q f hlo hsurj hfib hm.1 hα
  obtain ⟨hw,hsum,ha,hd⟩:=coreWeightFacts n Q f hsurj hfib hα hdeg
  have h12:12≤n:=by
    by_contra! h
    by_cases he:n=10
    · exact coreTenImpossible n Q _ he hQ.1 hw hsum ha (fun i=>(hd i).2)
    · exact coreElevenImpossible h3 n Q _ (by omega) hQ.1 hw hsum ha (fun i=>(hd i).2)
  have hgate:=f6DegreeFourSingleton (Q.comap f) hm hα
  by_cases h:n≤13
  · exact (h1 n h12 h Q hQ htf f hsurj hfib hm hn hα hdeg hw hsum ha hd hgate).elim
  · exact h2 n (by omega) hhi Q hQ htf f hsurj hfib hm hn hα hdeg hw hsum ha hd hgate
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1
