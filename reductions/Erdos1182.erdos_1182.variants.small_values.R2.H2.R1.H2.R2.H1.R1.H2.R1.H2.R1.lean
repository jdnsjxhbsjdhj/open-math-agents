import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! No four vertices can share a neighborhood: seven common nonneighbors have
independence at most three and the finite six-vertex transfer with four
isolates is certified. Contract all equal neighborhoods to a twin-free
maximal triangle-free weighted core with weights at most three and weighted
independence exactly seven. Separate cores of size at most twelve from
cores of size thirteen or more. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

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
theorem packed_quadGen_complete :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  ∀ (L:List Nat) (lo:Nat) (hs:L.Pairwise (·≤·))
    (hlo:∀ x∈L,max 1 lo≤x) (hhi:∀ x∈L,x<8), L∈quadGen L.length lo := by
  intro quadGen
  have quadGen_complete (L:List Nat) (lo:Nat) (hs:L.Pairwise (·≤·))
      (hlo:∀ x∈L,max 1 lo≤x) (hhi:∀ x∈L,x<8):L∈quadGen L.length lo:=by
    induction L generalizing lo with
    | nil=>simp [quadGen]
    | cons a R ih=>
      simp only [List.length_cons,quadGen]
      refine List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨List.mem_range.mpr (hhi _ List.mem_cons_self),decide_eq_true (hlo _ List.mem_cons_self)⟩,?_⟩
      refine List.mem_map.mpr ⟨R,ih a (List.pairwise_cons.mp hs).2 (fun x hx=>?_ ) (fun x hx=>hhi _ (List.mem_cons_of_mem _ hx)),rfl⟩
      have h1:=hlo a List.mem_cons_self
      have h2: a≤x:=(List.pairwise_cons.mp hs).1 _ hx
      omega
  exact @quadGen_complete

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadTri_order :
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  ∀ t∈quadTri, t.1<t.2.1 ∧ t.2.1<t.2.2 := by
  intro quadTri
  have quadTri_order : ∀ t∈quadTri, t.1<t.2.1 ∧ t.2.1<t.2.2 := by decide
  exact @quadTri_order

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadFour_order :
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  ∀ t∈quadFour, t.1<t.2.1 ∧ t.2.1<t.2.2.1 ∧ t.2.2.1<t.2.2.2 := by
  intro quadFour
  have quadFour_order : ∀ t∈quadFour, t.1<t.2.1 ∧ t.2.1<t.2.2.1 ∧ t.2.2.1<t.2.2.2 := by decide
  exact @quadFour_order

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell0 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 0) || quadCheck L 0 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell0 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 0) || quadCheck L 0 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell1 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 1) || quadCheck L 1 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell1 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 1) || quadCheck L 1 (cert L))=true := by
    let rows:List (Nat×Nat):=[(2257,727601984065),(2769,727601984065),(3281,726528243265),(3793,726528243265),(3857,728051963425),(3409,728051963425),(3921,728051963425),(3985,728121025345),(4049,728121025345),(3425,726259807810),(3937,726259807810),(4001,728121021250),(4065,728121021250),(4017,728121025345),(4081,728121025345),(3426,728119916050),(3938,728119916050),(4002,728121025585),(4066,728121025585),(3434,728119916050),(3946,728119916050),(4010,728121025585),(4074,728121025585),(3427,728119916050),(3939,728119916050),(4003,728121025585),(4067,728121025585)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell1

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell2 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 2) || quadCheck L 2 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell2 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 2) || quadCheck L 2 (cert L))=true := by
    let rows:List (Nat×Nat):=[(2833,727065178450),(3857,728118810145),(3985,728118993745),(2841,727065178450),(3353,728118810145),(3865,728118810145),(3481,728118993745),(3993,728118993745),(4001,728118989650),(3497,728118989650),(4009,728118989650),(4017,728120959825),(2842,728118810145),(3354,728118810145),(3866,728118810145),(2906,728118810145),(3418,728118810145),(3930,728118810145),(3938,728118933010),(3434,728118933010),(3946,728118933010),(2843,728118810145),(3355,728118810145),(3867,728118810145)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell3 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 3) || quadCheck L 3 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell3 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 3) || quadCheck L 3 (cert L))=true := by
    let rows:List (Nat×Nat):=[(2833,728120771890),(3857,728118928899),(3985,728118928899),(4001,728119916034),(4017,728119916034),(3426,728119916050),(3938,728119916050),(3434,728119916050),(3946,728119916050)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell3

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell4 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 4) || quadCheck L 4 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell4 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 4) || quadCheck L 4 (cert L))=true := by
    let rows:List (Nat×Nat):=[(3345,728117827105),(3857,728117827105),(3409,728117827105),(3921,728117827105),(3353,728117827105),(3865,728117827105),(2842,728117827105),(3866,728117827105),(2843,728117827105),(3355,728117827105),(3867,728117827105)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell4

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell5 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 5) || quadCheck L 5 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell5 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 5) || quadCheck L 5 (cert L))=true := by
    let rows:List (Nat×Nat):=[(3345,728117880340),(3857,728117880340),(3409,728117880340),(3921,728117880340)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell5

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell6 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 6) || quadCheck L 6 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell6 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 6) || quadCheck L 6 (cert L))=true := by
    let rows:List (Nat×Nat):=[(2833,726259688485),(3345,728117699605),(3857,728117699605),(2841,726259688485),(3353,728117699605),(3865,728117699605),(2842,728118793765),(3354,728118810145),(3866,728118810145),(2843,728118793765),(3355,728118810145),(3867,728118810145)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell6

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell7 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 7) || quadCheck L 7 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell7 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 7) || quadCheck L 7 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell7

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell8 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 8) || quadCheck L 8 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell8 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 8) || quadCheck L 8 (cert L))=true := by
    let rows:List (Nat×Nat):=[(3409,727333421590),(3353,727333421590),(3417,727333421590),(3481,728118928225),(3497,728118924130),(2842,728118813985),(2906,728118813985)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell8

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell9 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 9) || quadCheck L 9 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell9 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 9) || quadCheck L 9 (cert L))=true := by
    let rows:List (Nat×Nat):=[(2257,728119796785),(3281,728119915105),(3409,727333421590),(3425,728119914850)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell9

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell10 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 10) || quadCheck L 10 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell10 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 10) || quadCheck L 10 (cert L))=true := by
    let rows:List (Nat×Nat):=[(3353,728117695510),(3481,728117699605),(3497,728117634085),(2842,728121025555),(2906,728121025555)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell10

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell11 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 11) || quadCheck L 11 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell11 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 11) || quadCheck L 11 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell11

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell12 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 12) || quadCheck L 12 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell12 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 12) || quadCheck L 12 (cert L))=true := by
    let rows:List (Nat×Nat):=[(3345,728117695510),(3409,728117695510),(3353,728117695510),(2842,728117695494)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell12

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell13 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 13) || quadCheck L 13 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell13 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 13) || quadCheck L 13 (cert L))=true := by
    let rows:List (Nat×Nat):=[(3345,728117634340),(3409,728117634340)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell13

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell14 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 14) || quadCheck L 14 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell14 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 14) || quadCheck L 14 (cert L))=true := by
    let rows:List (Nat×Nat):=[(3345,728117699605),(3353,728117699605),(2842,728117699589)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell14

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell15 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 15) || quadCheck L 15 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell15 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 15) || quadCheck L 15 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell15

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell16 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 16) || quadCheck L 16 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell16 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 16) || quadCheck L 16 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell16

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell17 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 17) || quadCheck L 17 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell17 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 17) || quadCheck L 17 (cert L))=true := by
    let rows:List (Nat×Nat):=[(2257,726528120340),(2769,726528120340)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell17

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell18 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 18) || quadCheck L 18 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell18 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 18) || quadCheck L 18 (cert L))=true := by
    let rows:List (Nat×Nat):=[(2833,728052995650)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell18

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell19 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 19) || quadCheck L 19 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell19 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 19) || quadCheck L 19 (cert L))=true := by
    let rows:List (Nat×Nat):=[(2833,728115664420)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell19

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell20 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 20) || quadCheck L 20 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell20 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 20) || quadCheck L 20 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell20

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell21 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 21) || quadCheck L 21 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell21 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 21) || quadCheck L 21 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell21

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell22 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 22) || quadCheck L 22 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell22 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 22) || quadCheck L 22 (cert L))=true := by
    let rows:List (Nat×Nat):=[(2833,728115848020)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell22

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell23 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 23) || quadCheck L 23 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell23 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 23) || quadCheck L 23 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell23

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell24 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 24) || quadCheck L 24 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell24 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 24) || quadCheck L 24 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell24

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell25 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 25) || quadCheck L 25 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell25 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 25) || quadCheck L 25 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell25

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell26 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 26) || quadCheck L 26 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell26 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 26) || quadCheck L 26 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell26

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell27 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 27) || quadCheck L 27 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell27 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 27) || quadCheck L 27 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell27

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell28 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 28) || quadCheck L 28 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell28 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 28) || quadCheck L 28 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell28

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell29 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 29) || quadCheck L 29 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell29 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 29) || quadCheck L 29 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell29

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell30 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 30) || quadCheck L 30 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell30 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 30) || quadCheck L 30 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell30

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell31 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 31) || quadCheck L 31 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell31 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 31) || quadCheck L 31 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell31

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell32 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 32) || quadCheck L 32 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell32 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 32) || quadCheck L 32 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell32

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell33 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 33) || quadCheck L 33 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell33 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 33) || quadCheck L 33 (cert L))=true := by
    let rows:List (Nat×Nat):=[(2257,728116847425)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell33

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell34 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 34) || quadCheck L 34 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell34 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 34) || quadCheck L 34 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell34

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell35 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 35) || quadCheck L 35 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell35 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 35) || quadCheck L 35 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell35

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell36 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 36) || quadCheck L 36 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell36 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 36) || quadCheck L 36 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell36

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell37 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 37) || quadCheck L 37 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell37 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 37) || quadCheck L 37 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell37

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell38 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 38) || quadCheck L 38 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell38 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 38) || quadCheck L 38 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell38

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell39 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 39) || quadCheck L 39 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell39 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 39) || quadCheck L 39 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell39

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell40 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 40) || quadCheck L 40 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell40 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 40) || quadCheck L 40 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell40

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell41 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 41) || quadCheck L 41 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell41 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 41) || quadCheck L 41 (cert L))=true := by
    let rows:List (Nat×Nat):=[(2257,728116708630)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell41

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell42 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 42) || quadCheck L 42 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell42 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 42) || quadCheck L 42 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell42

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell43 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 43) || quadCheck L 43 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell43 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 43) || quadCheck L 43 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell43

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell44 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 44) || quadCheck L 44 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell44 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 44) || quadCheck L 44 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell44

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell45 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 45) || quadCheck L 45 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell45 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 45) || quadCheck L 45 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell45

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell46 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 46) || quadCheck L 46 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell46 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 46) || quadCheck L 46 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell46

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell47 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 47) || quadCheck L 47 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell47 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 47) || quadCheck L 47 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell47

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell48 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 48) || quadCheck L 48 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell48 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 48) || quadCheck L 48 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell48

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell49 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 49) || quadCheck L 49 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell49 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 49) || quadCheck L 49 (cert L))=true := by
    let rows:List (Nat×Nat):=[(2257,728117629540)]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell49

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell50 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 50) || quadCheck L 50 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell50 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 50) || quadCheck L 50 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell50

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell51 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 51) || quadCheck L 51 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell51 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 51) || quadCheck L 51 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell51

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell52 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 52) || quadCheck L 52 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell52 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 52) || quadCheck L 52 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell52

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell53 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 53) || quadCheck L 53 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell53 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 53) || quadCheck L 53 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell53

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell54 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 54) || quadCheck L 54 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell54 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 54) || quadCheck L 54 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell54

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell55 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 55) || quadCheck L 55 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell55 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 55) || quadCheck L 55 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell55

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell56 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 56) || quadCheck L 56 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell56 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 56) || quadCheck L 56 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell56

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell57 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 57) || quadCheck L 57 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell57 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 57) || quadCheck L 57 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell57

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell58 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 58) || quadCheck L 58 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell58 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 58) || quadCheck L 58 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell58

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell59 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 59) || quadCheck L 59 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell59 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 59) || quadCheck L 59 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell59

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell60 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 60) || quadCheck L 60 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell60 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 60) || quadCheck L 60 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell60

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell61 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 61) || quadCheck L 61 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell61 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 61) || quadCheck L 61 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell61

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell62 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 62) || quadCheck L 62 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell62 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 62) || quadCheck L 62 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell62

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadCell63 :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 63) || quadCheck L 63 (cert L))=true := by
  intro quadGen quadEdge quadDecoder quadGood quadCheck quadTri quadFour quadLift quadValid
  let quadKey (L:List Nat):Nat:=L.foldr (fun x y=>x+8*y) 0
  have quadCell63 :
    ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 63) || quadCheck L 63 (cert L))=true := by
    let rows:List (Nat×Nat):=[]
    let cert (L:List Nat):Nat:=((rows.find? (fun r=>r.1==quadKey L)).getD (0,0)).2
    exact ⟨cert,by decide⟩
  exact @quadCell63

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quadComplete :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  ∀ (L:List Nat) (e:Fin 64) (hL:L∈quadGen 4 1) (hv:quadValid L e.val=true), ∃ n,quadGood L e.val n := by
  intro quadGen quadEdge quadDecoder quadGood quadTri quadFour quadLift quadValid
  let quadCheck (L:List Nat) (e n:Nat):Bool := by
      letI : Decidable (quadGood L e n) := by unfold quadGood;infer_instance
      exact decide (quadGood L e n)
  have quadCell0 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 0) || quadCheck L 0 (cert L))=true := @packed_quadCell0
  have quadCell1 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 1) || quadCheck L 1 (cert L))=true := @packed_quadCell1
  have quadCell2 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 2) || quadCheck L 2 (cert L))=true := @packed_quadCell2
  have quadCell3 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 3) || quadCheck L 3 (cert L))=true := @packed_quadCell3
  have quadCell4 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 4) || quadCheck L 4 (cert L))=true := @packed_quadCell4
  have quadCell5 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 5) || quadCheck L 5 (cert L))=true := @packed_quadCell5
  have quadCell6 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 6) || quadCheck L 6 (cert L))=true := @packed_quadCell6
  have quadCell7 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 7) || quadCheck L 7 (cert L))=true := @packed_quadCell7
  have quadCell8 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 8) || quadCheck L 8 (cert L))=true := @packed_quadCell8
  have quadCell9 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 9) || quadCheck L 9 (cert L))=true := @packed_quadCell9
  have quadCell10 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 10) || quadCheck L 10 (cert L))=true := @packed_quadCell10
  have quadCell11 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 11) || quadCheck L 11 (cert L))=true := @packed_quadCell11
  have quadCell12 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 12) || quadCheck L 12 (cert L))=true := @packed_quadCell12
  have quadCell13 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 13) || quadCheck L 13 (cert L))=true := @packed_quadCell13
  have quadCell14 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 14) || quadCheck L 14 (cert L))=true := @packed_quadCell14
  have quadCell15 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 15) || quadCheck L 15 (cert L))=true := @packed_quadCell15
  have quadCell16 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 16) || quadCheck L 16 (cert L))=true := @packed_quadCell16
  have quadCell17 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 17) || quadCheck L 17 (cert L))=true := @packed_quadCell17
  have quadCell18 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 18) || quadCheck L 18 (cert L))=true := @packed_quadCell18
  have quadCell19 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 19) || quadCheck L 19 (cert L))=true := @packed_quadCell19
  have quadCell20 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 20) || quadCheck L 20 (cert L))=true := @packed_quadCell20
  have quadCell21 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 21) || quadCheck L 21 (cert L))=true := @packed_quadCell21
  have quadCell22 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 22) || quadCheck L 22 (cert L))=true := @packed_quadCell22
  have quadCell23 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 23) || quadCheck L 23 (cert L))=true := @packed_quadCell23
  have quadCell24 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 24) || quadCheck L 24 (cert L))=true := @packed_quadCell24
  have quadCell25 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 25) || quadCheck L 25 (cert L))=true := @packed_quadCell25
  have quadCell26 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 26) || quadCheck L 26 (cert L))=true := @packed_quadCell26
  have quadCell27 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 27) || quadCheck L 27 (cert L))=true := @packed_quadCell27
  have quadCell28 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 28) || quadCheck L 28 (cert L))=true := @packed_quadCell28
  have quadCell29 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 29) || quadCheck L 29 (cert L))=true := @packed_quadCell29
  have quadCell30 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 30) || quadCheck L 30 (cert L))=true := @packed_quadCell30
  have quadCell31 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 31) || quadCheck L 31 (cert L))=true := @packed_quadCell31
  have quadCell32 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 32) || quadCheck L 32 (cert L))=true := @packed_quadCell32
  have quadCell33 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 33) || quadCheck L 33 (cert L))=true := @packed_quadCell33
  have quadCell34 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 34) || quadCheck L 34 (cert L))=true := @packed_quadCell34
  have quadCell35 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 35) || quadCheck L 35 (cert L))=true := @packed_quadCell35
  have quadCell36 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 36) || quadCheck L 36 (cert L))=true := @packed_quadCell36
  have quadCell37 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 37) || quadCheck L 37 (cert L))=true := @packed_quadCell37
  have quadCell38 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 38) || quadCheck L 38 (cert L))=true := @packed_quadCell38
  have quadCell39 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 39) || quadCheck L 39 (cert L))=true := @packed_quadCell39
  have quadCell40 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 40) || quadCheck L 40 (cert L))=true := @packed_quadCell40
  have quadCell41 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 41) || quadCheck L 41 (cert L))=true := @packed_quadCell41
  have quadCell42 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 42) || quadCheck L 42 (cert L))=true := @packed_quadCell42
  have quadCell43 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 43) || quadCheck L 43 (cert L))=true := @packed_quadCell43
  have quadCell44 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 44) || quadCheck L 44 (cert L))=true := @packed_quadCell44
  have quadCell45 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 45) || quadCheck L 45 (cert L))=true := @packed_quadCell45
  have quadCell46 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 46) || quadCheck L 46 (cert L))=true := @packed_quadCell46
  have quadCell47 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 47) || quadCheck L 47 (cert L))=true := @packed_quadCell47
  have quadCell48 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 48) || quadCheck L 48 (cert L))=true := @packed_quadCell48
  have quadCell49 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 49) || quadCheck L 49 (cert L))=true := @packed_quadCell49
  have quadCell50 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 50) || quadCheck L 50 (cert L))=true := @packed_quadCell50
  have quadCell51 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 51) || quadCheck L 51 (cert L))=true := @packed_quadCell51
  have quadCell52 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 52) || quadCheck L 52 (cert L))=true := @packed_quadCell52
  have quadCell53 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 53) || quadCheck L 53 (cert L))=true := @packed_quadCell53
  have quadCell54 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 54) || quadCheck L 54 (cert L))=true := @packed_quadCell54
  have quadCell55 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 55) || quadCheck L 55 (cert L))=true := @packed_quadCell55
  have quadCell56 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 56) || quadCheck L 56 (cert L))=true := @packed_quadCell56
  have quadCell57 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 57) || quadCheck L 57 (cert L))=true := @packed_quadCell57
  have quadCell58 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 58) || quadCheck L 58 (cert L))=true := @packed_quadCell58
  have quadCell59 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 59) || quadCheck L 59 (cert L))=true := @packed_quadCell59
  have quadCell60 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 60) || quadCheck L 60 (cert L))=true := @packed_quadCell60
  have quadCell61 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 61) || quadCheck L 61 (cert L))=true := @packed_quadCell61
  have quadCell62 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 62) || quadCheck L 62 (cert L))=true := @packed_quadCell62
  have quadCell63 : ∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L 63) || quadCheck L 63 (cert L))=true := @packed_quadCell63
  have quadComplete (L:List Nat) (e:Fin 64) (hL:L∈quadGen 4 1) (hv:quadValid L e.val=true) :
      ∃ n,quadGood L e.val n :=by
    have h : ∀ i:Fin 64,∃ cert:List Nat→Nat,(quadGen 4 1).all (fun L=> !(quadValid L i.val) || quadCheck L i.val (cert L))=true :=by
      intro i
      fin_cases i
      · exact quadCell0
      · exact quadCell1
      · exact quadCell2
      · exact quadCell3
      · exact quadCell4
      · exact quadCell5
      · exact quadCell6
      · exact quadCell7
      · exact quadCell8
      · exact quadCell9
      · exact quadCell10
      · exact quadCell11
      · exact quadCell12
      · exact quadCell13
      · exact quadCell14
      · exact quadCell15
      · exact quadCell16
      · exact quadCell17
      · exact quadCell18
      · exact quadCell19
      · exact quadCell20
      · exact quadCell21
      · exact quadCell22
      · exact quadCell23
      · exact quadCell24
      · exact quadCell25
      · exact quadCell26
      · exact quadCell27
      · exact quadCell28
      · exact quadCell29
      · exact quadCell30
      · exact quadCell31
      · exact quadCell32
      · exact quadCell33
      · exact quadCell34
      · exact quadCell35
      · exact quadCell36
      · exact quadCell37
      · exact quadCell38
      · exact quadCell39
      · exact quadCell40
      · exact quadCell41
      · exact quadCell42
      · exact quadCell43
      · exact quadCell44
      · exact quadCell45
      · exact quadCell46
      · exact quadCell47
      · exact quadCell48
      · exact quadCell49
      · exact quadCell50
      · exact quadCell51
      · exact quadCell52
      · exact quadCell53
      · exact quadCell54
      · exact quadCell55
      · exact quadCell56
      · exact quadCell57
      · exact quadCell58
      · exact quadCell59
      · exact quadCell60
      · exact quadCell61
      · exact quadCell62
      · exact quadCell63
    obtain ⟨cert,hcert⟩:=h e
    have hh:=List.all_eq_true.mp hcert _ hL
    simp [hv] at hh
    unfold quadCheck at hh
    exact ⟨cert L,of_decide_eq_true hh⟩
  exact @quadComplete

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quad_label :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  ∀ (P:SimpleGraph (Fin 18))
    (ht:P.CliqueFree 3) (U X S:Finset (Fin 18)) (hU:U.card=4) (hX:X.card=7)
    (hS:S.card=3) (hSX:S⊆X) (hSI:P.IsIndepSet (S:Set (Fin 18)))
    (hUI:P.IsIndepSet (U:Set (Fin 18))) (hd:Disjoint X U)
    (hcross:∀ x∈X,∀ u∈U,¬P.Adj x u)
    (hα:∀ B⊆X,P.IsIndepSet (B:Set (Fin 18)) → B.card ≤ 3), ∃ (L:List Nat) (e:Fin 64) (g:Fin 11↪Fin 18),
      L∈quadGen 4 1 ∧ (∀ i:Fin 7,g (quadLift i)∈X) ∧
      (∀ i j:Fin 11,quadEdge L e.val i j=true↔P.Adj (g i) (g j)) := by
  intro quadGen quadEdge quadLift
  have quadGen_complete : ∀ (L:List Nat) (lo:Nat) (hs:L.Pairwise (·≤·))
      (hlo:∀ x∈L,max 1 lo≤x) (hhi:∀ x∈L,x<8), L∈quadGen L.length lo := @packed_quadGen_complete
  have quad_label (P:SimpleGraph (Fin 18))
      (ht:P.CliqueFree 3) (U X S:Finset (Fin 18)) (hU:U.card=4) (hX:X.card=7)
      (hS:S.card=3) (hSX:S⊆X) (hSI:P.IsIndepSet (S:Set (Fin 18)))
      (hUI:P.IsIndepSet (U:Set (Fin 18))) (hd:Disjoint X U)
      (hcross:∀ x∈X,∀ u∈U,¬P.Adj x u)
      (hα:∀ B⊆X,P.IsIndepSet (B:Set (Fin 18)) → B.card ≤ 3) :
      ∃ (L:List Nat) (e:Fin 64) (g:Fin 11↪Fin 18),
        L∈quadGen 4 1 ∧ (∀ i:Fin 7,g (quadLift i)∈X) ∧
        (∀ i j:Fin 11,quadEdge L e.val i j=true↔P.Adj (g i) (g j)):=by
    classical
    let a:Fin 3≃S:=Fintype.equivOfCardEq (by simp [hS])
    let T:=X\S
    have hT:T.card=4:=by rw [show T=X\S from rfl,card_sdiff_of_subset hSX,hX,hS]
    let tag (p:Fin 3→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)
    have tagLt:∀ p:Fin 3→Bool,tag p < 8:=by decide +revert
    have tagBit:∀ (p:Fin 3→Bool) (i:Fin 3),(tag p).testBit i.val=p i:=by decide +revert
    have tagZero:∀ p:Fin 3→Bool,tag p=0 → ∀ i,p i=false:=by decide +revert
    let code (u:Fin 18):Nat:=tag (fun i=>decide (P.Adj (a i).val u))
    let l:=T.toList.mergeSort (fun x y=>decide (code x ≤ code y))
    let L:=l.map code
    have hp:l.Perm T.toList:=List.mergeSort_perm _ _
    have hl:l.length=4:=hp.length_eq.trans (by simp [hT])
    have hn:l.Nodup:=hp.nodup_iff.mpr T.nodup_toList
    have hmem (u:Fin 18):u∈l↔u∈T:=hp.mem_iff.trans Finset.mem_toList
    have hlen:L.length=4:=by simp [L,hl]
    have hsort:L.Pairwise (·≤·):=by
      apply List.pairwise_map.mpr
      apply (List.pairwise_mergeSort
        (le:=fun x y:Fin 18=>decide (code x ≤ code y))
        (fun x y z hxy hyz=>decide_eq_true (le_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz)))
        (fun x y=>by rcases le_total (code x) (code y) with h|h <;> simp [h]) _).imp
      exact fun h=>of_decide_eq_true h
    have hpos (u:Fin 18) (hu:u∈T):1 ≤ code u:=by
      by_contra! h
      have h0:code u=0:=by omega
      have hno (s:Fin 18) (hs:s∈S):¬P.Adj s u:=by
        let i:=a.symm ⟨s,hs⟩
        have hh:=tagZero (fun i=>decide (P.Adj (a i).val u)) h0 i
        simpa [i] using hh
      have huS:u∉S:=(mem_sdiff.mp hu).2
      have hInd:P.IsIndepSet ((insert u S:Finset (Fin 18)):Set (Fin 18)):=by
        intro x hx y hy hne had
        change x∈insert u S at hx
        change y∈insert u S at hy
        rcases mem_insert.mp hx with h|h <;> rcases mem_insert.mp hy with h'|h'
        · exact hne (h.trans h'.symm)
        · exact hno _ h' (by simpa only [h] using had.symm)
        · exact hno _ h (by simpa only [h'] using had)
        · exact hSI h h' hne had
      have hh:=hα _ (insert_subset (mem_sdiff.mp hu).1 hSX) hInd
      rw [card_insert_of_notMem huS,hS] at hh
      omega
    have hgen:L∈quadGen 4 1:=by
      have H:=quadGen_complete L 1 hsort (fun x hx=>by
        obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
        simpa using hpos u ((hmem u).mp hu)) (fun x hx=>by
        obtain ⟨u,_,rfl⟩:=List.mem_map.mp hx;exact tagLt (fun i=>decide (P.Adj (a i).val u)))
      rwa [hlen] at H
    let t (i:Fin 4):Fin 18:=l[i.val]'(by rw [hl];exact i.isLt)
    have htT (i:Fin 4):t i∈T:=(hmem _).mp (List.getElem_mem _)
    have hti:Function.Injective t:=by
      intro i j he
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff hn).mp he
    let tag6 (p:Fin 6→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
      (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
    have tag6Lt:∀ p:Fin 6→Bool,tag6 p < 64:=by decide +revert
    have tag6Bit:∀ (p:Fin 6→Bool) (i:Fin 6),(tag6 p).testBit i.val=p i:=by decide +revert
    let p:Fin 6→Bool:=![decide (P.Adj (t 0) (t 1)),decide (P.Adj (t 0) (t 2)),decide (P.Adj (t 1) (t 2)),
      decide (P.Adj (t 0) (t 3)),decide (P.Adj (t 1) (t 3)),decide (P.Adj (t 2) (t 3))]
    let e:Fin 64:=⟨tag6 p,tag6Lt p⟩
    have hbit (i j:Fin 4) (hij:i < j):e.val.testBit (j.val*(j.val-1)/2+i.val)=decide (P.Adj (t i) (t j)):=by
      fin_cases i <;> fin_cases j <;> try (simp at hij)
      all_goals first | exact tag6Bit p 0 | exact tag6Bit p 1 | exact tag6Bit p 2 | exact tag6Bit p 3 | exact tag6Bit p 4 | exact tag6Bit p 5
    let b:Fin 4≃U:=Fintype.equivOfCardEq (by simp [hU])
    let G (i:Fin 11):Fin 18:=
      if hi:i.val < 3 then (a ⟨i.val,hi⟩).val
      else if hi:i.val < 7 then t ⟨i.val-3,by omega⟩
      else (b ⟨i.val-7,by have hh:=i.isLt;omega⟩).val
    have hG0 (i:Fin 11) (hi:i.val < 3):G i=(a ⟨i.val,hi⟩).val:=by simp [G,hi]
    have hG1 (i:Fin 11) (hi:3 ≤ i.val ∧ i.val < 7):G i=t ⟨i.val-3,by omega⟩:=by simp [G,show ¬i.val < 3 by omega,hi.2]
    have hG2 (i:Fin 11) (hi:7 ≤ i.val):G i=(b ⟨i.val-7,by have hh:=i.isLt;omega⟩).val:=by simp [G,show ¬i.val < 3 by omega,show ¬i.val < 7 by omega]
    have hG0S (i:Fin 11) (hi:i.val < 3):G i∈S:=by rw [hG0 i hi];exact (a _).property
    have hG1T (i:Fin 11) (hi:3 ≤ i.val ∧ i.val < 7):G i∈T:=by rw [hG1 i hi];exact htT _
    have hG2U (i:Fin 11) (hi:7 ≤ i.val):G i∈U:=by rw [hG2 i hi];exact (b _).property
    have hGX (i:Fin 11) (hi:i.val < 7):G i∈X:=by
      by_cases h:i.val < 3
      · exact hSX (hG0S i h)
      · exact (mem_sdiff.mp (hG1T i ⟨by omega,hi⟩)).1
    have hGinj:Function.Injective G:=by
      intro i j he
      by_cases hi:i.val < 7 <;> by_cases hj:j.val < 7
      · by_cases hi':i.val < 3 <;> by_cases hj':j.val < 3
        · rw [hG0 i hi',hG0 j hj'] at he
          exact Fin.ext (congrArg (fun z:Fin 3=>z.val) (a.injective (Subtype.ext he)))
        · have h:=hG0S i hi'
          exact ((mem_sdiff.mp (hG1T j ⟨by omega,hj⟩)).2 (he ▸ h)).elim
        · have h:=hG0S j hj'
          exact ((mem_sdiff.mp (hG1T i ⟨by omega,hi⟩)).2 (he.symm ▸ h)).elim
        · rw [hG1 i ⟨by omega,hi⟩,hG1 j ⟨by omega,hj⟩] at he
          have H:=congrArg Fin.val (hti he)
          exact Fin.ext (by dsimp at H;omega)
      · exact (Finset.disjoint_left.mp hd (hGX i hi) (he.symm ▸ hG2U j (by omega))).elim
      · exact (Finset.disjoint_left.mp hd (hGX j hj) (he ▸ hG2U i (by omega))).elim
      · rw [hG2 i (by omega),hG2 j (by omega)] at he
        have H:=congrArg Fin.val (b.injective (Subtype.ext he))
        exact Fin.ext (by dsimp at H;omega)
    let g:Fin 11↪Fin 18:=⟨G,hGinj⟩
    refine ⟨L,e,g,hgen,fun i=>hGX (quadLift i) (by exact i.isLt),?_⟩
    have hsorted (i j:Fin 11) (hij:i < j):quadEdge L e.val i j=true↔P.Adj (g i) (g j):=by
      have hi:i.val < j.val:=hij
      unfold quadEdge
      simp only [min_eq_left hi.le,max_eq_right hi.le]
      change _↔P.Adj (G i) (G j)
      by_cases h7:7 ≤ j.val
      · simp only [if_pos h7,Bool.false_eq_true,false_iff]
        by_cases h:7 ≤ i.val
        · exact fun ha=>hUI (hG2U i h) (hG2U j h7) ha.ne ha
        · exact hcross _ (hGX i (by omega)) _ (hG2U j h7)
      · simp only [if_neg h7]
        by_cases h3:i.val < 3
        · simp only [if_pos h3]
          by_cases hj3:j.val < 3
          · simp only [if_pos hj3,Bool.false_eq_true,false_iff]
            exact fun ha=>hSI (hG0S i h3) (hG0S j hj3) ha.ne ha
          · simp only [if_neg hj3]
            rw [hG0 i h3,hG1 j ⟨by omega,by omega⟩]
            have hidx:j.val-3 < L.length:=by omega
            have hget:(L[j.val-3]?.getD 0)=code (t ⟨j.val-3,by omega⟩):=by
              rw [List.getElem?_eq_getElem hidx]
              simp [L,t]
            rw [hget]
            change (tag (fun k=>decide (P.Adj (a k).val (t ⟨j.val-3,by omega⟩)))).testBit i.val=true↔_
            have hb:=tagBit (fun k=>decide (P.Adj (a k).val (t ⟨j.val-3,by omega⟩))) (⟨i.val,h3⟩:Fin 3)
            rw [hb,decide_eq_true_eq]
        · simp only [if_neg h3,decide_eq_true hi.ne,true_and]
          rw [hG1 i ⟨by omega,by omega⟩,hG1 j ⟨by omega,by omega⟩]
          have hcalc:(j.val-3)*(j.val-4)/2+i.val-3 =
            (⟨j.val-3,by omega⟩:Fin 4).val*((⟨j.val-3,by omega⟩:Fin 4).val-1)/2+(⟨i.val-3,by omega⟩:Fin 4).val:=by
            have H:j.val-4=j.val-3-1:=by omega
            rw [H]
            change (j.val-3)*(j.val-3-1)/2+i.val-3=(j.val-3)*(j.val-3-1)/2+(i.val-3)
            omega
          rw [hcalc,hbit _ _ (by change i.val-3 < j.val-3;omega)]
          simp
    intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · exact hsorted _ _ h
    · have hfalse:quadEdge L e.val i i=false:=by
        simp [quadEdge]
        omega
      rw [hfalse,Bool.false_eq_true,false_iff]
      exact P.irrefl
    · have he:quadEdge L e.val i j=quadEdge L e.val j i:=by unfold quadEdge;rw [min_comm i.val j.val,max_comm i.val j.val]
      rw [he,hsorted _ _ h,P.adj_comm]
  exact @quad_label

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_quad_model_embed :
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (X:Finset (Fin 18)) (hα:∀ B⊆X,P.IsIndepSet (B:Set (Fin 18)) → B.card≤3)
    (L:List Nat) (e:Fin 64) (g:Fin 11↪Fin 18)
    (hL:L∈quadGen 4 1) (hgX:∀ i:Fin 7,g (quadLift i)∈X)
    (hmodel:∀ i j:Fin 11,quadEdge L e.val i j=true↔P.Adj (g i) (g j)), ∃ f:Fin 10↪Fin 18,∀ i j,i<j → (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j) := by
  intro quadGen quadEdge quadLift
  let quadDecoder (n:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (n/16^i.val%16)
  let quadGood (L:List Nat) (e n:Nat):Prop :=
    Function.Injective (quadDecoder n) ∧
    ∀ i j:Fin 10,i<j → quadEdge L e (quadDecoder n i) (quadDecoder n j)=true →
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true
  let quadTri : List (Fin 7×Fin 7×Fin 7) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
  let quadFour : List (Fin 7×Fin 7×Fin 7×Fin 7) := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,3,4),(0,2,3,5),(0,2,3,6),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,3,4,5),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(1,2,3,5),(1,2,3,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,4,5),(1,3,4,6),(1,3,5,6),(1,4,5,6),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)]
  let quadValid (L:List Nat) (e:Nat):Bool :=
    let edge := fun i j : Fin 7 => quadEdge L e (quadLift i) (quadLift j)
    quadTri.all (fun (i,j,k)=> !(edge i j && edge i k && edge j k)) &&
    quadFour.all (fun (i,j,k,l)=> edge i j || edge i k || edge i l || edge j k || edge j l || edge k l)
  have quadTri_order : ∀ t∈quadTri, t.1<t.2.1 ∧ t.2.1<t.2.2 := @packed_quadTri_order
  have quadFour_order : ∀ t∈quadFour, t.1<t.2.1 ∧ t.2.1<t.2.2.1 ∧ t.2.2.1<t.2.2.2 := @packed_quadFour_order
  have quadComplete : ∀ (L:List Nat) (e:Fin 64) (hL:L∈quadGen 4 1) (hv:quadValid L e.val=true), ∃ n,quadGood L e.val n := @packed_quadComplete
  have quad_model_embed (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (X:Finset (Fin 18)) (hα:∀ B⊆X,P.IsIndepSet (B:Set (Fin 18)) → B.card≤3)
      (L:List Nat) (e:Fin 64) (g:Fin 11↪Fin 18)
      (hL:L∈quadGen 4 1) (hgX:∀ i:Fin 7,g (quadLift i)∈X)
      (hmodel:∀ i j:Fin 11,quadEdge L e.val i j=true↔P.Adj (g i) (g j)) :
      ∃ f:Fin 10↪Fin 18,∀ i j,i<j → (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j):=by
    classical
    let p:Fin 7↪Fin 18:=(Fin.castLEEmb (by decide : 7≤11)).trans g
    have hp (i:Fin 7):p i=g (quadLift i):=rfl
    have hP (i j:Fin 7):quadEdge L e.val (quadLift i) (quadLift j)=true↔P.Adj (p i) (p j):=hmodel _ _
    have hsym (i j:Fin 7):quadEdge L e.val (quadLift i) (quadLift j)=quadEdge L e.val (quadLift j) (quadLift i):=by unfold quadEdge;rw [min_comm,max_comm]
    have hv:quadValid L e.val=true:=by
      unfold quadValid
      rw [Bool.and_eq_true]
      constructor
      · apply List.all_eq_true.mpr
        intro t ht'
        obtain ⟨i,j,k⟩:=t
        obtain ⟨hij,hjk⟩:=quadTri_order _ ht'
        simp only [Bool.not_eq_true, Bool.and_eq_false_iff]
        by_contra! h
        exact P.isIndepSet_neighborSet_of_triangleFree ht (p i)
          ((hP i j).mp (by cases h1:quadEdge L e.val (quadLift i) (quadLift j) <;> simp_all))
          ((hP i k).mp (by cases h1:quadEdge L e.val (quadLift i) (quadLift k) <;> simp_all))
          (p.injective.ne (show j≠k from hjk.ne))
          ((hP j k).mp (by cases h1:quadEdge L e.val (quadLift j) (quadLift k) <;> simp_all))
      · apply List.all_eq_true.mpr
        intro t ht'
        obtain ⟨i,j,k,l⟩:=t
        obtain ⟨hij,hjk,hkl⟩:=quadFour_order _ ht'
        by_contra! h
        change ¬ _ = true at h
        rw [Bool.not_eq_true] at h
        simp only [Bool.or_eq_false_iff] at h
        obtain ⟨⟨⟨⟨⟨hij',hik'⟩,hil'⟩,hjk'⟩,hjl'⟩,hkl'⟩:=h
        let T:Finset (Fin 7):={i,j,k,l}
        have hT:T.card=4:=by simp [T,hij.ne,hjk.ne,hkl.ne,(hij.trans hjk).ne,(hjk.trans hkl).ne,(hij.trans (hjk.trans hkl)).ne]
        let B:=T.map p
        have hBX:B⊆X:=by
          intro x hx
          obtain ⟨v,_,rfl⟩:=mem_map.mp hx
          exact hgX v
        have hI:P.IsIndepSet (B:Set (Fin 18)):=by
          intro x hx y hy hne had
          obtain ⟨a,ha,rfl⟩:=mem_map.mp hx
          obtain ⟨b,hb,rfl⟩:=mem_map.mp hy
          have hab:a≠b:=fun he=>hne (congrArg p he)
          have he:quadEdge L e.val (quadLift a) (quadLift b)=true:=(hP a b).mpr had
          simp only [T,mem_insert,mem_singleton] at ha hb
          rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl
          all_goals first | exact hab rfl |
            exact Bool.noConfusion (he.symm.trans hij') | exact Bool.noConfusion (he.symm.trans hik') |
            exact Bool.noConfusion (he.symm.trans hil') | exact Bool.noConfusion (he.symm.trans hjk') |
            exact Bool.noConfusion (he.symm.trans hjl') | exact Bool.noConfusion (he.symm.trans hkl') |
            rw [hsym] at he; first | exact Bool.noConfusion (he.symm.trans hij') |
              exact Bool.noConfusion (he.symm.trans hik') | exact Bool.noConfusion (he.symm.trans hil') |
              exact Bool.noConfusion (he.symm.trans hjk') | exact Bool.noConfusion (he.symm.trans hjl') |
              exact Bool.noConfusion (he.symm.trans hkl')
        have H:=hα _ hBX hI
        rw [show B=T.map p from rfl,card_map,hT] at H
        omega
    obtain ⟨n,hinj,hgood⟩:=quadComplete L e hL hv
    refine ⟨⟨fun i=>g (quadDecoder n i),fun i j he=>hinj (g.injective he)⟩,?_⟩
    intro i j hij hno had
    have htrue:=hgood i j hij ((hmodel _ _).mpr had)
    rw [hno] at htrue
    contradiction
  exact @quad_model_embed

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_no_four_twins :
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j → (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card≤7)
    (U:Finset (Fin 18)) (hU:U.card=4)
    (htw:∀ x∈U,∀ y∈U,∀ z,P.Adj x z↔P.Adj y z), False := by
  let quadGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 8).filter (fun a=>decide (max 1 lo≤a))).flatMap
          fun a=>(rec a).map (a::·))
  let quadEdge (L:List Nat) (e:Nat) (i j:Fin 11):Bool :=
    let x:=min i.val j.val
    let y:=max i.val j.val
    if 7≤y then false else
    if x<3 then if y<3 then false else (L[y-3]?.getD 0).testBit x
    else decide (x≠y) && e.testBit ((y-3)*(y-4)/2+x-3)
  let quadLift (i:Fin 7):Fin 11:=Fin.castLE (by decide) i
  have first_ramsey3 : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (A:Finset (Fin 18)) (hA:6≤A.card), ∃ B⊆A,B.card=3 ∧ P.IsIndepSet (B:Set (Fin 18)) := @packed_first_ramsey3
  have quad_label : ∀ (P:SimpleGraph (Fin 18))
      (ht:P.CliqueFree 3) (U X S:Finset (Fin 18)) (hU:U.card=4) (hX:X.card=7)
      (hS:S.card=3) (hSX:S⊆X) (hSI:P.IsIndepSet (S:Set (Fin 18)))
      (hUI:P.IsIndepSet (U:Set (Fin 18))) (hd:Disjoint X U)
      (hcross:∀ x∈X,∀ u∈U,¬P.Adj x u)
      (hα:∀ B⊆X,P.IsIndepSet (B:Set (Fin 18)) → B.card ≤ 3), ∃ (L:List Nat) (e:Fin 64) (g:Fin 11↪Fin 18),
        L∈quadGen 4 1 ∧ (∀ i:Fin 7,g (quadLift i)∈X) ∧
        (∀ i j:Fin 11,quadEdge L e.val i j=true↔P.Adj (g i) (g j)) := @packed_quad_label
  have quad_model_embed : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (X:Finset (Fin 18)) (hα:∀ B⊆X,P.IsIndepSet (B:Set (Fin 18)) → B.card≤3)
      (L:List Nat) (e:Fin 64) (g:Fin 11↪Fin 18)
      (hL:L∈quadGen 4 1) (hgX:∀ i:Fin 7,g (quadLift i)∈X)
      (hmodel:∀ i j:Fin 11,quadEdge L e.val i j=true↔P.Adj (g i) (g j)), ∃ f:Fin 10↪Fin 18,∀ i j,i<j → (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j) := @packed_quad_model_embed
  have no_four_twins (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j → (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card≤7)
      (U:Finset (Fin 18)) (hU:U.card=4)
      (htw:∀ x∈U,∀ y∈U,∀ z,P.Adj x z↔P.Adj y z):False:=by
    classical
    obtain ⟨u,hu⟩:=card_pos.mp (show 0<U.card by omega)
    let N:=P.neighborFinset u
    have hN:N.card≤7:=by
      have hI:P.IsIndepSet (N:Set (Fin 18)):=by simpa only [N,coe_neighborFinset] using P.isIndepSet_neighborSet_of_triangleFree ht u
      exact hα _ hI
    have hUI:P.IsIndepSet (U:Set (Fin 18)):=by
      intro x hx y hy hne had
      exact P.irrefl ((htw x hx y hy y).mp had)
    have hd:Disjoint U N:=by
      apply Finset.disjoint_left.mpr
      intro x hx hxN
      exact P.irrefl ((htw u hu x hx x).mp ((P.mem_neighborFinset _ _).mp hxN))
    let Y:=univ\(U∪N)
    have hY:7≤Y.card:=by
      rw [show Y=univ\(U∪N) from rfl,card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hd,hU,card_univ]
      simp
      omega
    obtain ⟨X,hXY,hX⟩:=exists_subset_card_eq hY
    have hdis:Disjoint X U:=by
      apply Finset.disjoint_left.mpr
      intro x hx hxu
      exact (mem_sdiff.mp (hXY hx)).2 (mem_union_left _ hxu)
    have hcross (x:Fin 18) (hx:x∈X) (v:Fin 18) (hv:v∈U):¬P.Adj x v:=by
      intro ha
      exact (mem_sdiff.mp (hXY hx)).2 (mem_union_right _ ((P.mem_neighborFinset _ _).mpr ((htw v hv u hu x).mp ha.symm)))
    have hXα (B:Finset (Fin 18)) (hBX:B⊆X) (hI:P.IsIndepSet (B:Set (Fin 18))):B.card≤3:=by
      have hdBU:Disjoint B U:=hdis.mono_left hBX
      have hI':P.IsIndepSet ((B∪U:Finset (Fin 18)):Set (Fin 18)):=by
        intro x hx y hy hne had
        rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with h'|h'
        · exact hI h h' hne had
        · exact hcross _ (hBX h) _ h' had
        · exact hcross _ (hBX h') _ h had.symm
        · exact hUI h h' hne had
      have H:=hα _ hI'
      rw [card_union_of_disjoint hdBU,hU] at H
      omega
    obtain ⟨S,hSX,hS,hSI⟩:=first_ramsey3 P ht X (by omega)
    obtain ⟨L,e,g,hL,hg,hmodel⟩:=quad_label P ht U X S hU hX hS hSX hSI hUI hdis hcross hXα
    exact hn (quad_model_embed P ht X hXα L e g hL hg hmodel)
  exact @no_four_twins

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_seven_twin_quotient :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card≤7)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j → (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)), ∃ (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n),
      6≤n ∧ n≤18 ∧ Function.Surjective f ∧
      (∀ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤3) ∧
      (∀ i j:Fin n,(∀ k,Q.Adj i k↔Q.Adj j k) → i=j) ∧
      Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q ∧
      P=Q.comap f := by
  have maximal_common : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y), ∃ z,P.Adj x z ∧ P.Adj y z := @packed_maximal_common
  have no_four_twins : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j → (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card≤7)
      (U:Finset (Fin 18)) (hU:U.card=4)
      (htw:∀ x∈U,∀ y∈U,∀ z,P.Adj x z↔P.Adj y z), False := @packed_no_four_twins
  have seven_twin_quotient (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card≤7)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j → (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)):
      ∃ (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n),
        6≤n ∧ n≤18 ∧ Function.Surjective f ∧
        (∀ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤3) ∧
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
    have hfib (z:Fin n):((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤3:=by
      by_contra! h
      obtain ⟨T,hTsub,hT⟩:=exists_subset_card_eq (show 4≤((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card by omega)
      apply no_four_twins P hm.1 hn hα T hT
      intro x hx y hy w
      have hx':f x=z:=(mem_filter.mp (hTsub hx)).2
      have hy':f y=z:=(mem_filter.mp (hTsub hy)).2
      exact (hrows _ _).mp (hx'.trans hy'.symm) w
    have hlow:6≤n:=by
      have hc:18=∑ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card:=by
        simpa using (card_eq_sum_card_fiberwise (f:=f) (s:=(univ:Finset (Fin 18))) (t:=(univ:Finset (Fin n))) (by simp))
      have H:(∑ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card)≤∑ _z:Fin n,(3:Nat):=
        sum_le_sum (fun z _=>hfib z)
      simp at H
      omega
    have hhigh:n≤18:=by
      change R.card≤18
      exact (card_image_le).trans (by simp)
    refine ⟨n,Q,f,hlow,hhigh,hsurj,hfib,hQtf,hQmax,?_⟩
    ext x y
    exact hAdj x y
  exact @seven_twin_quotient

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_weighted_independent :
  ∀ (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n)
    (hα:∀ S:Finset (Fin 18),(Q.comap f).IsIndepSet (S:Set (Fin 18)) → S.card≤7)
    (h7:∃ S:Finset (Fin 18),S.card=7 ∧ (Q.comap f).IsIndepSet (S:Set (Fin 18))), (∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n)) →
      (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7) ∧
    (∃ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n)) ∧
      (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)=7) := by
  have weighted_independent (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n)
      (hα:∀ S:Finset (Fin 18),(Q.comap f).IsIndepSet (S:Set (Fin 18)) → S.card≤7)
      (h7:∃ S:Finset (Fin 18),S.card=7 ∧ (Q.comap f).IsIndepSet (S:Set (Fin 18))) :
      (∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n)) →
        (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7) ∧
      (∃ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n)) ∧
        (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)=7):=by
    classical
    let lift (A:Finset (Fin n)):Finset (Fin 18):=univ.filter fun x=>f x∈A
    have hcard (A:Finset (Fin n)):(∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)=(lift A).card:=by
      exact sum_card_fiberwise_eq_card_filter univ A f
    have hI (A:Finset (Fin n)) (ha:Q.IsIndepSet (A:Set (Fin n))):
        (Q.comap f).IsIndepSet (lift A:Set (Fin 18)):=by
      intro x hx y hy hne had
      have hxy:Q.Adj (f x) (f y):=had
      exact ha (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy.ne hxy
    have hle (A:Finset (Fin n)) (ha:Q.IsIndepSet (A:Set (Fin n))): (lift A).card≤7:=hα _ (hI _ ha)
    refine ⟨fun A ha=>(hcard A).trans_le (hle A ha),?_⟩
    obtain ⟨S,hS,hSI⟩:=h7
    let A:=S.image f
    have hAI:Q.IsIndepSet (A:Set (Fin n)):=by
      intro i hi j hj hne had
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
      obtain ⟨y,hy,rfl⟩:=mem_image.mp hj
      exact hSI hx hy (fun he=>hne (congrArg f he)) had
    have hsub:S⊆lift A:=fun x hx=>mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hx⟩
    have hge:=card_le_card hsub
    rw [hS] at hge
    refine ⟨A,hAI,?_⟩
    rw [hcard]
    exact le_antisymm (hle A hAI) hge
  exact @weighted_independent
def H1 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ n : ℕ, 6 ≤ n → n ≤ 12 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤3) →
  (∀ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) →
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7) →
  (∃ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) ∧
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)=7) →
  let P := Q.comap f
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))) →
  ∃ q∈([0x9c7063b12664999b0db0f04209040871c1120,0xc19cc19c04c61318e4ce4db66d80000c08401e] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true
def H2 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ n : ℕ, 13 ≤ n → n ≤ 18 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤3) →
  (∀ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) →
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7) →
  (∃ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) ∧
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)=7) →
  let P := Q.comap f
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))) →
  ∃ q∈([0x7f007f18f1833066466543d0f5826c000000,0x673098f049e0d9c9386c73831980408003300] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  classical
  have seven_twin_quotient : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card≤7)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j → (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)), ∃ (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n),
        6≤n ∧ n≤18 ∧ Function.Surjective f ∧
        (∀ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤3) ∧
        (∀ i j:Fin n,(∀ k,Q.Adj i k↔Q.Adj j k) → i=j) ∧
        Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q ∧
        P=Q.comap f := @packed_seven_twin_quotient
  have weighted_independent : ∀ (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n)
      (hα:∀ S:Finset (Fin 18),(Q.comap f).IsIndepSet (S:Set (Fin 18)) → S.card≤7)
      (h7:∃ S:Finset (Fin 18),S.card=7 ∧ (Q.comap f).IsIndepSet (S:Set (Fin 18))), (∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n)) →
        (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7) ∧
      (∃ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n)) ∧
        (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)=7) := @packed_weighted_independent
  intro h1 h2 P hm hn hα h7
  obtain ⟨n,Q,f,hlo,hhi,hsurj,hfib,htf,hQ,heq⟩:=seven_twin_quotient P hm hα hn
  rw [heq] at hm hn hα h7 ⊢
  obtain ⟨hw,hwe⟩:=weighted_independent n Q f hα h7
  by_cases h:n≤12
  · obtain ⟨q,hq,e,he⟩:=h1 n hlo h Q hQ htf f hsurj hfib hw hwe hm hn hα h7
    have hsub:([0x9c7063b12664999b0db0f04209040871c1120,0xc19cc19c04c61318e4ce4db66d80000c08401e]:List Nat).Sublist [0x7f007f18f1833066466543d0f5826c000000,0x673098f049e0d9c9386c73831980408003300,0x9c7063b12664999b0db0f04209040871c1120,0xc19cc19c04c61318e4ce4db66d80000c08401e] := by decide
    exact ⟨q,hsub.subset hq,e,he⟩
  · obtain ⟨q,hq,e,he⟩:=h2 n (by omega) hhi Q hQ htf f hsurj hfib hw hwe hm hn hα h7
    have hsub:([0x7f007f18f1833066466543d0f5826c000000,0x673098f049e0d9c9386c73831980408003300]:List Nat).Sublist [0x7f007f18f1833066466543d0f5826c000000,0x673098f049e0d9c9386c73831980408003300,0x9c7063b12664999b0db0f04209040871c1120,0xc19cc19c04c61318e4ce4db66d80000c08401e] := by decide
    exact ⟨q,hsub.subset hq,e,he⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
