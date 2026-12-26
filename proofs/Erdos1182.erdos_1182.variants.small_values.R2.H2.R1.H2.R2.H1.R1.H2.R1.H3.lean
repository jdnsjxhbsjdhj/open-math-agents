import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Normalize the exterior of an independent eight-set into balanced
complementary pairs, low centres, high leaves and full-support isolates.
The 69 nonexceptional count profiles have explicit forbidden embeddings
by using exterior vertices or replacing a low centre. The remaining
profile is uniquely the stated graph, with two disjoint triple supports,
three leaves per centre, and two full-support vertices. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H3
namespace E18SparseEight

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem maximal_common (P:SimpleGraph (Fin 18))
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


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem exterior_disjoint (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
    {u v:Fin 18} (ha:P.Adj u v):Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)):=by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  exact (P.isIndepSet_neighborSet_of_triangleFree ht z) (mem_filter.mp hz).2.symm (mem_filter.mp hz').2.symm ha.ne ha


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem matching_supports (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
    (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v)
    (hu:(S.filter (P.Adj u)).card=4) (hv:(S.filter (P.Adj v)).card=4):
    S.filter (P.Adj v)=S\S.filter (P.Adj u):=by
  classical
  have hd:=exterior_disjoint P ht S ha
  apply eq_of_subset_of_card_le
  · intro x hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun h=>Finset.disjoint_left.mp hd h hx⟩
  · rw [card_sdiff_of_subset (filter_subset _ _),hS,hu,hv]

def rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length

def lowGen : Nat→Nat→List (List Nat)
  | 0,_=>[[]]
  | n+1,lo=>((List.range 4).filter fun r=>decide (lo≤r)).flatMap fun r=>(lowGen n r).map (r::·)


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem lowGen_complete (L:List Nat) (lo:Nat) (hs:L.Pairwise (·≤·))
    (hlo:∀ r∈L,lo≤r) (hhi:∀ r∈L,r<4):L∈lowGen L.length lo:=by
  induction L generalizing lo with
  | nil=>simp [lowGen]
  | cons r R ih=>
    rw [List.length_cons,lowGen]
    apply List.mem_flatMap.mpr
    refine ⟨r,List.mem_filter.mpr ⟨List.mem_range.mpr (hhi r List.mem_cons_self),decide_eq_true (hlo r List.mem_cons_self)⟩,?_⟩
    exact List.mem_map.mpr ⟨R,ih r (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp hs).1 (fun x hx=>hhi x (List.mem_cons_of_mem _ hx)),rfl⟩

def lowPairEligible (a:List Nat×Bool):Bool:=decide
    (1≤rowCount a.1 0 ∧ rowCount a.1 0≤3 ∧ 1≤rowCount a.1 1 ∧ rowCount a.1 1≤3 ∧
      (a.2=true→3∉a.1) ∧ ¬(rowCount a.1 0=3 ∧ rowCount a.1 1=3 ∧ 3∉a.1))

def lowPairModels :List (List Nat×Bool):=
  ((lowGen 8 0).flatMap fun L=>[ (L,false),(L,true) ]).filter lowPairEligible

def lowPairEdge (L:List Nat) (e:Bool) (i j:Fin 10):Bool:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  if a<8 then if b<8 then false else (L[a]?.getD 0).testBit (b-8)
  else decide (a≠b) && e

def lowPairMap (c:Nat) (i:Fin 10):Fin 10:=Fin.ofNat 10 (c/10^i.val)

def first8PairCert (a:(List Nat×Bool)×Nat):Bool:=decide
    (Function.Injective (lowPairMap a.2) ∧ ∀ i j:Fin 10,i<j→
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→lowPairEdge a.1.1 a.1.2 (lowPairMap a.2 i) (lowPairMap a.2 j)=false)


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8PairCert_sound (a:(List Nat×Bool)×Nat) (ha:first8PairCert a=true)
    (P:SimpleGraph (Fin 18)) (g:Fin 10↪Fin 18)
    (hg:∀ i j,lowPairEdge a.1.1 a.1.2 i j=true↔P.Adj (g i) (g j)):
    ∃ f:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j):=by
  obtain ⟨hinj,h⟩:=of_decide_eq_true ha
  let f:Fin 10↪Fin 18:=⟨fun i=>g (lowPairMap a.2 i),fun i j he=>hinj (g.injective he)⟩
  refine ⟨f,?_⟩
  intro i j hij hb ha
  have hh:lowPairEdge a.1.1 a.1.2 (lowPairMap a.2 i) (lowPairMap a.2 j)=true:=(hg _ _).mpr ha
  rw [h i j hij hb] at hh
  contradiction

def first8PairTable:List ((List Nat×Bool)×Nat):=[(([0, 0, 0, 0, 0, 0, 0, 3],false),4365210987),(([0, 0, 0, 0, 0, 0, 1, 2],false),3254109876),(([0, 0, 0, 0, 0, 0, 1, 2],true),3254107698),(([0, 0, 0, 0, 0, 0, 1, 3],false),3254190687),(([0, 0, 0, 0, 0, 0, 2, 3],false),3254180697),(([0, 0, 0, 0, 0, 0, 3, 3],false),3254107986),(([0, 0, 0, 0, 0, 1, 1, 2],false),2143097658),(([0, 0, 0, 0, 0, 1, 1, 2],true),2143067598),(([0, 0, 0, 0, 0, 1, 1, 3],false),2143069578),(([0, 0, 0, 0, 0, 1, 2, 2],false),2143078659),(([0, 0, 0, 0, 0, 1, 2, 2],true),2143760589),(([0, 0, 0, 0, 0, 1, 2, 3],false),2164305987),(([0, 0, 0, 0, 0, 1, 3, 3],false),2143059768),(([0, 0, 0, 0, 0, 2, 2, 3],false),2143068579),(([0, 0, 0, 0, 0, 2, 3, 3],false),2143058769),(([0, 0, 0, 0, 0, 3, 3, 3],false),2143079658),(([0, 0, 0, 0, 1, 1, 1, 2],false),1032967548),(([0, 0, 0, 0, 1, 1, 1, 2],true),1032657498),(([0, 0, 0, 0, 1, 1, 2, 2],false),1032547698),(([0, 0, 0, 0, 1, 1, 2, 2],true),1032547698),(([0, 0, 0, 0, 1, 1, 2, 3],false),1032546978),(([0, 0, 0, 0, 1, 2, 2, 2],false),1032768549),(([0, 0, 0, 0, 1, 2, 2, 2],true),1032764589),(([0, 0, 0, 0, 1, 2, 2, 3],false),1032654879),(([0, 0, 0, 0, 1, 2, 3, 3],false),1032549768),(([0, 0, 0, 1, 1, 1, 2, 2],false),1072546938),(([0, 0, 0, 1, 1, 1, 2, 2],true),1072546938),(([0, 0, 0, 1, 1, 2, 2, 2],false),1042763859),(([0, 0, 0, 1, 1, 2, 2, 2],true),1042763859),(([0, 0, 0, 1, 1, 2, 2, 3],false),1062435978)]


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8PairTableKeys:first8PairTable.map Prod.fst=lowPairModels:=by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8PairTableOK:first8PairTable.all first8PairCert=true:=by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_pair_model_embed (L:List Nat) (e:Bool) (hlen:L.length=8) (hs:L.Pairwise (·≤·))
    (hhi:∀ x∈L,x<4) (hvalid:lowPairEligible (L,e)=true)
    (P:SimpleGraph (Fin 18)) (g:Fin 10↪Fin 18)
    (hg:∀ i j,lowPairEdge L e i j=true↔P.Adj (g i) (g j)):
    ∃ f:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j):=by
  have hL:=lowGen_complete L 0 hs (fun _ _=>Nat.zero_le _) hhi
  rw [hlen] at hL
  have hmem:(L,e)∈lowPairModels:=by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨L,hL,?_⟩,hvalid⟩
    cases e <;> simp
  rw [←first8PairTableKeys] at hmem
  obtain ⟨⟨⟨L',e'⟩,c⟩,hm,he⟩:=List.mem_map.mp hmem
  change (L',e')=(L,e) at he
  rw [Prod.mk.injEq] at he
  obtain ⟨hL',he'⟩:=he
  subst L'
  subst e'
  exact first8PairCert_sound ((L,e),c) (List.all_eq_true.mp first8PairTableOK _ hm) P g hg

def encode2 (p:Fin 2→Bool):Fin 4:=Fin.ofNat 4 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0))


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem encode2_spec (p:Fin 2→Bool) (i:Fin 2):(encode2 p).val.testBit i.val=p i:=by decide +revert


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem encode2_both (p:Fin 2→Bool):(encode2 p).val=3↔p 0=true ∧ p 1=true:=by decide +revert

noncomputable def supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)

noncomputable def lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem support_positive (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
    (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u:Fin 18) (hu:u∉S):1≤(supp P S u).card:=by
  classical
  by_contra! h
  have h0:supp P S u=∅:=card_eq_zero.mp (by omega)
  have hi:P.IsIndepSet ((insert u S:Finset (Fin 18)):Set (Fin 18)):=by
    intro a ha b hb hne had
    rcases mem_insert.mp ha with he|hSa <;> rcases mem_insert.mp hb with he'|hSb
    · exact hne (he.trans he'.symm)
    · subst a
      have hm:b∈S.filter (P.Adj u):=mem_filter.mpr ⟨hSb,had⟩
      unfold supp at h0
      rw [h0] at hm
      exact notMem_empty _ hm
    · subst b
      have hm:a∈S.filter (P.Adj u):=mem_filter.mpr ⟨hSa,had.symm⟩
      unfold supp at h0
      rw [h0] at hm
      exact notMem_empty _ hm
    · exact hI hSa hSb hne had
  have H:=hα _ hi
  rw [card_insert_of_notMem hu,hS] at H
  omega


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem adjacent_support_sum (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (S:Finset (Fin 18)) (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v):
    (supp P S u).card+(supp P S v).card≤8:=by
  classical
  have H:=card_le_card (union_subset (filter_subset (P.Adj u) S) (filter_subset (P.Adj v) S))
  rw [card_union_of_disjoint (exterior_disjoint P ht S ha),hS] at H
  exact H


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem missing_has_outside (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (u:Fin 18) (hu:u∉S) (s:Fin 18) (hs:s∈S) (hna:¬P.Adj u s):
    ∃ v∉S,P.Adj u v ∧ P.Adj v s:=by
  have hne:u≠s:=fun he=>hu (by simpa [he] using hs)
  obtain ⟨v,hv,hs'⟩:=maximal_common P hm hne hna
  exact ⟨v,fun hvS=>hI hs hvS hs'.ne hs',hv,hs'.symm⟩

noncomputable def extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S

noncomputable def balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4

noncomputable def highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7

noncomputable def fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem category_partition (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8):
    lows P S∪balSet P S∪highSet P S∪fullSet P S=extSet S:=by
  ext u
  have h:(supp P S u).card≤8:=by rw [←hS];exact card_le_card (filter_subset _ _)
  simp only [lows,balSet,highSet,fullSet,extSet,mem_union,mem_filter]
  constructor
  · tauto
  · intro hu
    by_cases h3:(supp P S u).card≤3
    · exact Or.inl (Or.inl (Or.inl ⟨hu,h3⟩))
    · by_cases h4:(supp P S u).card=4
      · exact Or.inl (Or.inl (Or.inr ⟨hu,h4⟩))
      · by_cases h7:(supp P S u).card≤7
        · exact Or.inl (Or.inr ⟨hu,by omega,h7⟩)
        · exact Or.inr ⟨hu,by omega⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem category_disjoint (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):
    Disjoint (lows P S) (balSet P S) ∧
    Disjoint (lows P S∪balSet P S) (highSet P S) ∧
    Disjoint (lows P S∪balSet P S∪highSet P S) (fullSet P S):=by
  refine ⟨?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp only [lows,balSet,extSet,mem_filter] at hu hv
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp only [lows,balSet,highSet,extSet,mem_union,mem_filter] at hu hv
    rcases hu with hu|hu <;> omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp only [lows,balSet,highSet,fullSet,extSet,mem_union,mem_filter] at hu hv
    rcases hu with (hu|hu)|hu <;> omega


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem category_card (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8):
    (lows P S).card+(balSet P S).card+(highSet P S).card+(fullSet P S).card=10:=by
  obtain ⟨d1,d2,d3⟩:=category_disjoint P S
  have h: (extSet S).card=10:=by unfold extSet;rw [card_sdiff_of_subset (subset_univ _),hS];decide
  rw [←category_partition P S hS,card_union_of_disjoint d3,card_union_of_disjoint d2,card_union_of_disjoint d1] at h
  exact h


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem even_card_of_unique (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18))
    (h:∀ u∈A,∃! v,v∈A ∧ P.Adj u v):Even A.card:=by
  classical
  let F:A→A:=fun x=>let v:=Classical.choose (h x.val x.property).exists
    ⟨v,(Classical.choose_spec (h x.val x.property).exists).1⟩
  have hf (x:A):P.Adj x.val (F x).val:=(Classical.choose_spec (h x.val x.property).exists).2
  have huniq (x y:A) (ha:P.Adj x.val y.val):y=F x:=by
    apply Subtype.ext
    obtain ⟨z,hz,huz⟩:=h x.val x.property
    exact (huz y.val ⟨y.property,ha⟩).trans (huz (F x).val ⟨(F x).property,hf x⟩).symm
  have hinv:Function.Involutive F:=fun x=>(huniq _ _ (hf x).symm).symm
  have hne (x:A):x≠F x:=fun he=>(hf x).ne (congrArg Subtype.val he)
  let C:Finset A:=univ.filter fun x=>x.val<(F x).val
  let D:Finset A:=univ.filter fun x=>(F x).val<x.val
  let e:A≃A:=⟨F,F,hinv,hinv⟩
  have hCD:C.map e.toEmbedding=D:=by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩:=mem_map.mp hx
      change F y=x at he
      subst x
      exact mem_filter.mpr ⟨mem_univ _,by rw [hinv y];exact (mem_filter.mp hy).2⟩
    · intro hx
      refine mem_map.mpr ⟨F x,mem_filter.mpr ⟨mem_univ _,?_⟩,hinv x⟩
      rw [hinv x]
      exact (mem_filter.mp hx).2
  have hd:Disjoint C D:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact lt_asymm (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hu:C∪D=univ:=by
    ext x
    simp only [C,D,mem_union,mem_filter,mem_univ,true_and,iff_true]
    exact lt_or_gt_of_ne (fun he=>hne x (Subtype.ext he))
  have he:C.card=D.card:=by rw [←hCD,card_map]
  have H:=card_union_of_disjoint hd
  rw [hu,←he] at H
  refine ⟨C.card,?_⟩
  simpa using H


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem dense_full_no (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (ha:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    {u v:Fin 18} (hu:u∈fullSet P S) (hv:v∉S):¬P.Adj u v:=by
  intro h
  have H:=adjacent_support_sum P ht S hS h
  have hp:=support_positive P S hS hI ha v hv
  have h8:(supp P S u).card=8:=(mem_filter.mp hu).2
  omega


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem dense_matching_index (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (T S:Finset (Fin 18)) (k:Nat) (hT:T.card=2*k) (s₀:Fin 18) (hs₀:s₀∈S)
    (hmatch:∀ u∈T,∃! v,v∈T ∧ P.Adj u v)
    (hc:∀ u v,u∈T→v∈T→P.Adj u v→S.filter (P.Adj v)=S\S.filter (P.Adj u)):
    ∃ e:(Fin k×Bool)↪Fin 18,
      (∀ i,e i∈T) ∧ (∀ x∈T,∃ i,e i=x) ∧
      (∀ i j,P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2) ∧
      (∀ i:Fin k,¬P.Adj s₀ (e (i,true))) :=by
  classical
  let F:T→T:=fun x=>let v:=Classical.choose (hmatch x.val x.property).exists
    ⟨v,(Classical.choose_spec (hmatch x.val x.property).exists).1⟩
  have hF (x:T):P.Adj x.val (F x).val:=(Classical.choose_spec (hmatch x.val x.property).exists).2
  have huniq (x y:T) (hy:P.Adj x.val y.val):y=F x:=by
    apply Subtype.ext
    obtain ⟨z,hz,huz⟩:=(hmatch x.val x.property)
    exact (huz y.val ⟨y.property,hy⟩).trans (huz (F x).val ⟨(F x).property,hF x⟩).symm
  have hinv:Function.Involutive F:=fun x=>(huniq (F x) x (hF x).symm).symm
  have hfne (x:T):x≠F x:=fun he=>(hF x).ne (congrArg Subtype.val he)
  let A:Finset T:=univ.filter fun x=>x.val<(F x).val
  let B:Finset T:=univ.filter fun x=>(F x).val<x.val
  let FE:T≃T:=⟨F,F,hinv,hinv⟩
  have hAB:A.map FE.toEmbedding=B:=by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩:=mem_map.mp hx
      change F y=x at he
      subst x
      exact mem_filter.mpr ⟨mem_univ _,by rw [hinv y];exact (mem_filter.mp hy).2⟩
    · intro hx
      refine mem_map.mpr ⟨F x,mem_filter.mpr ⟨mem_univ _,?_⟩,hinv x⟩
      rw [hinv x]
      exact (mem_filter.mp hx).2
  have hd:Disjoint A B:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (lt_asymm (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have hu:A∪B=univ:=by
    ext x
    simp only [A,B,mem_union,mem_filter,mem_univ,true_and,iff_true]
    have hne:x.val≠(F x).val:=fun h=>hfne x (Subtype.ext h)
    exact lt_or_gt_of_ne hne
  have hab:A.card=B.card:=by rw [←hAB,card_map]
  have hn: (univ:Finset T).card=2*k:=by simp [hT]
  have hsum:=card_union_of_disjoint hd
  rw [hu,hn,←hab] at hsum
  have hA:A.card=k:=by omega
  let a:Fin k≃A:=Fintype.equivOfCardEq (by simp [hA])
  let X (k:Fin k):T:=(a k).val
  have hXA (k:Fin k):X k∈A:=(a k).property
  have hXinj:Function.Injective X:=fun i j he=>a.injective (Subtype.ext he)
  let G (k:Fin k) (side:Bool):T:=
    if P.Adj s₀ (X k).val then (if side then F (X k) else X k)
    else (if side then X k else F (X k))
  have hGpair (k:Fin k) (s:Bool):G k (!s)=F (G k s):=by
    cases s <;> by_cases h:P.Adj s₀ (X k).val <;> simp [G,h] <;> exact (hinv _).symm
  have hGclass (k:Fin k) (s:Bool):G k s=X k ∨ G k s=F (X k):=by
    cases s <;> by_cases h:P.Adj s₀ (X k).val <;> simp [G,h]
  have hFXB (k:Fin k):F (X k)∈B:=by
    rw [←hAB]
    exact mem_map.mpr ⟨X k,hXA k,rfl⟩
  have hsame (i j:Fin k) (s t:Bool) (he:G i s=G j t):i=j:=by
    rcases hGclass i s with h1|h1 <;> rcases hGclass j t with h2|h2
    · exact hXinj (h1.symm.trans (he.trans h2))
    · exact (Finset.disjoint_left.mp hd (hXA i) ((h1.symm.trans (he.trans h2)).symm ▸ hFXB j)).elim
    · exact (Finset.disjoint_left.mp hd (hXA j) ((h2.symm.trans (he.symm.trans h1)).symm ▸ hFXB i)).elim
    · exact hXinj (hinv.injective (h1.symm.trans (he.trans h2)))
  have boolOther:∀ s t:Bool,s≠t→t=!s:=by decide
  have boolNe:∀ s:Bool,s≠!s:=by decide
  have hGinj:Function.Injective (fun x:Fin k×Bool=>G x.1 x.2):=by
    intro ⟨i,s⟩ ⟨j,t⟩ he
    have h:=hsame i j s t he
    subst j
    change G i s=G i t at he
    have hst:s=t:=by
      by_contra hne
      have ht:t=!s:=boolOther s t hne
      rw [ht,hGpair] at he
      exact hfne (G i s) he
    subst t;rfl
  let e:(Fin k×Bool)↪Fin 18:=⟨fun i=>(G i.1 i.2).val,fun i j he=>hGinj (Subtype.ext he)⟩
  have hsurj:Function.Surjective (fun i:Fin k×Bool=>G i.1 i.2):=by
    apply (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [hT,Nat.mul_comm]))).mp
    exact hGinj
  have hAdj (i j:Fin k×Bool):P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2:=by
    constructor
    · intro ha
      have he:G j.1 j.2=F (G i.1 i.2):=huniq _ _ ha
      rw [←hGpair] at he
      have hh:(j.1,j.2)=(i.1,!i.2):=hGinj he
      exact ⟨(congrArg Prod.fst hh).symm,fun h=>boolNe i.2 (h.trans (congrArg Prod.snd hh))⟩
    · rintro ⟨h1,h2⟩
      obtain ⟨i,s⟩:=i
      obtain ⟨j,t⟩:=j
      dsimp at h1 h2
      subst j
      have he:t=!s:=boolOther s t h2
      subst t
      change P.Adj (G i s).val (G i (!s)).val
      rw [hGpair]
      exact hF _
  have hpos (i:Fin k):¬P.Adj s₀ (e (i,true)):=by
    change ¬P.Adj s₀ (G i true).val
    by_cases h:P.Adj s₀ (X i).val
    · have hd:=exterior_disjoint P ht S (hF (X i))
      simp only [G,if_pos h]
      intro ha
      exact Finset.disjoint_left.mp hd (mem_filter.mpr ⟨hs₀,h.symm⟩)
        (mem_filter.mpr ⟨hs₀,ha.symm⟩)
    · simpa [G,h] using h
  refine ⟨e,fun i=>(G i.1 i.2).property,?_,hAdj,hpos⟩
  intro x hx
  obtain ⟨i,hi⟩:=hsurj ⟨x,hx⟩
  exact ⟨i,congrArg Subtype.val hi⟩

def denseEdge (l b h0 h1 mode : Nat) (i j : Fin 10) : Bool :=
  let x := min i.val j.val
  let y := max i.val j.val
  let c := 2*b
  let h := c+l
  let f := h+h0+h1
  if x=y then false else
  if mode=3 then
    decide ((x=0 ∨ x=1) ∧ (5≤y ∧ y≤6) ∨ (5≤x ∧ x≤6) ∧ y=7 ∨ (x=0 ∨ x=7) ∧ 8≤y)
  else
    let swap := fun z => mode≠0 ∧ z=c+mode-1
    if swap x ∨ swap y then
      let v := if swap x then y else x
      decide (v<c ∧ v%2=0 ∨ f≤v ∨
        (mode=1 ∧ h+h0≤v ∧ v<f) ∨
        (mode=2 ∧ h≤v ∧ v<h+h0))
    else decide (y<c ∧ x/2=y/2 ∨ c≤x ∧ y<h ∨
      x=c ∧ h≤y ∧ y<h+h0 ∨ x=c+1 ∧ h+h0≤y ∧ y<f)

def denseMap (a:List Nat) (i:Fin 10):Fin 10:=⟨a[i.val]?.getD 0 % 10, Nat.mod_lt _ (by decide)⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_pair_embed (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
    (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18))) (u v:Fin 18)
    (hu:u∉S) (hv:v∉S) (hne:u≠v) (hnuv:¬P.Adj u v)
    (hlo:(S.filter (fun x=>P.Adj u x∨P.Adj v x)).card≤4) :
    ∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j):=by
  classical
  obtain ⟨V,hNV,hVS,hV⟩:=exists_subsuperset_card_eq (filter_subset (fun x=>P.Adj u x∨P.Adj v x) S) hlo (by omega)
  let W:=S\V
  have hW:W.card=4:=by rw [show W=S\V from rfl,card_sdiff_of_subset hVS,hS,hV]
  let J:Finset (Fin 10):={1,2,4,5}
  let K:Finset (Fin 10):=univ\({0,3}∪J)
  have hJ:J.card=4:=by decide
  have hK:K.card=4:=by decide
  let a:J≃V:=Fintype.equivOfCardEq (by simp [hJ,hV])
  let b:K≃W:=Fintype.equivOfCardEq (by simp [hK,hW])
  let F (i:Fin 10):Fin 18:=if hi:i=0 then u else if hv:i=3 then v else if hj:i∈J then (a ⟨i,hj⟩).val
    else (b ⟨i,mem_sdiff.mpr ⟨mem_univ _,by simp [hi,hv,hj]⟩⟩).val
  have hFS (i:Fin 10) (hi:i≠0) (hi3:i≠3):F i∈S:=by
    by_cases hh:i∈J
    · simp only [F,dif_neg hi,dif_neg hi3,dif_pos hh]
      exact hVS (a ⟨i,hh⟩).property
    · simp only [F,dif_neg hi,dif_neg hi3,dif_neg hh]
      exact (mem_sdiff.mp (b _).property).1
  have fi:Function.Injective F:=by
    intro i j hh
    by_cases hi:i=0
    · subst i
      by_cases hj:j=0
      · exact hj.symm
      · by_cases hj3:j=3
        · exact (hne (by simpa [F,hj,hj3] using hh)).elim
        · have hmem:F 0∈S:=hh.symm ▸ hFS j hj hj3
          exact (hu (by simpa [F] using hmem)).elim
    · by_cases hj:j=0
      · subst j
        by_cases hi3:i=3
        · exact (hne (by simpa [F,hi,hi3] using hh.symm)).elim
        · have hmem:F 0∈S:=hh ▸ hFS i hi hi3
          exact (hu (by simpa [F] using hmem)).elim
      · by_cases hi3:i=3
        · subst i
          by_cases hj3:j=3
          · exact hj3.symm
          · have hmem:F 3∈S:=hh.symm ▸ hFS j hj hj3
            exact (hv (by simpa [F] using hmem)).elim
        · by_cases hj3:j=3
          · subst j
            have hmem:F 3∈S:=hh ▸ hFS i hi hi3
            exact (hv (by simpa [F] using hmem)).elim
          · by_cases hIi:i∈J <;> by_cases hJj:j∈J
            · simp only [F,dif_neg hi,dif_neg hi3,dif_neg hj,dif_neg hj3,dif_pos hIi,dif_pos hJj] at hh
              exact congrArg Subtype.val (a.injective (Subtype.ext hh))
            · simp only [F,dif_neg hi,dif_neg hi3,dif_neg hj,dif_neg hj3,dif_pos hIi,dif_neg hJj] at hh
              exact ((mem_sdiff.mp (b ⟨j,mem_sdiff.mpr ⟨mem_univ _,by simp [hj,hj3,hJj]⟩⟩).property).2
                (hh ▸ (a ⟨i,hIi⟩).property)).elim
            · simp only [F,dif_neg hi,dif_neg hi3,dif_neg hj,dif_neg hj3,dif_neg hIi,dif_pos hJj] at hh
              exact ((mem_sdiff.mp (b ⟨i,mem_sdiff.mpr ⟨mem_univ _,by simp [hi,hi3,hIi]⟩⟩).property).2
                (hh.symm ▸ (a ⟨j,hJj⟩).property)).elim
            · simp only [F,dif_neg hi,dif_neg hi3,dif_neg hj,dif_neg hj3,dif_neg hIi,dif_neg hJj] at hh
              exact congrArg Subtype.val (b.injective (Subtype.ext hh))
  let f:Fin 10↪Fin 18:=⟨F,fi⟩
  refine ⟨f,?_⟩
  have hbitJ:∀ i j:Fin 10, i<j→((i=0∨i=3)∧j∈J ∨ (j=0∨j=3)∧i∈J)→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=true:=by decide
  have hWmem (i:Fin 10) (hi:i≠0) (hi3:i≠3) (hn:i∉J):F i∈W:=by
    simp only [F,dif_neg hi,dif_neg hi3,dif_neg hn]
    exact (b _).property
  have hnon (i:Fin 10) (hi:i≠0) (hi3:i≠3) (hn:i∉J):
      ¬P.Adj u (F i) ∧ ¬P.Adj v (F i):=by
    have hm:=mem_sdiff.mp (hWmem i hi hi3 hn)
    constructor
    · intro h;exact hm.2 (hNV (mem_filter.mpr ⟨hm.1,Or.inl h⟩))
    · intro h;exact hm.2 (hNV (mem_filter.mpr ⟨hm.1,Or.inr h⟩))
  intro i j hij hbit
  change ¬P.Adj (F i) (F j)
  have hj:j≠0:=by omega
  by_cases hi:i=0
  · subst i
    by_cases hj3:j=3
    · simpa [F,hj3] using hnuv
    · have hn:j∉J:=by intro h;rw [hbitJ 0 j hij (Or.inl ⟨Or.inl rfl,h⟩)] at hbit;contradiction
      simpa [F] using (hnon j hj hj3 hn).1
  · by_cases hi3:i=3
    · subst i
      have hj3:j≠3:=hij.ne'
      have hn:j∉J:=by intro h;rw [hbitJ 3 j hij (Or.inl ⟨Or.inr rfl,h⟩)] at hbit;contradiction
      simpa [F] using (hnon j hj hj3 hn).2
    · by_cases hj3:j=3
      · subst j
        have hn:i∉J:=by intro h;rw [hbitJ i 3 hij (Or.inr ⟨Or.inr rfl,h⟩)] at hbit;contradiction
        have h:= (hnon i hi hi3 hn).2
        simpa [F] using (fun ha=>h ha.symm : ¬P.Adj (F i) v)
      · exact hI (hFS i hi hi3) (hFS j hj hj3) (fi.ne hij.ne)


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_low_pair_structure (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (u v:Fin 18) (hu:u∉S) (hv:v∉S) (hne:u≠v)
    (hlo:1≤(S.filter (P.Adj u)).card ∧ (S.filter (P.Adj u)).card≤3)
    (hlo':1≤(S.filter (P.Adj v)).card ∧ (S.filter (P.Adj v)).card≤3):
    (S.filter (P.Adj u)).card=3 ∧ (S.filter (P.Adj v)).card=3 ∧
      Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)):=by
  classical
  let x:Fin 2→Fin 18:=![u,v]
  let code (s:Fin 18):Nat:=(encode2 (fun k=>decide (P.Adj (x k) s))).val
  let l:=S.toList.mergeSort (fun a b=>decide (code a≤code b))
  let L:=l.map code
  have hp:l.Perm S.toList:=List.mergeSort_perm _ _
  have hl:l.length=8:=hp.length_eq.trans (by simp [hS])
  have hnL:l.Nodup:=hp.nodup_iff.mpr S.nodup_toList
  have hs (z:Fin 18):z∈l↔z∈S:=hp.mem_iff.trans Finset.mem_toList
  have hlen:L.length=8:=by simp [L,hl]
  have hsort:L.Pairwise (·≤·):=by
    apply List.pairwise_map.mpr
    apply (List.pairwise_mergeSort
      (le:=fun a b:Fin 18=>decide (code a≤code b))
      (fun a b c hab hbc=>decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b=>by rcases le_total (code a) (code b) with h|h <;> simp [h]) _).imp
    exact fun h=>of_decide_eq_true h
  have hbit (z:Fin 18) (k:Fin 2):(code z).testBit k.val=decide (P.Adj (x k) z):=encode2_spec _ _
  have hhi:∀ a∈L,a<4:=by
    intro a ha;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha
    exact (encode2 _).isLt
  have hcount (k:Fin 2):rowCount L (Fin.castAdd 3 k)=(S.filter (P.Adj (x k))).card:=by
    unfold rowCount L
    rw [List.filter_map,List.length_map]
    have he:(fun z=>(code z).testBit (Fin.castAdd 3 k).val)=(fun z=>decide (P.Adj (x k) z)):=by funext z;exact hbit z k
    change (l.filter (fun z=>(code z).testBit (Fin.castAdd 3 k).val)).length=_
    rw [he,(hp.filter _).length_eq]
    have hL:(S.toList.filter (fun z=>decide (P.Adj (x k) z))).length=(S.filter (P.Adj (x k))).card:=by
      have heq:(S.toList.filter (fun z=>decide (P.Adj (x k) z))).toFinset=S.filter (P.Adj (x k)):=by ext z;simp
      rw [←heq,List.toFinset_card_of_nodup ((S.nodup_toList).filter _)]
    exact hL
  have hcu:rowCount L 0=(S.filter (P.Adj u)).card:=hcount 0
  have hcv:rowCount L 1=(S.filter (P.Adj v)).card:=hcount 1
  have hboth:3∈L↔∃ z∈S,P.Adj u z ∧ P.Adj v z:=by
    constructor
    · intro h
      obtain ⟨z,hz,he⟩:=List.mem_map.mp h
      have hb:decide (P.Adj (x 0) z)=true ∧ decide (P.Adj (x 1) z)=true:=
        (encode2_both _).mp he
      exact ⟨z,(hs _).mp hz,of_decide_eq_true hb.1,of_decide_eq_true hb.2⟩
    · rintro ⟨z,hz,huz,hvz⟩
      exact List.mem_map.mpr ⟨z,(hs _).mpr hz,(encode2_both _).mpr ⟨decide_eq_true huz,decide_eq_true hvz⟩⟩
  have hdis:3∉L↔Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)):=by
    constructor
    · intro h
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact h (hboth.mpr ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2,(mem_filter.mp hz').2⟩)
    · intro h hh
      obtain ⟨z,hz,hu,hv⟩:=hboth.mp hh
      exact Finset.disjoint_left.mp h (mem_filter.mpr ⟨hz,hu⟩) (mem_filter.mpr ⟨hz,hv⟩)
  by_contra hno
  let edge:Bool:=decide (P.Adj u v)
  have hvalid:lowPairEligible (L,edge)=true:=by
    apply decide_eq_true
    refine ⟨by rw [hcu];exact hlo.1,by rw [hcu];exact hlo.2,by rw [hcv];exact hlo'.1,by rw [hcv];exact hlo'.2,?_,?_⟩
    · intro he
      exact hdis.mpr (exterior_disjoint P ht S (of_decide_eq_true he))
    · rintro ⟨h1,h2,h3⟩
      exact hno ⟨hcu.symm.trans h1,hcv.symm.trans h2,hdis.mp h3⟩
  let g (i:Fin 10):Fin 18:=if hi:i.val<8 then l[i.val]'(by omega) else if i.val=8 then u else v
  have gS (i:Fin 10) (hi:i.val<8):g i∈S:=by
    simp only [g,dif_pos hi]
    exact (hs _).mp (List.getElem_mem _)
  have gNot (i:Fin 10) (hi:¬i.val<8):g i∉S:=by
    simp only [g,dif_neg hi]
    split <;> assumption
  have gi:Function.Injective g:=by
    intro i j he
    by_cases hi:i.val<8 <;> by_cases hj:j.val<8
    · simp only [g,dif_pos hi,dif_pos hj] at he
      exact Fin.ext ((List.getElem_inj hnL).mp he)
    · exact (gNot j hj (he ▸ gS i hi)).elim
    · exact (gNot i hi (he.symm ▸ gS j hj)).elim
    · simp only [g,dif_neg hi,dif_neg hj] at he
      by_cases h1:i.val=8 <;> by_cases h2:j.val=8 <;> simp [h1,h2] at he
      · exact Fin.ext (h1.trans h2.symm)
      · exact (hne he).elim
      · exact (hne he.symm).elim
      · exact Fin.ext (by omega)
  have hc (i:Fin 10) (hi:i.val<8) (k:Fin 2):
      (L[i.val]?.getD 0).testBit k.val=decide (P.Adj (x k) (g i)):=by
    rw [List.getElem?_eq_getElem (by omega : i.val<L.length)]
    simp only [Option.getD_some,L,List.getElem_map,g,dif_pos hi]
    exact hbit _ _
  have hAdjOrd (i j:Fin 10) (hij:i.val≤j.val):lowPairEdge L edge i j=true↔P.Adj (g i) (g j):=by
    unfold lowPairEdge
    rw [min_eq_left hij,max_eq_right hij]
    by_cases hi:i.val<8 <;> by_cases hj:j.val<8
    · simp only [hi,hj,if_true,Bool.false_eq_true,false_iff]
      intro ha;exact hI (gS i hi) (gS j hj) ha.ne ha
    · simp only [hi,hj,if_true,if_false]
      let k:Fin 2:=⟨j.val-8,by omega⟩
      change (L[i.val]?.getD 0).testBit k.val=true↔P.Adj (g i) (g j)
      rw [hc i hi k,decide_eq_true_eq,P.adj_comm]
      have he:x k=g j:=by
        by_cases h:j.val=8
        · have hk:k=0:=Fin.ext (by simp [k,h])
          simp [g,hj,h,hk,x]
        · have hk:k=1:=Fin.ext (by dsimp [k];omega)
          simp [g,hj,h,hk,x]
      rw [he]
    · omega
    · simp only [hi,if_false,Bool.and_eq_true,decide_eq_true_eq,g,dif_neg hi,dif_neg hj]
      by_cases h1:i.val=8 <;> by_cases h2:j.val=8
      · simp [h1,h2]
      · simp [h1,h2,Ne.symm h2,edge]
      · omega
      · have he:i.val=j.val:=by omega
        simp [h1,h2,he]
  have hg (i j:Fin 10):lowPairEdge L edge i j=true↔P.Adj (g i) (g j):=by
    rcases le_total i.val j.val with h|h
    · exact hAdjOrd i j h
    · have he:lowPairEdge L edge i j=lowPairEdge L edge j i:=by simp [lowPairEdge,min_comm,max_comm]
      rw [he,hAdjOrd j i h,P.adj_comm]
  exact hn (first8_pair_model_embed L edge hlen hsort hhi hvalid P ⟨g,gi⟩ hg)


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_two_low_neighbors_impossible (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u:Fin 18) (hu4:4≤(supp P S u).card) (v w:Fin 18)
    (hv:v∉S) (hw:w∉S) (hv3:(supp P S v).card≤3) (hw3:(supp P S w).card≤3)
    (huv:P.Adj u v) (huw:P.Adj u w):v=w:=by
  classical
  by_contra hne
  obtain ⟨hv3',hw3',hd⟩:=first8_low_pair_structure P ht hn S hS hI v w hv hw hne
    ⟨support_positive P S hS hI hα v hv,hv3⟩ ⟨support_positive P S hS hI hα w hw,hw3⟩
  have hdv:=exterior_disjoint P ht S huv
  have hdw:=exterior_disjoint P ht S huw
  have hD:Disjoint (supp P S v∪supp P S w) (supp P S u):=disjoint_union_left.mpr ⟨hdv.symm,hdw.symm⟩
  have H:=card_le_card (union_subset (union_subset (filter_subset (P.Adj v) S) (filter_subset (P.Adj w) S)) (filter_subset (P.Adj u) S))
  change (supp P S v∪supp P S w∪supp P S u).card≤S.card at H
  rw [card_union_of_disjoint hD] at H
  change ((S.filter (P.Adj v))∪(S.filter (P.Adj w))).card+(supp P S u).card≤S.card at H
  rw [card_union_of_disjoint hd,hv3',hw3',hS] at H
  omega


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_balanced_partner (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u:Fin 18) (hu:u∉S) (hu4:(supp P S u).card=4):
    ∃! v,v∉S ∧ (supp P S v).card=4 ∧ P.Adj u v:=by
  classical
  have hex:∃ v,v∉S ∧ (supp P S v).card=4 ∧ P.Adj u v:=by
    by_contra! h
    have hproper:(supp P S u).card<S.card:=by omega
    have hns:¬S⊆supp P S u:=fun h=>(not_le_of_gt hproper) (card_le_card h)
    obtain ⟨s,hs,hns'⟩:=Finset.not_subset.mp hns
    obtain ⟨v,hv,huv,hvs⟩:=missing_has_outside P hm S hI u hu s hs (fun ha=>hns' (mem_filter.mpr ⟨hs,ha⟩))
    have hsum:=adjacent_support_sum P hm.1 S hS huv
    have hv3:(supp P S v).card≤3:=by
      have hne:=h v hv
      have h4:(supp P S v).card≠4:=fun he=>hne he huv
      omega
    have hC:(supp P S u∪supp P S v).card≤7:=by
      have hd:Disjoint (supp P S u) (supp P S v):=exterior_disjoint P hm.1 S huv
      rw [card_union_of_disjoint hd,hu4];omega
    have hproper':(supp P S u∪supp P S v).card<S.card:=by omega
    have hns2:¬S⊆supp P S u∪supp P S v:=fun h=>(not_le_of_gt hproper') (card_le_card h)
    obtain ⟨t,ht,hnt⟩:=Finset.not_subset.mp hns2
    obtain ⟨w,hw,huw,hwt⟩:=missing_has_outside P hm S hI u hu t ht (fun ha=>hnt (mem_union_left _ (mem_filter.mpr ⟨ht,ha⟩)))
    have hsumw:=adjacent_support_sum P hm.1 S hS huw
    have hw3:(supp P S w).card≤3:=by
      have hne:=h w hw
      have h4:(supp P S w).card≠4:=fun he=>hne he huw
      omega
    have he:=first8_two_low_neighbors_impossible P hm.1 hn S hS hI hα u (by omega) v w hv hw hv3 hw3 huv huw
    subst w
    exact hnt (mem_union_right _ (mem_filter.mpr ⟨ht,hwt⟩))
  obtain ⟨v,hv,hv4,huv⟩:=hex
  refine ⟨v,⟨hv,hv4,huv⟩,?_⟩
  intro w ⟨hw,hw4,huw⟩
  by_contra hne
  have hna:¬P.Adj w v:=fun ha=>(P.isIndepSet_neighborSet_of_triangleFree hm.1 u) huw huv hne ha
  apply hn
  apply first8_pair_embed P S hS hI w v hw hv hne hna
  change (S.filter (fun x=>P.Adj w x∨P.Adj v x)).card≤4
  have hF:S.filter (fun x=>P.Adj w x∨P.Adj v x)=supp P S w∪supp P S v:=by ext x;simp [supp,and_or_left]
  rw [hF]
  have hwc:supp P S w=S\supp P S u:=matching_supports P hm.1 S hS huw hu4 hw4
  have hvc:supp P S v=S\supp P S u:=matching_supports P hm.1 S hS huv hu4 hv4
  rw [hwc,hvc,union_idempotent]
  change (S\S.filter (P.Adj u)).card≤4
  rw [card_sdiff_of_subset (filter_subset _ _),hS]
  exact Nat.sub_le_sub_left (show 4≤(S.filter (P.Adj u)).card by exact le_of_eq hu4.symm) 8


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_high_unique_low (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u:Fin 18) (hu:u∉S) (hu5:5≤(supp P S u).card) (hu7:(supp P S u).card≤7):
    ∃ v, v∉S ∧ (supp P S v).card≤3 ∧ P.Adj u v ∧
      (∀ w∉S,P.Adj u w→w=v) ∧ supp P S v=S\supp P S u:=by
  classical
  have hproper:(supp P S u).card<S.card:=by omega
  have hns:¬S⊆supp P S u:=fun h=>(not_le_of_gt hproper) (card_le_card h)
  obtain ⟨s,hs,hns'⟩:=Finset.not_subset.mp hns
  obtain ⟨v,hv,huv,hvs⟩:=missing_has_outside P hm S hI u hu s hs (fun ha=>hns' (mem_filter.mpr ⟨hs,ha⟩))
  have hv3:(supp P S v).card≤3:=by have h:=adjacent_support_sum P hm.1 S hS huv;omega
  have huniq (w:Fin 18) (hw:w∉S) (huw:P.Adj u w):w=v:=by
    have hw3:(supp P S w).card≤3:=by have h:=adjacent_support_sum P hm.1 S hS huw;omega
    exact first8_two_low_neighbors_impossible P hm.1 hn S hS hI hα u (by omega) w v hw hv hw3 hv3 huw huv
  refine ⟨v,hv,hv3,huv,huniq,?_⟩
  ext t
  constructor
  · intro ht
    have hd:=exterior_disjoint P hm.1 S huv
    exact mem_sdiff.mpr ⟨(mem_filter.mp ht).1,fun h=>Finset.disjoint_left.mp hd h ht⟩
  · intro ht
    obtain ⟨htS,htN⟩:=mem_sdiff.mp ht
    obtain ⟨w,hw,huw,hwt⟩:=missing_has_outside P hm S hI u hu t htS (fun ha=>htN (mem_filter.mpr ⟨htS,ha⟩))
    exact mem_filter.mpr ⟨htS,(huniq w hw huw) ▸ hwt⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_low_not_contained (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S):
    ¬supp P S u⊆supp P S v:=by
  classical
  have huS:u∉S:=(mem_sdiff.mp (mem_filter.mp hu).1).2
  have hvS:v∉S:=(mem_sdiff.mp (mem_filter.mp hv).1).2
  have hu3:(supp P S u).card≤3:=(mem_filter.mp hu).2
  have hv4:(supp P S v).card=4:=(mem_filter.mp hv).2
  have hne:u≠v:=by intro he;rw [he,hv4] at hu3;omega
  intro hsub
  obtain ⟨z,hz⟩:=card_pos.mp (support_positive P S hS hI hα u huS)
  have hna:¬P.Adj u v:=by
    intro ha
    exact Finset.disjoint_left.mp (exterior_disjoint P ht S ha) hz (hsub hz)
  apply hn
  apply first8_pair_embed P S hS hI u v huS hvS hne hna
  have hF:S.filter (fun x=>P.Adj u x∨P.Adj v x)=supp P S u∪supp P S v:=by ext x;simp [supp,and_or_left]
  rw [hF,union_eq_right.mpr hsub,hv4]


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_low_bal_nonadj (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S):¬P.Adj u v:=by
  classical
  have hvS:v∉S:=(mem_sdiff.mp (mem_filter.mp hv).1).2
  have hv4:(supp P S v).card=4:=(mem_filter.mp hv).2
  obtain ⟨w,⟨hwS,hw4,hvw⟩,_⟩:=first8_balanced_partner P hm hn S hS hI hα v hvS hv4
  have hwB:w∈balSet P S:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hwS⟩,hw4⟩
  have he:supp P S w=S\supp P S v:=matching_supports P hm.1 S hS hvw hv4 hw4
  intro ha
  apply first8_low_not_contained P hm.1 hn S hS hI hα u w hu hwB
  rw [he]
  intro z hz
  exact mem_sdiff.mpr ⟨(mem_filter.mp hz).1,fun hv=>Finset.disjoint_left.mp (exterior_disjoint P hm.1 S ha) hz hv⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_dense_low_card (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8):
    (lows P S).card≤2:=by
  classical
  by_contra! h
  obtain ⟨A,hA,hA3⟩:=exists_subset_card_eq (show 3≤(lows P S).card by omega)
  let e:Fin 3≃A:=Fintype.equivOfCardEq (by simp [hA3])
  let u (i:Fin 3):Fin 18:=(e i).val
  have hmL (i:Fin 3):u i∈lows P S:=hA (e i).property
  have hlo (i:Fin 3):u i∉S ∧ 1≤(supp P S (u i)).card ∧ (supp P S (u i)).card≤3:=by
    have hni: u i∉S:=(mem_sdiff.mp (mem_filter.mp (hmL i)).1).2
    exact ⟨hni,support_positive P S hS hI hα _ hni,(mem_filter.mp (hmL i)).2⟩
  have hpair (i j:Fin 3) (hne:i≠j):
      (supp P S (u i)).card=3 ∧ (supp P S (u j)).card=3 ∧ Disjoint (supp P S (u i)) (supp P S (u j)):=by
    exact first8_low_pair_structure P hm.1 hn S hS hI (u i) (u j) (hlo i).1 (hlo j).1
      (fun he=>hne (e.injective (Subtype.ext he))) (hlo i).2 (hlo j).2
  obtain ⟨h0,h1,d01⟩:=hpair 0 1 (by decide)
  obtain ⟨_,h2,d02⟩:=hpair 0 2 (by decide)
  obtain ⟨_,_,d12⟩:=hpair 1 2 (by decide)
  have hD:Disjoint (supp P S (u 0)∪supp P S (u 1)) (supp P S (u 2)):=disjoint_union_left.mpr ⟨d02,d12⟩
  have H:=card_le_card (union_subset (union_subset (filter_subset (P.Adj (u 0)) S) (filter_subset (P.Adj (u 1)) S)) (filter_subset (P.Adj (u 2)) S))
  change (supp P S (u 0)∪supp P S (u 1)∪supp P S (u 2)).card≤S.card at H
  rw [card_union_of_disjoint hD,card_union_of_disjoint d01,h0,h1,h2,hS] at H
  omega


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_dense_low_high (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u:Fin 18) (hu:u∈lows P S):∃ v∈highSet P S,P.Adj u v:=by
  classical
  let L:=lows P S
  have hL:=first8_dense_low_card P hm hn S hS hI hα
  have hLu:u∈L:=hu
  have hU: (L.erase u).card≤1:=by rw [card_erase_of_mem hLu];change (lows P S).card-1≤1;omega
  let C:=supp P S u ∪ (L.erase u).biUnion (supp P S)
  have hC:C.card≤6:=by
    have h1:((L.erase u).biUnion (supp P S)).card≤3:=by
      by_cases hz:(L.erase u).card=0
      · rw [card_eq_zero.mp hz];simp
      · obtain ⟨v,hv⟩:=card_eq_one.mp (show (L.erase u).card=1 by omega)
        have hvL:v∈L:=(mem_erase.mp (show v∈L.erase u by rw [hv];simp)).2
        rw [hv]
        simp only [Finset.singleton_biUnion]
        exact (mem_filter.mp hvL).2
    have h3:(supp P S u).card≤3:=(mem_filter.mp hu).2
    exact (card_union_le _ _).trans (by omega)
  have hCnot:¬S⊆C:=fun h=>by have hh:=card_le_card h;omega
  obtain ⟨s,hs,hsC⟩:=Finset.not_subset.mp hCnot
  have huS:u∉S:=(mem_sdiff.mp (mem_filter.mp hu).1).2
  obtain ⟨v,hv,huv,hvs⟩:=missing_has_outside P hm S hI u huS s hs
    (fun ha=>hsC (mem_union_left _ (mem_filter.mpr ⟨hs,ha⟩)))
  have ht:v∈extSet S:=mem_sdiff.mpr ⟨mem_univ _,hv⟩
  rw [←category_partition P S hS] at ht
  rcases mem_union.mp ht with h|h
  · rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · have hvL:v∈L.erase u:=mem_erase.mpr ⟨huv.ne.symm,h⟩
        exact (hsC (mem_union_right _ (mem_biUnion.mpr ⟨v,hvL,mem_filter.mpr ⟨hs,hvs⟩⟩))).elim
      · exact (first8_low_bal_nonadj P hm hn S hS hI hα u v hu h huv).elim
    · exact ⟨v,h,huv⟩
  · exact (dense_full_no P hm.1 S hS hI hα h huS huv.symm).elim


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_dense_lows_adj (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u v:Fin 18) (hu:u∈lows P S) (hv:v∈lows P S) (hne:u≠v):P.Adj u v:=by
  classical
  have huS:u∉S:=(mem_sdiff.mp (mem_filter.mp hu).1).2
  have hvS:v∉S:=(mem_sdiff.mp (mem_filter.mp hv).1).2
  obtain ⟨_,_,hd⟩:=first8_low_pair_structure P hm.1 hn S hS hI u v huS hvS hne
    ⟨support_positive P S hS hI hα u huS,(mem_filter.mp hu).2⟩
    ⟨support_positive P S hS hI hα v hvS,(mem_filter.mp hv).2⟩
  by_contra hna
  obtain ⟨w,huw,hvw⟩:=maximal_common P hm hne hna
  have hw:w∉S:=fun hw=>disjoint_left.mp hd (mem_filter.mpr ⟨hw,huw⟩) (mem_filter.mpr ⟨hw,hvw⟩)
  have ht:w∈extSet S:=mem_sdiff.mpr ⟨mem_univ _,hw⟩
  rw [←category_partition P S hS] at ht
  rcases mem_union.mp ht with h|h
  · rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · have hsub:({u,v,w}:Finset (Fin 18))⊆lows P S:=by
          intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl|rfl <;> assumption
        have hh:=card_le_card hsub
        rw [card_insert_of_notMem (by simpa [hne,huw.ne]),card_insert_of_notMem (by simpa using hvw.ne),card_singleton] at hh
        have hh2:=first8_dense_low_card P hm hn S hS hI hα
        omega
      · exact first8_low_bal_nonadj P hm hn S hS hI hα u w hu h huw
    · obtain ⟨t,_,_,_,huniq,_⟩:=first8_high_unique_low P hm hn S hS hI hα w hw (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
      exact hne ((huniq u huS huw.symm).trans (huniq v hvS hvw.symm).symm)
  · exact dense_full_no P hm.1 S hS hI hα h huS huw.symm


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_dense_partition (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (c:Fin (lows P S).card ≃ lows P S) :
    ∃ H0 H1:Finset (Fin 18),
      Disjoint H0 H1 ∧ H0∪H1=highSet P S ∧
      (∀ k:Fin (lows P S).card,∀ v∈H0,P.Adj (c k).val v↔k.val=0) ∧
      (∀ k:Fin (lows P S).card,∀ v∈H1,P.Adj (c k).val v↔k.val=1) ∧
      ((lows P S).card=0→H0.card=0 ∧ H1.card=0) ∧
      ((lows P S).card=1→0<H0.card ∧ H1.card=0) ∧
      ((lows P S).card=2→0<H0.card ∧ 0<H1.card) :=by
  classical
  let L:=lows P S
  let H:=highSet P S
  have hL:L.card≤2:=first8_dense_low_card P hm hn S hS hI hα
  have hD (v:Fin 18) (hv:v∈H):∃! k:Fin L.card,P.Adj (c k).val v:=by
    have hvS:v∉S:=(mem_sdiff.mp (mem_filter.mp hv).1).2
    obtain ⟨u,huS,hu3,hvu,huniq,_⟩:=first8_high_unique_low P hm hn S hS hI hα v hvS (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
    have huL:u∈L:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,huS⟩,hu3⟩
    refine ⟨c.symm ⟨u,huL⟩,by simpa using hvu.symm,?_⟩
    intro k hk
    apply c.injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    exact huniq _ (mem_sdiff.mp (mem_filter.mp (c k).property).1).2 hk.symm
  let H0:=H.filter fun v=>∃ k:Fin L.card,k.val=0 ∧ P.Adj (c k).val v
  let H1:=H\H0
  have hsub:H0⊆H:=filter_subset _ _
  have hH:H0∪H1=H:=union_sdiff_of_subset hsub
  have hdis:Disjoint H0 H1:=disjoint_sdiff
  have h0 (k:Fin L.card) (v:Fin 18) (hv:v∈H0):P.Adj (c k).val v↔k.val=0:=by
    obtain ⟨i,hi,ha⟩:=(mem_filter.mp hv).2
    obtain ⟨j,hj,hu⟩:=hD v (hsub hv)
    constructor
    · intro h
      have he: k=i:=(hu k h).trans (hu i ha).symm
      rwa [he]
    · intro h
      have he:k=i:=Fin.ext (h.trans hi.symm)
      rwa [he]
  have h1 (k:Fin L.card) (v:Fin 18) (hv:v∈H1):P.Adj (c k).val v↔k.val=1:=by
    obtain ⟨j,hj,hu⟩:=hD v (mem_sdiff.mp hv).1
    have hj0:j.val≠0:=fun he=>(mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,j,he,hj⟩)
    have hj1:j.val=1:=by have hjl:=j.isLt;omega
    constructor
    · intro h
      have he:=hu k h
      rwa [he]
    · intro h
      have he:k=j:=Fin.ext (h.trans hj1.symm)
      rwa [he]
  have hpos (k:Fin L.card):∃ v∈H,P.Adj (c k).val v:=first8_dense_low_high P hm hn S hS hI hα _ (c k).property
  refine ⟨H0,H1,hdis,hH,h0,h1,?_,?_,?_⟩
  · intro h
    have hno:H=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨k,_,_⟩:=hD v hv
      have hh:=k.isLt
      change L.card=0 at h
      omega
    constructor
    · exact card_eq_zero.mpr (subset_empty.mp (hno ▸ hsub))
    · simp [H1,hno]
  · intro h
    change L.card=1 at h
    let k:Fin L.card:=⟨0,by omega⟩
    obtain ⟨v,hv,ha⟩:=hpos k
    refine ⟨card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,k,rfl,ha⟩⟩,?_⟩
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨j,hj,_⟩:=hD w (mem_sdiff.mp hw).1
    have hh: j.val=1:=(h1 j w hw).mp hj
    have hjl:=j.isLt
    omega
  · intro h
    change L.card=2 at h
    let k:Fin L.card:=⟨0,by omega⟩
    let i:Fin L.card:=⟨1,by omega⟩
    obtain ⟨v,hv,ha⟩:=hpos k
    obtain ⟨w,hw,ha'⟩:=hpos i
    refine ⟨card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,k,rfl,ha⟩⟩,
      card_pos.mpr ⟨w,mem_sdiff.mpr ⟨hw,?_⟩⟩⟩
    intro hh
    have H: i.val=0:=(h0 i w hh).mp ha'
    contradiction


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_dense_balance_pairs (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (b:Nat) (hB:(balSet P S).card=2*b) (s:Fin 18) (hs:s∈S):
    ∃ e:(Fin b×Bool)↪Fin 18,(∀ i,e i∈balSet P S) ∧
      (∀ v∈balSet P S,∃ i,e i=v) ∧
      (∀ i j,P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2) ∧
      (∀ i:Fin b,¬P.Adj s (e (i,true))) :=by
  classical
  apply dense_matching_index P hm.1 (balSet P S) S b hB s hs
  · intro u hu
    obtain ⟨v,⟨hv,hv4,ha⟩,huniq⟩:=first8_balanced_partner P hm hn S hS hI hα u
      (mem_sdiff.mp (mem_filter.mp hu).1).2 (mem_filter.mp hu).2
    refine ⟨v,⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,hv4⟩,ha⟩,?_⟩
    intro w hw
    exact huniq w ⟨(mem_sdiff.mp (mem_filter.mp hw.1).1).2,(mem_filter.mp hw.1).2,hw.2⟩
  · intro u v hu hv ha
    exact matching_supports P hm.1 S hS ha (mem_filter.mp hu).2 (mem_filter.mp hv).2

def first8Gate (l b h0 h1 F:Nat):Prop :=
  l≤2 ∧ 2*b+l+h0+h1+F=10 ∧ 2≤b+l ∧
  (l=0 → h0=0 ∧ h1=0) ∧
  (l=1 → 0<h0 ∧ h1=0) ∧
  (l=2 → 0<h0 ∧ 0<h1)

def first8Exception (l b h0 h1 F:Nat):Prop := l=2 ∧ b=0 ∧ h0=3 ∧ h1=3 ∧ F=2

def first8OK (l b h0 h1 mode:Nat) (a:List Nat):Prop :=
  mode≤l ∧ Function.Injective (denseMap a) ∧
  ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
    denseEdge l b h0 h1 mode (denseMap a i) (denseMap a j)=false
instance (l b h0 h1 mode:Nat) (a:List Nat):Decidable (first8OK l b h0 h1 mode a) := by
  unfold first8OK; infer_instance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell0 : first8OK 0 2 0 0 0 [0, 1, 2, 3, 4, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell1 : first8OK 0 3 0 0 0 [0, 1, 2, 3, 8, 4, 5, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell2 : first8OK 0 4 0 0 0 [0, 1, 2, 3, 8, 4, 5, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell3 : first8OK 0 5 0 0 0 [0, 1, 2, 4, 5, 8, 9, 3, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell4 : first8OK 1 1 1 0 0 [0, 1, 2, 3, 4, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell5 : first8OK 1 1 2 0 0 [2, 0, 1, 5, 3, 4, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell6 : first8OK 1 1 3 0 0 [2, 0, 3, 1, 4, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell7 : first8OK 1 1 4 0 0 [2, 3, 4, 7, 5, 6, 8, 9, 0, 1] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell8 : first8OK 1 1 5 0 1 [2, 0, 1, 3, 8, 9, 6, 7, 4, 5] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell9 : first8OK 1 1 6 0 1 [0, 2, 1, 9, 3, 4, 7, 8, 5, 6] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell10 : first8OK 1 1 7 0 1 [0, 1, 2, 3, 4, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell11 : first8OK 1 2 1 0 0 [0, 1, 2, 3, 8, 4, 5, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell12 : first8OK 1 2 2 0 0 [4, 0, 1, 7, 5, 6, 8, 9, 2, 3] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell13 : first8OK 1 2 3 0 0 [4, 0, 5, 1, 6, 7, 8, 9, 2, 3] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell14 : first8OK 1 2 4 0 0 [5, 6, 4, 7, 9, 0, 1, 8, 2, 3] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell15 : first8OK 1 2 5 0 1 [0, 2, 4, 3, 1, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell16 : first8OK 1 3 1 0 0 [0, 1, 2, 3, 8, 4, 5, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell17 : first8OK 1 3 2 0 0 [6, 0, 2, 1, 7, 8, 9, 3, 4, 5] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell18 : first8OK 1 3 3 0 0 [0, 7, 6, 8, 1, 2, 3, 9, 4, 5] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell19 : first8OK 1 4 1 0 0 [0, 1, 2, 4, 5, 8, 9, 3, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell20 : first8OK 2 0 1 1 0 [0, 1, 2, 3, 4, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell21 : first8OK 2 0 1 2 0 [1, 0, 2, 5, 3, 4, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell22 : first8OK 2 0 2 1 0 [0, 1, 2, 4, 3, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell23 : first8OK 2 0 1 3 0 [1, 0, 3, 2, 4, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell24 : first8OK 2 0 2 2 0 [0, 1, 4, 5, 2, 3, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell25 : first8OK 2 0 3 1 0 [0, 1, 2, 5, 3, 4, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell26 : first8OK 2 0 1 4 2 [1, 2, 7, 0, 8, 9, 5, 6, 3, 4] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell27 : first8OK 2 0 2 3 0 [1, 4, 0, 2, 5, 6, 9, 3, 7, 8] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell28 : first8OK 2 0 3 2 0 [0, 2, 1, 5, 3, 4, 9, 6, 7, 8] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell29 : first8OK 2 0 4 1 1 [0, 6, 7, 1, 8, 9, 4, 5, 2, 3] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell30 : first8OK 2 0 1 5 2 [1, 2, 0, 3, 8, 9, 6, 7, 4, 5] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell31 : first8OK 2 0 2 4 2 [1, 2, 3, 0, 8, 9, 6, 7, 4, 5] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell32 : first8OK 2 0 4 2 1 [0, 6, 7, 1, 8, 9, 4, 5, 2, 3] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell33 : first8OK 2 0 5 1 1 [0, 7, 1, 2, 8, 9, 5, 6, 3, 4] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell34 : first8OK 2 0 1 6 2 [1, 2, 0, 3, 9, 4, 7, 8, 5, 6] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell35 : first8OK 2 0 2 5 2 [1, 2, 3, 0, 9, 4, 7, 8, 5, 6] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell36 : first8OK 2 0 3 4 2 [1, 2, 3, 0, 4, 9, 7, 8, 5, 6] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell37 : first8OK 2 0 4 3 1 [0, 6, 7, 1, 8, 9, 4, 5, 2, 3] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell38 : first8OK 2 0 5 2 1 [0, 7, 8, 1, 9, 2, 5, 6, 3, 4] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell39 : first8OK 2 0 6 1 1 [0, 8, 1, 2, 9, 3, 6, 7, 4, 5] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell40 : first8OK 2 0 1 7 2 [2, 0, 1, 3, 4, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell41 : first8OK 2 0 2 6 2 [0, 2, 3, 1, 4, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell42 : first8OK 2 0 3 5 2 [0, 2, 3, 1, 4, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell43 : first8OK 2 0 4 4 1 [0, 6, 7, 1, 8, 9, 4, 5, 2, 3] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell44 : first8OK 2 0 5 3 1 [0, 7, 8, 1, 9, 2, 5, 6, 3, 4] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell45 : first8OK 2 0 6 2 1 [0, 8, 9, 1, 2, 3, 6, 7, 4, 5] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell46 : first8OK 2 0 7 1 1 [9, 0, 1, 2, 3, 4, 7, 8, 5, 6] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell47 : first8OK 2 1 1 1 0 [2, 3, 0, 5, 4, 8, 9, 1, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell48 : first8OK 2 1 1 2 0 [3, 2, 0, 4, 5, 6, 9, 1, 7, 8] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell49 : first8OK 2 1 2 1 0 [2, 3, 0, 6, 4, 5, 9, 1, 7, 8] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell50 : first8OK 2 1 1 3 0 [3, 2, 5, 4, 6, 7, 8, 9, 0, 1] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell51 : first8OK 2 1 2 2 0 [2, 3, 6, 7, 4, 5, 8, 9, 0, 1] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell52 : first8OK 2 1 3 1 0 [2, 3, 4, 7, 5, 6, 8, 9, 0, 1] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell53 : first8OK 2 1 1 4 2 [3, 0, 4, 1, 9, 7, 8, 2, 5, 6] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell54 : first8OK 2 1 2 3 0 [3, 6, 2, 4, 7, 8, 9, 5, 0, 1] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell55 : first8OK 2 1 3 2 0 [2, 4, 3, 7, 5, 6, 9, 8, 0, 1] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell56 : first8OK 2 1 4 1 1 [2, 0, 8, 1, 9, 6, 7, 3, 4, 5] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell57 : first8OK 2 1 1 5 2 [0, 3, 4, 2, 1, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell58 : first8OK 2 1 2 4 2 [3, 0, 1, 2, 4, 5, 8, 9, 6, 7] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell59 : first8OK 2 1 3 3 1 [2, 7, 0, 3, 8, 9, 6, 1, 4, 5] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell60 : first8OK 2 1 4 2 1 [2, 0, 1, 3, 8, 9, 6, 7, 4, 5] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell61 : first8OK 2 1 5 1 1 [0, 2, 9, 3, 1, 4, 7, 8, 5, 6] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell62 : first8OK 2 2 1 1 0 [4, 5, 0, 7, 6, 2, 3, 1, 8, 9] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell63 : first8OK 2 2 1 2 0 [5, 4, 0, 6, 7, 8, 9, 1, 2, 3] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell64 : first8OK 2 2 2 1 0 [4, 5, 0, 8, 6, 7, 9, 1, 2, 3] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell65 : first8OK 2 2 1 3 0 [4, 7, 5, 8, 6, 0, 1, 9, 2, 3] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell66 : first8OK 2 2 2 2 0 [4, 6, 5, 8, 7, 0, 1, 9, 2, 3] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell67 : first8OK 2 2 3 1 0 [5, 6, 4, 7, 9, 0, 1, 8, 2, 3] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Cell68 : first8OK 2 3 1 1 0 [6, 7, 0, 9, 8, 2, 3, 1, 4, 5] := by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Certificate (l b h0 h1 F:Nat) (h:first8Gate l b h0 h1 F) :
  first8Exception l b h0 h1 F ∨ ∃ mode a,first8OK l b h0 h1 mode a:=by
  unfold first8Gate at h
  have hl:l=0∨l=1∨l=2:=by omega
  rcases hl with rfl|rfl|rfl
  · have hb:b=2∨b=3∨b=4∨b=5:=by omega
    rcases hb with rfl|rfl|rfl|rfl
    · have hh0:h0=0:=by omega
      rcases hh0 with rfl
      · have hc:(h1=0 ∧ F=6):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell0⟩
    · have hh0:h0=0:=by omega
      rcases hh0 with rfl
      · have hc:(h1=0 ∧ F=4):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell1⟩
    · have hh0:h0=0:=by omega
      rcases hh0 with rfl
      · have hc:(h1=0 ∧ F=2):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell2⟩
    · have hh0:h0=0:=by omega
      rcases hh0 with rfl
      · have hc:(h1=0 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell3⟩
  · have hb:b=1∨b=2∨b=3∨b=4:=by omega
    rcases hb with rfl|rfl|rfl|rfl
    · have hh0:h0=1∨h0=2∨h0=3∨h0=4∨h0=5∨h0=6∨h0=7:=by omega
      rcases hh0 with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · have hc:(h1=0 ∧ F=6):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell4⟩
      · have hc:(h1=0 ∧ F=5):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell5⟩
      · have hc:(h1=0 ∧ F=4):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell6⟩
      · have hc:(h1=0 ∧ F=3):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell7⟩
      · have hc:(h1=0 ∧ F=2):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell8⟩
      · have hc:(h1=0 ∧ F=1):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell9⟩
      · have hc:(h1=0 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell10⟩
    · have hh0:h0=1∨h0=2∨h0=3∨h0=4∨h0=5:=by omega
      rcases hh0 with rfl|rfl|rfl|rfl|rfl
      · have hc:(h1=0 ∧ F=4):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell11⟩
      · have hc:(h1=0 ∧ F=3):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell12⟩
      · have hc:(h1=0 ∧ F=2):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell13⟩
      · have hc:(h1=0 ∧ F=1):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell14⟩
      · have hc:(h1=0 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell15⟩
    · have hh0:h0=1∨h0=2∨h0=3:=by omega
      rcases hh0 with rfl|rfl|rfl
      · have hc:(h1=0 ∧ F=2):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell16⟩
      · have hc:(h1=0 ∧ F=1):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell17⟩
      · have hc:(h1=0 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell18⟩
    · have hh0:h0=1:=by omega
      rcases hh0 with rfl
      · have hc:(h1=0 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell19⟩
  · have hb:b=0∨b=1∨b=2∨b=3:=by omega
    rcases hb with rfl|rfl|rfl|rfl
    · have hh0:h0=1∨h0=2∨h0=3∨h0=4∨h0=5∨h0=6∨h0=7:=by omega
      rcases hh0 with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · have hc:(h1=1 ∧ F=6)∨(h1=2 ∧ F=5)∨(h1=3 ∧ F=4)∨(h1=4 ∧ F=3)∨(h1=5 ∧ F=2)∨(h1=6 ∧ F=1)∨(h1=7 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell20⟩
        · exact Or.inr ⟨_,_,first8Cell21⟩
        · exact Or.inr ⟨_,_,first8Cell23⟩
        · exact Or.inr ⟨_,_,first8Cell26⟩
        · exact Or.inr ⟨_,_,first8Cell30⟩
        · exact Or.inr ⟨_,_,first8Cell34⟩
        · exact Or.inr ⟨_,_,first8Cell40⟩
      · have hc:(h1=1 ∧ F=5)∨(h1=2 ∧ F=4)∨(h1=3 ∧ F=3)∨(h1=4 ∧ F=2)∨(h1=5 ∧ F=1)∨(h1=6 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell22⟩
        · exact Or.inr ⟨_,_,first8Cell24⟩
        · exact Or.inr ⟨_,_,first8Cell27⟩
        · exact Or.inr ⟨_,_,first8Cell31⟩
        · exact Or.inr ⟨_,_,first8Cell35⟩
        · exact Or.inr ⟨_,_,first8Cell41⟩
      · have hc:(h1=1 ∧ F=4)∨(h1=2 ∧ F=3)∨(h1=4 ∧ F=1)∨(h1=5 ∧ F=0)∨(h1=3 ∧ F=2):=by omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell25⟩
        · exact Or.inr ⟨_,_,first8Cell28⟩
        · exact Or.inr ⟨_,_,first8Cell36⟩
        · exact Or.inr ⟨_,_,first8Cell42⟩
        · exact Or.inl (by unfold first8Exception; decide : first8Exception 2 0 3 3 2)
      · have hc:(h1=1 ∧ F=3)∨(h1=2 ∧ F=2)∨(h1=3 ∧ F=1)∨(h1=4 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell29⟩
        · exact Or.inr ⟨_,_,first8Cell32⟩
        · exact Or.inr ⟨_,_,first8Cell37⟩
        · exact Or.inr ⟨_,_,first8Cell43⟩
      · have hc:(h1=1 ∧ F=2)∨(h1=2 ∧ F=1)∨(h1=3 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell33⟩
        · exact Or.inr ⟨_,_,first8Cell38⟩
        · exact Or.inr ⟨_,_,first8Cell44⟩
      · have hc:(h1=1 ∧ F=1)∨(h1=2 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell39⟩
        · exact Or.inr ⟨_,_,first8Cell45⟩
      · have hc:(h1=1 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell46⟩
    · have hh0:h0=1∨h0=2∨h0=3∨h0=4∨h0=5:=by omega
      rcases hh0 with rfl|rfl|rfl|rfl|rfl
      · have hc:(h1=1 ∧ F=4)∨(h1=2 ∧ F=3)∨(h1=3 ∧ F=2)∨(h1=4 ∧ F=1)∨(h1=5 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell47⟩
        · exact Or.inr ⟨_,_,first8Cell48⟩
        · exact Or.inr ⟨_,_,first8Cell50⟩
        · exact Or.inr ⟨_,_,first8Cell53⟩
        · exact Or.inr ⟨_,_,first8Cell57⟩
      · have hc:(h1=1 ∧ F=3)∨(h1=2 ∧ F=2)∨(h1=3 ∧ F=1)∨(h1=4 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell49⟩
        · exact Or.inr ⟨_,_,first8Cell51⟩
        · exact Or.inr ⟨_,_,first8Cell54⟩
        · exact Or.inr ⟨_,_,first8Cell58⟩
      · have hc:(h1=1 ∧ F=2)∨(h1=2 ∧ F=1)∨(h1=3 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell52⟩
        · exact Or.inr ⟨_,_,first8Cell55⟩
        · exact Or.inr ⟨_,_,first8Cell59⟩
      · have hc:(h1=1 ∧ F=1)∨(h1=2 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell56⟩
        · exact Or.inr ⟨_,_,first8Cell60⟩
      · have hc:(h1=1 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell61⟩
    · have hh0:h0=1∨h0=2∨h0=3:=by omega
      rcases hh0 with rfl|rfl|rfl
      · have hc:(h1=1 ∧ F=2)∨(h1=2 ∧ F=1)∨(h1=3 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell62⟩
        · exact Or.inr ⟨_,_,first8Cell63⟩
        · exact Or.inr ⟨_,_,first8Cell65⟩
      · have hc:(h1=1 ∧ F=1)∨(h1=2 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell64⟩
        · exact Or.inr ⟨_,_,first8Cell66⟩
      · have hc:(h1=1 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell67⟩
    · have hh0:h0=1:=by omega
      rcases hh0 with rfl
      · have hc:(h1=1 ∧ F=0):=by omega
        rcases hc with ⟨rfl,rfl⟩
        · exact Or.inr ⟨_,_,first8Cell68⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_profile_gate (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (c:Fin (lows P S).card ≃ lows P S)
    (H0 H1:Finset (Fin 18)) (hd:Disjoint H0 H1) (hU:H0∪H1=highSet P S)
    (h0:∀ k:Fin (lows P S).card,∀ v∈H0,P.Adj (c k).val v↔k.val=0)
    (h1:∀ k:Fin (lows P S).card,∀ v∈H1,P.Adj (c k).val v↔k.val=1)
    (hzero:(lows P S).card=0→H0.card=0 ∧ H1.card=0)
    (hone:(lows P S).card=1→0<H0.card ∧ H1.card=0)
    (htwo:(lows P S).card=2→0<H0.card ∧ 0<H1.card)
    (b:Nat) (hB:(balSet P S).card=2*b)
    (e:(Fin b×Bool)↪Fin 18) (he:∀ i,e i∈balSet P S)
    (heAdj:∀ i j,P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2):
    first8Gate (lows P S).card b H0.card H1.card (fullSet P S).card:=by
  classical
  let L:=lows P S
  let B:=balSet P S
  let H:=highSet P S
  let F:=fullSet P S
  change H0∪H1=H at hU
  change B.card=2*b at hB
  change L.card=0→H0.card=0 ∧ H1.card=0 at hzero
  change L.card=1→0<H0.card ∧ H1.card=0 at hone
  change L.card=2→0<H0.card ∧ 0<H1.card at htwo
  have hL:L.card≤2:=first8_dense_low_card P hm hn S hS hI hα
  have hH:H.card=H0.card+H1.card:=by rw [←hU,card_union_of_disjoint hd]
  have hcard:=category_card P S hS
  change L.card+B.card+H.card+F.card=10 at hcard
  have hcard':2*b+L.card+H0.card+H1.card+F.card=10:=by omega
  let B0:Finset (Fin 18):=univ.image fun i:Fin b=>e (i,false)
  have hB0:B0⊆B:=by
    intro x hx
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    exact he _
  have hB0card:B0.card=b:=by
    rw [card_image_of_injective _ (show Function.Injective (fun i:Fin b=>e (i,false)) from fun i j h=>congrArg Prod.fst (e.injective h))]
    simp
  have hB0I:P.IsIndepSet (B0:Set (Fin 18)):=by
    intro u hu v hv hne had
    obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    obtain ⟨j,_,rfl⟩:=mem_image.mp hv
    exact (heAdj _ _).mp had |>.2 rfl
  have hH5 (v:Fin 18) (hv:v∈H):5≤(supp P S v).card:=(mem_filter.mp hv).2.1
  have hB4 (v:Fin 18) (hv:v∈B):(supp P S v).card=4:=(mem_filter.mp hv).2
  have hF8 (v:Fin 18) (hv:v∈F):(supp P S v).card=8:=(mem_filter.mp hv).2
  have hI2:P.IsIndepSet ((B0∪H∪F:Finset (Fin 18)):Set (Fin 18)):=by
    intro u hu v hv hne had
    have hs:=adjacent_support_sum P hm.1 S hS had
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
      · exact hB0I hu hv hne had
      · have hu4:=hB4 u (hB0 hu);have hv5:=hH5 v hv;omega
      · have hu5:=hH5 u hu;have hv4:=hB4 v (hB0 hv);omega
      · have hu5:=hH5 u hu;have hv5:=hH5 v hv;omega
    · rcases mem_union.mp hu with hu|hu
      · have hu4:=hB4 u (hB0 hu);have hv8:=hF8 v hv;omega
      · have hu5:=hH5 u hu;have hv8:=hF8 v hv;omega
    · rcases mem_union.mp hv with hv|hv
      · have hu8:=hF8 u hu;have hv4:=hB4 v (hB0 hv);omega
      · have hu8:=hF8 u hu;have hv5:=hH5 v hv;omega
    · have hu8:=hF8 u hu;have hv8:=hF8 v hv;omega
  obtain ⟨_,d2,d3⟩:=category_disjoint P S
  have dBH:Disjoint B0 H:=d2.mono_left (hB0.trans (subset_union_right))
  have dBHF:Disjoint (B0∪H) F:=d3.mono_left (union_subset_union (hB0.trans subset_union_right) (Subset.rfl))
  have hh:=hα _ hI2
  rw [card_union_of_disjoint dBHF,card_union_of_disjoint dBH,hB0card] at hh
  have hbl:2≤b+L.card:=by omega
  exact ⟨hL,hcard',hbl,hzero,hone,htwo⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_bal_even (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8):
    Even (balSet P S).card:=by
  classical
  apply even_card_of_unique
  intro u hu
  obtain ⟨v,⟨hv,hv4,ha⟩,huniq⟩:=first8_balanced_partner P hm hn S hS hI hα u
    (mem_sdiff.mp (mem_filter.mp hu).1).2 (mem_filter.mp hu).2
  refine ⟨v,⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,hv4⟩,ha⟩,?_⟩
  intro w hw
  exact huniq w ⟨(mem_sdiff.mp (mem_filter.mp hw.1).1).2,(mem_filter.mp hw.1).2,hw.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem dense_label (P:SimpleGraph (Fin 18))
    (S:Finset (Fin 18)) (b:Nat) (c:Fin (lows P S).card ≃ lows P S)
    (H0 H1:Finset (Fin 18)) (hd:Disjoint H0 H1) (hU:H0∪H1=highSet P S)
    (hct:2 * b + (lows P S).card + H0.card + H1.card + (fullSet P S).card=10)
    (e:(Fin b×Bool)↪Fin 18) (he:∀ i,e i∈balSet P S) :
    ∃ g:Fin 10↪Fin 18,
      (∀ i,g i∉S)  ∧
      (∀ (i:Fin 10) (hi:i.val < 2 * b),g i=e (⟨i.val / 2,by omega⟩,decide (i.val % 2=1)))  ∧
      (∀ (i:Fin 10) (hi:2 * b ≤ i.val  ∧  i.val < 2 * b + (lows P S).card),
        g i=(c ⟨i.val - 2 * b,by omega⟩).val)  ∧
      (∀ (i:Fin 10),2 * b + (lows P S).card ≤ i.val → i.val < 2 * b + (lows P S).card + H0.card → g i∈H0)  ∧
      (∀ (i:Fin 10),2 * b + (lows P S).card + H0.card ≤ i.val → i.val < 2 * b + (lows P S).card + H0.card + H1.card → g i∈H1)  ∧
      (∀ (i:Fin 10),2 * b + (lows P S).card + H0.card + H1.card ≤ i.val → g i∈fullSet P S):=by
  classical
  let d0:Fin H0.card≃H0:=Fintype.equivOfCardEq (by simp)
  let d1:Fin H1.card≃H1:=Fintype.equivOfCardEq (by simp)
  let dF:Fin (fullSet P S).card≃(fullSet P S):=Fintype.equivOfCardEq (by simp)
  change 2 * b + (lows P S).card + H0.card + H1.card + (fullSet P S).card=10 at hct
  let g (i:Fin 10):Fin 18:=
    if hi:i.val < 2 * b then e (⟨i.val / 2,by omega⟩,decide (i.val % 2=1))
    else if hi:i.val < 2 * b + (lows P S).card then (c ⟨i.val - 2 * b,by omega⟩).val
    else if hi:i.val < 2 * b + (lows P S).card + H0.card then (d0 ⟨i.val - (2 * b + (lows P S).card),by omega⟩).val
    else if hi:i.val < 2 * b + (lows P S).card + H0.card + H1.card then (d1 ⟨i.val - (2 * b + (lows P S).card + H0.card),by omega⟩).val
    else (dF ⟨i.val - (2 * b + (lows P S).card + H0.card + H1.card),by have hh:=i.isLt;omega⟩).val
  have hH0:H0⊆highSet P S:=hU ▸ subset_union_left
  have hH1:H1⊆highSet P S:=hU ▸ subset_union_right
  have hB (i:Fin 10) (hi:i.val < 2 * b):g i=e (⟨i.val / 2,by omega⟩,decide (i.val % 2=1)):=by simp [g,hi]
  have hL (i:Fin 10) (hi:2 * b ≤ i.val  ∧  i.val < 2 * b + (lows P S).card):g i=(c ⟨i.val - 2 * b,by omega⟩).val:=by simp [g,show ¬i.val < 2 * b by omega,hi.2]
  have h0 (i:Fin 10) (hi:2 * b + (lows P S).card ≤ i.val) (hj:i.val < 2 * b + (lows P S).card + H0.card):g i=(d0 ⟨i.val - (2 * b + (lows P S).card),by omega⟩).val:=by
    simp [g,show ¬i.val < 2 * b by omega,show ¬i.val < 2 * b + (lows P S).card by omega,hj]
  have h1 (i:Fin 10) (hi:2 * b + (lows P S).card + H0.card ≤ i.val) (hj:i.val < 2 * b + (lows P S).card + H0.card + H1.card):
      g i=(d1 ⟨i.val - (2 * b + (lows P S).card + H0.card),by omega⟩).val:=by
    simp [g,show ¬i.val < 2 * b by omega,show ¬i.val < 2 * b + (lows P S).card by omega,show ¬i.val < 2 * b + (lows P S).card + H0.card by omega,hj]
  have hF (i:Fin 10) (hi:2 * b + (lows P S).card + H0.card + H1.card ≤ i.val):
      g i=(dF ⟨i.val - (2 * b + (lows P S).card + H0.card + H1.card),by have hh:=i.isLt;omega⟩).val:=by
    simp [g,show ¬i.val < 2 * b by omega,show ¬i.val < 2 * b + (lows P S).card by omega,
      show ¬i.val < 2 * b + (lows P S).card + H0.card by omega,show ¬i.val < 2 * b + (lows P S).card + H0.card + H1.card by omega]

  have hbmem (i:Fin 10) (hi:i.val < 2 * b):g i∈balSet P S:=by rw [hB i hi];exact he _
  have hlmem (i:Fin 10) (hi:2 * b ≤ i.val  ∧  i.val < 2 * b + (lows P S).card):g i∈(lows P S):=by rw [hL i hi];exact (c _).property
  have h0mem (i:Fin 10) (hi:2 * b + (lows P S).card ≤ i.val) (hj:i.val < 2 * b + (lows P S).card + H0.card):g i∈H0:=by rw [h0 i hi hj];exact (d0 _).property
  have h1mem (i:Fin 10) (hi:2 * b + (lows P S).card + H0.card ≤ i.val) (hj:i.val < 2 * b + (lows P S).card + H0.card + H1.card):g i∈H1:=by rw [h1 i hi hj];exact (d1 _).property
  have hfmem (i:Fin 10) (hi:2 * b + (lows P S).card + H0.card + H1.card ≤ i.val):g i∈(fullSet P S):=by rw [hF i hi];exact (dF _).property
  have hcat (i:Fin 10):g i∈extSet S:=by
    by_cases hb:i.val < 2 * b
    · exact (mem_filter.mp (hbmem i hb)).1
    · by_cases hl:i.val < 2 * b + (lows P S).card
      · exact (mem_filter.mp (hlmem i ⟨by omega,hl⟩)).1
      · by_cases ha:i.val < 2 * b + (lows P S).card + H0.card
        · exact (mem_filter.mp (hH0 (h0mem i (by omega) ha))).1
        · by_cases hc:i.val < 2 * b + (lows P S).card + H0.card + H1.card
          · exact (mem_filter.mp (hH1 (h1mem i (by omega) hc))).1
          · exact (mem_filter.mp (hfmem i (by omega))).1
  obtain ⟨dLB,dLBH,dLBHF⟩:=category_disjoint P S
  have injective:Function.Injective g:=by
    intro i j hij
    by_cases hb:i.val < 2 * b  <;> by_cases hb':j.val < 2 * b
    · rw [hB i hb,hB j hb'] at hij
      have h:=e.injective hij
      have hdiv:=congrArg (fun x:Fin b×Bool=>x.1.val) h
      have hmod:=congrArg Prod.snd h
      dsimp at hdiv hmod
      apply Fin.ext
      by_cases hi:i.val % 2=1  <;> by_cases hj:j.val % 2=1  <;> simp [hi,hj] at hmod  <;> omega
    · have hmem:=hbmem i hb
      rw [hij] at hmem
      by_cases hl:j.val < 2 * b + (lows P S).card
      · exact (disjoint_left.mp dLB (hlmem j ⟨by omega,hl⟩) hmem).elim
      · by_cases h0j:j.val < 2 * b + (lows P S).card + H0.card
        · exact (disjoint_left.mp dLBH (mem_union_right _ hmem) (hH0 (h0mem j (by omega) h0j))).elim
        · by_cases h1j:j.val < 2 * b + (lows P S).card + H0.card + H1.card
          · exact (disjoint_left.mp dLBH (mem_union_right _ hmem) (hH1 (h1mem j (by omega) h1j))).elim
          · exact (disjoint_left.mp dLBHF (mem_union_left _ (mem_union_right _ hmem)) (hfmem j (by omega))).elim
    · have hmem:=hbmem j hb'
      rw [←hij] at hmem
      by_cases hl:i.val < 2 * b + (lows P S).card
      · exact (disjoint_left.mp dLB (hlmem i ⟨by omega,hl⟩) hmem).elim
      · by_cases h0i:i.val < 2 * b + (lows P S).card + H0.card
        · exact (disjoint_left.mp dLBH (mem_union_right _ hmem) (hH0 (h0mem i (by omega) h0i))).elim
        · by_cases h1i:i.val < 2 * b + (lows P S).card + H0.card + H1.card
          · exact (disjoint_left.mp dLBH (mem_union_right _ hmem) (hH1 (h1mem i (by omega) h1i))).elim
          · exact (disjoint_left.mp dLBHF (mem_union_left _ (mem_union_right _ hmem)) (hfmem i (by omega))).elim
    · by_cases hl:i.val < 2 * b + (lows P S).card  <;> by_cases hl':j.val < 2 * b + (lows P S).card
      · rw [hL i ⟨by omega,hl⟩,hL j ⟨by omega,hl'⟩] at hij
        have h:=congrArg Fin.val (c.injective (Subtype.ext hij))
        apply Fin.ext;dsimp at h;omega
      · have hmem:=hlmem i ⟨by omega,hl⟩
        rw [hij] at hmem
        by_cases h0j:j.val < 2 * b + (lows P S).card + H0.card
        · exact (disjoint_left.mp dLBH (mem_union_left _ hmem) (hH0 (h0mem j (by omega) h0j))).elim
        · by_cases h1j:j.val < 2 * b + (lows P S).card + H0.card + H1.card
          · exact (disjoint_left.mp dLBH (mem_union_left _ hmem) (hH1 (h1mem j (by omega) h1j))).elim
          · exact (disjoint_left.mp dLBHF (mem_union_left _ (mem_union_left _ hmem)) (hfmem j (by omega))).elim
      · have hmem:=hlmem j ⟨by omega,hl'⟩
        rw [←hij] at hmem
        by_cases h0i:i.val < 2 * b + (lows P S).card + H0.card
        · exact (disjoint_left.mp dLBH (mem_union_left _ hmem) (hH0 (h0mem i (by omega) h0i))).elim
        · by_cases h1i:i.val < 2 * b + (lows P S).card + H0.card + H1.card
          · exact (disjoint_left.mp dLBH (mem_union_left _ hmem) (hH1 (h1mem i (by omega) h1i))).elim
          · exact (disjoint_left.mp dLBHF (mem_union_left _ (mem_union_left _ hmem)) (hfmem i (by omega))).elim
      · by_cases ha:i.val < 2 * b + (lows P S).card + H0.card  <;> by_cases ha':j.val < 2 * b + (lows P S).card + H0.card
        · rw [h0 i (by omega) ha,h0 j (by omega) ha'] at hij
          have h:=congrArg Fin.val (d0.injective (Subtype.ext hij))
          apply Fin.ext;dsimp at h;omega
        · have hmem:=h0mem i (by omega) ha
          rw [hij] at hmem
          by_cases h1j:j.val < 2 * b + (lows P S).card + H0.card + H1.card
          · exact (disjoint_left.mp hd hmem (h1mem j (by omega) h1j)).elim
          · exact (disjoint_left.mp dLBHF (mem_union_right _ (hH0 hmem)) (hfmem j (by omega))).elim
        · have hmem:=h0mem j (by omega) ha'
          rw [←hij] at hmem
          by_cases h1i:i.val < 2 * b + (lows P S).card + H0.card + H1.card
          · exact (disjoint_left.mp hd hmem (h1mem i (by omega) h1i)).elim
          · exact (disjoint_left.mp dLBHF (mem_union_right _ (hH0 hmem)) (hfmem i (by omega))).elim
        · by_cases hc:i.val < 2 * b + (lows P S).card + H0.card + H1.card  <;> by_cases hc':j.val < 2 * b + (lows P S).card + H0.card + H1.card
          · rw [h1 i (by omega) hc,h1 j (by omega) hc'] at hij
            have h:=congrArg Fin.val (d1.injective (Subtype.ext hij))
            apply Fin.ext;dsimp at h;omega
          · have hmem:=h1mem i (by omega) hc
            rw [hij] at hmem
            exact (disjoint_left.mp dLBHF (mem_union_right _ (hH1 hmem)) (hfmem j (by omega))).elim
          · have hmem:=h1mem j (by omega) hc'
            rw [←hij] at hmem
            exact (disjoint_left.mp dLBHF (mem_union_right _ (hH1 hmem)) (hfmem i (by omega))).elim
          · rw [hF i (by omega),hF j (by omega)] at hij
            have h:=congrArg Fin.val (dF.injective (Subtype.ext hij))
            apply Fin.ext;dsimp at h;omega
  exact ⟨⟨g,injective⟩,fun i=>(mem_sdiff.mp (hcat i)).2,hB,hL,h0mem,h1mem,hfmem⟩

def denseBase (l b h0 h1:Nat) (i j:Fin 10):Prop :=
  (j.val < 2*b ∧ i.val/2=j.val/2) ∨
  (2*b ≤ i.val ∧ j.val < 2*b+l) ∨
  (i.val=2*b ∧ 2*b+l ≤ j.val ∧ j.val < 2*b+l+h0) ∨
  (i.val=2*b+1 ∧ 2*b+l+h0 ≤ j.val ∧ j.val < 2*b+l+h0+h1)

def denseNew (l b h0 h1 mode:Nat) (i:Fin 10):Prop :=
  (i.val < 2*b ∧ i.val%2=0) ∨
  (2*b+l+h0+h1 ≤ i.val) ∨
  (mode=1 ∧ 2*b+l+h0 ≤ i.val ∧ i.val < 2*b+l+h0+h1) ∨
  (mode=2 ∧ 2*b+l ≤ i.val ∧ i.val < 2*b+l+h0)

instance (l b h0 h1:Nat) (i j:Fin 10):Decidable (denseBase l b h0 h1 i j):=by unfold denseBase;infer_instance
instance (l b h0 h1 m:Nat) (i:Fin 10):Decidable (denseNew l b h0 h1 m i):=by unfold denseNew;infer_instance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem dense_repair_zero (P:SimpleGraph (Fin 18)) (l b h0 h1:Nat)
    (g:Fin 10↪Fin 18) (hb:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseBase l b h0 h1 i j):
    ∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseEdge l b h0 h1 0 i j=true:=by
  intro i j hij ha
  have hx:i.val<j.val:=hij
  have hh:=hb i j hij ha
  unfold denseEdge
  simp only [min_eq_left hx.le,max_eq_right hx.le,if_neg hx.ne,show (0:Nat)≠3 by decide,ne_eq,not_true_eq_false,false_and,false_or,if_false,decide_eq_true_eq]
  exact hh


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem dense_repair_one (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
    (l b h0 h1 mode:Nat) (hm:mode=1∨mode=2)
    (u:Fin 10) (hu:u.val=2*b+mode-1)
    (g:Fin 10↪Fin 18) (hg:∀ i,g i∉S) (s:Fin 18) (hs:s∈S)
    (hb:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseBase l b h0 h1 i j)
    (hnew:∀ i:Fin 10,i≠u → P.Adj s (g i) → denseNew l b h0 h1 mode i):
    ∃ e:Fin 10↪Fin 18,∀ i j:Fin 10,i<j → P.Adj (e i) (e j) → denseEdge l b h0 h1 mode i j=true:=by
  classical
  let G (i:Fin 10):Fin 18:=if i=u then s else g i
  have hgi:Function.Injective G:=by
    intro i j he
    by_cases hi:i=u <;> by_cases hj:j=u
    · exact hi.trans hj.symm
    · simp only [G,hi,hj,if_true,if_false] at he
      exact (hg j (he ▸ hs)).elim
    · simp only [G,hi,hj,if_true,if_false] at he
      exact (hg i (he.symm ▸ hs)).elim
    · exact g.injective (by simpa [G,hi,hj] using he)
  refine ⟨⟨G,hgi⟩,?_⟩
  intro i j hij ha
  have hx:i.val<j.val:=hij
  have hm0:mode≠0:=by omega
  have hm3:mode≠3:=by omega
  unfold denseEdge
  simp only [min_eq_left hx.le,max_eq_right hx.le,if_neg hx.ne,if_neg hm3,true_and,hm0]
  by_cases hi:i=u
  · subst i
    have hj:j≠u:=hij.ne.symm
    have hjv:j.val≠2*b+mode-1:=fun he=>hj (Fin.ext (he.trans hu.symm))
    have hR:=hnew j hj (by simpa [G,hj] using ha)
    have hu' : u.val = 2*b+mode-1:=hu
    simpa [denseNew,hu',hm0,hjv] using hR
  · have hiv:i.val≠2*b+mode-1:=fun he=>hi (Fin.ext (he.trans hu.symm))
    by_cases hj:j=u
    · subst j
      have hR:=hnew i hi (by simpa [G,hi] using ha.symm)
      simpa [denseNew,hu,hm0,hiv] using hR
    · have hjv:j.val≠2*b+mode-1:=fun he=>hj (Fin.ext (he.trans hu.symm))
      have hh:=hb i j hij (by simpa [G,hi,hj] using ha)
      simpa [denseBase,hiv,hjv,hm0] using hh


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_dense_model_bounds (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (618970019714747783169716278:Nat).testBit (i.val * 10 + j.val)=false → ¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 8)
    (b:Nat) (c:Fin (lows P S).card ≃ lows P S)
    (H0 H1:Finset (Fin 18)) (hU:H0∪H1=highSet P S)
    (h0:∀ k:Fin (lows P S).card,∀ v∈H0,P.Adj (c k).val v↔k.val=0)
    (h1:∀ k:Fin (lows P S).card,∀ v∈H1,P.Adj (c k).val v↔k.val=1)
    (e:(Fin b×Bool)↪Fin 18) (he:∀ i,e i∈balSet P S)
    (heAdj:∀ i j,P.Adj (e i) (e j)↔i.1=j.1  ∧  i.2 ≠ j.2)
    (g:Fin 10↪Fin 18) (hg:∀ i,g i∉S)
    (hgB:∀ (i:Fin 10) (hi:i.val  <  2 * b),g i=e (⟨i.val / 2,by omega⟩,decide (i.val % 2=1)))
    (hgL:∀ (i:Fin 10) (hi:2 * b  ≤  i.val  ∧  i.val  <  2 * b + (lows P S).card),g i=(c ⟨i.val - 2 * b,by omega⟩).val)
    (hg0:∀ (i:Fin 10),2 * b + (lows P S).card  ≤  i.val → i.val  <  2 * b + (lows P S).card + H0.card → g i∈H0)
    (hg1:∀ (i:Fin 10),2 * b + (lows P S).card + H0.card  ≤  i.val → i.val  <  2 * b + (lows P S).card + H0.card + H1.card → g i∈H1)
    (hgF:∀ (i:Fin 10),2 * b + (lows P S).card + H0.card + H1.card  ≤  i.val → g i∈fullSet P S)
    (i j:Fin 10) (hij:i < j) (ha:P.Adj (g i) (g j)):
    (j.val < 2 * b  ∧  i.val / 2=j.val / 2)  ∨
    (2 * b ≤ i.val  ∧  j.val < 2 * b + (lows P S).card)  ∨
    (i.val=2 * b  ∧  2 * b + (lows P S).card ≤ j.val  ∧  j.val < 2 * b + (lows P S).card + H0.card)  ∨
    (i.val=2 * b + 1  ∧  2 * b + (lows P S).card + H0.card ≤ j.val  ∧  j.val < 2 * b + (lows P S).card + H0.card + H1.card) :=by
  classical
  have hij':i.val < j.val:=hij
  have hH0:H0⊆highSet P S:=hU ▸ subset_union_left
  have hH1:H1⊆highSet P S:=hU ▸ subset_union_right
  have hBmem (i:Fin 10) (hi:i.val < 2 * b):g i∈balSet P S:=by rw [hgB i hi];exact he _
  have hLmem (i:Fin 10) (hi:2 * b ≤ i.val  ∧  i.val < 2 * b + (lows P S).card):g i∈lows P S:=by rw [hgL i hi];exact (c _).property
  have hbound:=adjacent_support_sum P hm.1 S hS ha
  by_cases hb:j.val < 2 * b
  · have hi:i.val < 2 * b:=by omega
    rw [hgB i hi,hgB j hb] at ha
    exact Or.inl ⟨hb,congrArg Fin.val ((heAdj _ _).mp ha).1⟩
  by_cases hf:2 * b + (lows P S).card + H0.card + H1.card ≤ j.val
  · exact (dense_full_no P hm.1 S hS hI hα (hgF j hf) (hg i) ha.symm).elim
  by_cases hbi:i.val < 2 * b
  · have hi4:(supp P S (g i)).card=4:=(mem_filter.mp (hBmem i hbi)).2
    by_cases hjl:j.val < 2 * b + (lows P S).card
    · exact (first8_low_bal_nonadj P hm hn S hS hI hα _ _ (hLmem j ⟨by omega,hjl⟩) (hBmem i hbi) ha.symm).elim
    · by_cases hj0:j.val < 2 * b + (lows P S).card + H0.card
      · have hj5:5 ≤ (supp P S (g j)).card:=(mem_filter.mp (hH0 (hg0 j (by omega) hj0))).2.1
        omega
      · have hj5:5 ≤ (supp P S (g j)).card:=(mem_filter.mp (hH1 (hg1 j (by omega) (by omega)))).2.1
        omega
  by_cases hlj:j.val < 2 * b + (lows P S).card
  · exact Or.inr (Or.inl ⟨by omega,hlj⟩)
  by_cases hli:i.val < 2 * b + (lows P S).card
  · let k:Fin (lows P S).card:=⟨i.val - 2 * b,by omega⟩
    have hik:g i=(c k).val:=hgL i ⟨by omega,hli⟩
    by_cases hj0:j.val < 2 * b + (lows P S).card + H0.card
    · rw [hik] at ha
      have hk:k.val=0:=(h0 k _ (hg0 j (by omega) hj0)).mp ha
      change i.val - 2 * b=0 at hk
      exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,hj0⟩))
    · rw [hik] at ha
      have hk:k.val=1:=(h1 k _ (hg1 j (by omega) (by omega))).mp ha
      change i.val - 2 * b=1 at hk
      exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega⟩))
  have hh (x:Fin 10) (hx:2 * b + (lows P S).card ≤ x.val)
      (hx':x.val < 2 * b + (lows P S).card + H0.card + H1.card):5 ≤ (supp P S (g x)).card:=by
    by_cases h:x.val < 2 * b + (lows P S).card + H0.card
    · exact (mem_filter.mp (hH0 (hg0 x hx h))).2.1
    · exact (mem_filter.mp (hH1 (hg1 x (by omega) hx'))).2.1
  have hi5:=hh i (by omega) (by omega)
  have hj5:=hh j (by omega) (by omega)
  omega


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_dense_swap_neighbor (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (618970019714747783169716278:Nat).testBit (i.val * 10 + j.val)=false → ¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 8)
    (b:Nat) (c:Fin (lows P S).card ≃ lows P S)
    (H0 H1:Finset (Fin 18))
    (h0:∀ k:Fin (lows P S).card,∀ v∈H0,P.Adj (c k).val v↔k.val=0)
    (h1:∀ k:Fin (lows P S).card,∀ v∈H1,P.Adj (c k).val v↔k.val=1)
    (e:(Fin b×Bool)↪Fin 18)
    (s:Fin 18) (k:Fin (lows P S).card) (hs:s∈supp P S (c k).val)
    (hepos:∀ i:Fin b,¬P.Adj s (e (i,true)))
    (g:Fin 10↪Fin 18)
    (hgB:∀ (i:Fin 10) (hi:i.val  <  2 * b),g i=e (⟨i.val / 2,by omega⟩,decide (i.val % 2=1)))
    (hgL:∀ (i:Fin 10) (hi:2 * b  ≤  i.val  ∧  i.val  <  2 * b + (lows P S).card),g i=(c ⟨i.val - 2 * b,by omega⟩).val)
    (hg0:∀ (i:Fin 10),2 * b + (lows P S).card  ≤  i.val → i.val  <  2 * b + (lows P S).card + H0.card → g i∈H0)
    (hg1:∀ (i:Fin 10),2 * b + (lows P S).card + H0.card  ≤  i.val → i.val  <  2 * b + (lows P S).card + H0.card + H1.card → g i∈H1)
    (i:Fin 10) (hi:i.val ≠ 2 * b + k.val) (ha:P.Adj s (g i)):
    (i.val < 2 * b  ∧  i.val % 2=0)  ∨
    (2 * b + (lows P S).card + H0.card + H1.card ≤ i.val)  ∨
    (k.val=0  ∧  2 * b + (lows P S).card + H0.card ≤ i.val  ∧  i.val < 2 * b + (lows P S).card + H0.card + H1.card)  ∨
    (k.val=1  ∧  2 * b + (lows P S).card ≤ i.val  ∧  i.val < 2 * b + (lows P S).card + H0.card):=by
  classical
  have hL: (lows P S).card ≤ 2:=first8_dense_low_card P hm hn S hS hI hα
  have hkL:=k.isLt
  by_cases hb:i.val < 2 * b
  · refine Or.inl ⟨hb,?_⟩
    by_contra! hh
    have hmod:i.val % 2=1:=by omega
    have hx:=hgB i hb
    simp only [hmod,decide_true] at hx
    exact hepos _ (hx ▸ ha)
  by_cases hf:2 * b + (lows P S).card + H0.card + H1.card ≤ i.val
  · exact Or.inr (Or.inl hf)
  by_cases hl:i.val < 2 * b + (lows P S).card
  · let j:Fin (lows P S).card:=⟨i.val - 2 * b,by omega⟩
    have hj:g i=(c j).val:=hgL i ⟨by omega,hl⟩
    have hne:j ≠ k:=fun he=>hi (by have hh:=congrArg Fin.val he;change i.val - 2 * b=k.val at hh;omega)
    have hu:(c k).val∉S:=(mem_sdiff.mp (mem_filter.mp (c k).property).1).2
    have hv:(c j).val∉S:=(mem_sdiff.mp (mem_filter.mp (c j).property).1).2
    obtain ⟨_,_,hd⟩:=first8_low_pair_structure P hm.1 hn S hS hI (c k).val (c j).val hu hv
      (fun he=>hne (c.injective (Subtype.ext he.symm)))
      ⟨support_positive P S hS hI hα _ hu,(mem_filter.mp (c k).property).2⟩
      ⟨support_positive P S hS hI hα _ hv,(mem_filter.mp (c j).property).2⟩
    rw [hj] at ha
    exact (disjoint_left.mp hd hs (mem_filter.mpr ⟨(mem_filter.mp hs).1,ha.symm⟩)).elim
  have hsAdj:P.Adj (c k).val s:=(mem_filter.mp hs).2
  by_cases h0i:i.val < 2 * b + (lows P S).card + H0.card
  · have hneq:k.val ≠ 0:=by
      intro hk
      have hka: P.Adj (c k).val (g i):=(h0 k _ (hg0 i (by omega) h0i)).mpr hk
      exact (P.isIndepSet_neighborSet_of_triangleFree hm.1 _ hsAdj hka ha.ne ha)
    exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,h0i⟩))
  · have hneq:k.val ≠ 1:=by
      intro hk
      have hka: P.Adj (c k).val (g i):=(h1 k _ (hg1 i (by omega) (by omega))).mpr hk
      exact (P.isIndepSet_neighborSet_of_triangleFree hm.1 _ hsAdj hka ha.ne ha)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_transport (P:SimpleGraph (Fin 18))
    (l b h0 h1 mode:Nat) (a:List Nat) (hcert:first8OK l b h0 h1 mode a)
    (g:Fin 10↪Fin 18)
    (hg:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseEdge l b h0 h1 mode i j=true):
    ∃ f:Fin 10↪Fin 18,∀ i j,i<j → (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j):=by
  obtain ⟨_,hinj,hmap⟩:=hcert
  let p:Fin 10↪Fin 10:=⟨denseMap a,hinj⟩
  refine ⟨p.trans g,?_⟩
  intro i j hij hm ha
  have hF:=hmap i j hij hm
  have hne:denseMap a i≠denseMap a j:=hinj.ne hij.ne
  have hs:∀ x y:Fin 10,denseEdge l b h0 h1 mode x y=denseEdge l b h0 h1 mode y x:=by
    intro x y;unfold denseEdge;rw [min_comm x.val y.val,max_comm x.val y.val]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [hg _ _ h ha] at hF;contradiction
  · rw [hs,hg _ _ h ha.symm] at hF;contradiction

def first8Canonical (i j:Fin 18):Bool :=
  let x:=min i.val j.val
  let y:=max i.val j.val
  if y < 8 then false else
  if x < 8 then
    if y=8 then decide (x < 3) else
    if y=9 then decide (3 ≤ x ∧ x < 6) else
    if y < 13 then decide (3 ≤ x) else
    if y < 16 then decide (x < 3 ∨ 6 ≤ x) else true
  else decide (x=8 ∧ y=9 ∨ x=8 ∧ 10 ≤ y ∧ y < 13 ∨ x=9 ∧ 13 ≤ y ∧ y < 16)

def first8Perm (i:Fin 18):Fin 18:=![0,1,2,6,7,11,14,15,12,13,8,9,10,3,4,5,16,17] i


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Perm_inj : Function.Injective first8Perm :=by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8Canonical_mask : ∀ i j:Fin 18,first8Canonical i j=true ↔
    (first8Perm i).val≠(first8Perm j).val ∧
    (0xc8c7c8c70e7039c63e1c1f80180c0c00001df8:Nat).testBit
      (max (first8Perm i).val (first8Perm j).val*(max (first8Perm i).val (first8Perm j).val-1)/2+
       min (first8Perm i).val (first8Perm j).val)=true:=by decide


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_support_label (S A B:Finset (Fin 18)) (hSA:A⊆S) (hSB:B⊆S)
    (hd:Disjoint A B) (hS:S.card=8) (hA:A.card=3) (hB:B.card=3):
    ∃ g:Fin 8↪Fin 18,(∀ i,g i∈S) ∧
      (∀ i,g i∈A↔i.val < 3) ∧ (∀ i,g i∈B↔3 ≤ i.val ∧ i.val < 6):=by
  classical
  let C:=S\(A∪B)
  have hC:C.card=2:=by rw [show C=S\(A∪B) from rfl,card_sdiff_of_subset (union_subset hSA hSB),card_union_of_disjoint hd,hS,hA,hB]
  let a:Fin 3≃A:=Fintype.equivOfCardEq (by simp [hA])
  let b:Fin 3≃B:=Fintype.equivOfCardEq (by simp [hB])
  let c:Fin 2≃C:=Fintype.equivOfCardEq (by simp [hC])
  let G (i:Fin 8):Fin 18:=
    if hi:i.val < 3 then (a ⟨i.val,hi⟩).val
    else if hi:i.val < 6 then (b ⟨i.val-3,by omega⟩).val
    else (c ⟨i.val-6,by have hh:=i.isLt;omega⟩).val
  have hG0 (i:Fin 8) (hi:i.val < 3):G i=(a ⟨i.val,hi⟩).val:=by simp [G,hi]
  have hG1 (i:Fin 8) (hi:3 ≤ i.val ∧ i.val < 6):G i=(b ⟨i.val-3,by omega⟩).val:=by simp [G,show ¬i.val < 3 by omega,hi.2]
  have hG2 (i:Fin 8) (hi:6 ≤ i.val):G i=(c ⟨i.val-6,by have hh:=i.isLt;omega⟩).val:=by simp [G,show ¬i.val < 3 by omega,show ¬i.val < 6 by omega]
  have hG0A (i:Fin 8) (hi:i.val < 3):G i∈A:=by rw [hG0 i hi];exact (a _).property
  have hG1B (i:Fin 8) (hi:3 ≤ i.val ∧ i.val < 6):G i∈B:=by rw [hG1 i hi];exact (b _).property
  have hG2C (i:Fin 8) (hi:6 ≤ i.val):G i∈C:=by rw [hG2 i hi];exact (c _).property
  have hGC (i:Fin 8) (hi:6 ≤ i.val):G i∉A∪B:=(mem_sdiff.mp (hG2C i hi)).2
  have hGS (i:Fin 8):G i∈S:=by
    by_cases hi:i.val < 3
    · exact hSA (hG0A i hi)
    · by_cases hj:i.val < 6
      · exact hSB (hG1B i ⟨by omega,hj⟩)
      · exact (mem_sdiff.mp (hG2C i (by omega))).1
  have hGA (i:Fin 8):G i∈A↔i.val < 3:=by
    constructor
    · intro h
      by_contra! hi
      by_cases hj:i.val < 6
      · exact Finset.disjoint_left.mp hd h (hG1B i ⟨hi,hj⟩)
      · exact hGC i (by omega) (mem_union_left _ h)
    · exact hG0A i
  have hGB (i:Fin 8):G i∈B↔3 ≤ i.val ∧ i.val < 6:=by
    constructor
    · intro h
      have hi:3 ≤ i.val:=by by_contra! h';exact Finset.disjoint_left.mp hd (hG0A i h') h
      have hj:i.val < 6:=by by_contra! h';exact hGC i h' (mem_union_right _ h)
      exact ⟨hi,hj⟩
    · exact hG1B i
  have hGinj:Function.Injective G:=by
    intro i j he
    have hAiff:i.val < 3↔j.val < 3:=by rw [←hGA,←hGA,he]
    have hBiff:(3 ≤ i.val ∧ i.val < 6)↔(3 ≤ j.val ∧ j.val < 6):=by rw [←hGB,←hGB,he]
    by_cases hi:i.val < 3
    · rw [hG0 i hi,hG0 j (hAiff.mp hi)] at he
      exact Fin.ext (congrArg (fun x:Fin 3=>x.val) (a.injective (Subtype.ext he)))
    · by_cases hj:i.val < 6
      · have hi':3 ≤ i.val ∧ i.val < 6:=⟨by omega,hj⟩
        rw [hG1 i hi',hG1 j (hBiff.mp hi')] at he
        have H:=congrArg Fin.val (b.injective (Subtype.ext he))
        exact Fin.ext (by dsimp at H;omega)
      · have hj':6 ≤ j.val:=by
          by_contra! hh
          have hh':3 ≤ j.val:=by by_contra! ht;exact hi (hAiff.mpr ht)
          exact hj (hBiff.mpr ⟨hh',hh⟩).2
        rw [hG2 i (by omega),hG2 j hj'] at he
        have H:=congrArg Fin.val (c.injective (Subtype.ext he))
        exact Fin.ext (by dsimp at H;omega)
  exact ⟨⟨G,hGinj⟩,hGS,hGA,hGB⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_exception_iso (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card ≤ 8)
    (c:Fin (lows P S).card≃lows P S)
    (H0 H1:Finset (Fin 18)) (hd:Disjoint H0 H1) (hU:H0∪H1=highSet P S)
    (h0:∀ k:Fin (lows P S).card,∀ v∈H0,P.Adj (c k).val v↔k.val=0)
    (h1:∀ k:Fin (lows P S).card,∀ v∈H1,P.Adj (c k).val v↔k.val=1)
    (hl:(lows P S).card=2) (hB:(balSet P S).card=0)
    (hh0:H0.card=3) (hh1:H1.card=3) (hF:(fullSet P S).card=2):
    ∃ e:Fin 18≃Fin 18,∀ i j,P.Adj i j↔(e i).val≠(e j).val ∧
      (0xc8c7c8c70e7039c63e1c1f80180c0c00001df8:Nat).testBit
       (max (e i).val (e j).val*(max (e i).val (e j).val-1)/2+min (e i).val (e j).val)=true:=by
  classical
  let k0:Fin (lows P S).card:=⟨0,by omega⟩
  let k1:Fin (lows P S).card:=⟨1,by omega⟩
  let u:Fin 18:=(c k0).val
  let v:Fin 18:=(c k1).val
  have huL:u∈lows P S:=(c k0).property
  have hvL:v∈lows P S:=(c k1).property
  have hu:u∉S:=(mem_sdiff.mp (mem_filter.mp huL).1).2
  have hv:v∉S:=(mem_sdiff.mp (mem_filter.mp hvL).1).2
  have huv:u≠v:=fun h=>by
    have hh:=congrArg Fin.val (c.injective (Subtype.ext h));change 0=1 at hh;omega
  obtain ⟨hu3,hv3,hdis⟩:=first8_low_pair_structure P hm.1 hn S hS hI u v hu hv huv
    ⟨support_positive P S hS hI hα u hu,(mem_filter.mp huL).2⟩
    ⟨support_positive P S hS hI hα v hv,(mem_filter.mp hvL).2⟩
  let A:=supp P S u
  let B:=supp P S v
  obtain ⟨s,hsS,hsA,hsB⟩:=first8_support_label S A B (filter_subset _ _) (filter_subset _ _) hdis hS hu3 hv3
  let ee:(Fin 0×Bool)↪Fin 18:=⟨fun x=>Fin.elim0 x.1,fun i=>Fin.elim0 i.1⟩
  have hEE:∀ i,ee i∈balSet P S:=fun i=>Fin.elim0 i.1
  have hct:2*0+(lows P S).card+H0.card+H1.card+(fullSet P S).card=10:=by omega
  obtain ⟨g,hg,hgB,hgL,hg0,hg1,hgF⟩:=dense_label P S 0 c H0 H1 hd hU hct ee hEE
  have hgU:g 0=u:=by
    have H:=hgL 0 ⟨by decide,by simpa [hl]⟩
    simpa [u,k0] using H
  have hgV:g 1=v:=by
    have H:=hgL 1 ⟨by decide,by simpa [hl]⟩
    simpa [v,k1] using H
  have hgH0 (i:Fin 10) (hi:2 ≤ i.val) (hj:i.val < 5):g i∈H0:=hg0 i (by simpa [hl] using hi) (by simpa [hl,hh0] using hj)
  have hgH1 (i:Fin 10) (hi:5 ≤ i.val) (hj:i.val < 8):g i∈H1:=hg1 i (by simpa [hl,hh0] using hi) (by simpa [hl,hh0,hh1] using hj)
  have hgFull (i:Fin 10) (hi:8 ≤ i.val):g i∈fullSet P S:=hgF i (by simpa [hl,hh0,hh1] using hi)
  have hH0:H0⊆highSet P S:=hU ▸ subset_union_left
  have hH1:H1⊆highSet P S:=hU ▸ subset_union_right
  have comp0 (w:Fin 18) (hw:w∈H0):supp P S w=S\A:=by
    have hwH:=hH0 hw
    have hwS:w∉S:=(mem_sdiff.mp (mem_filter.mp hwH).1).2
    obtain ⟨t,ht,_,ha,huniq,hcomp⟩:=first8_high_unique_low P hm hn S hS hI hα w hwS (mem_filter.mp hwH).2.1 (mem_filter.mp hwH).2.2
    have huadj:P.Adj u w:=(h0 k0 w hw).mpr rfl
    have htu:u=t:=huniq u hu huadj.symm
    rw [←htu] at hcomp
    change A=S\supp P S w at hcomp
    rw [hcomp,Finset.sdiff_sdiff_eq_self (show supp P S w⊆S from filter_subset _ _)]
  have comp1 (w:Fin 18) (hw:w∈H1):supp P S w=S\B:=by
    have hwH:=hH1 hw
    have hwS:w∉S:=(mem_sdiff.mp (mem_filter.mp hwH).1).2
    obtain ⟨t,ht,_,ha,huniq,hcomp⟩:=first8_high_unique_low P hm hn S hS hI hα w hwS (mem_filter.mp hwH).2.1 (mem_filter.mp hwH).2.2
    have hvadj:P.Adj v w:=(h1 k1 w hw).mpr rfl
    have htv:v=t:=huniq v hv hvadj.symm
    rw [←htv] at hcomp
    change B=S\supp P S w at hcomp
    rw [hcomp,Finset.sdiff_sdiff_eq_self (show supp P S w⊆S from filter_subset _ _)]
  let G (i:Fin 18):Fin 18:=if hi:i.val < 8 then s ⟨i.val,hi⟩ else g ⟨i.val-8,by have hh:=i.isLt;omega⟩
  have hGS (i:Fin 18) (hi:i.val < 8):G i=s ⟨i.val,hi⟩:=by simp [G,hi]
  have hGT (i:Fin 18) (hi:8 ≤ i.val):G i=g ⟨i.val-8,by have hh:=i.isLt;omega⟩:=by simp [G,show ¬i.val < 8 by omega]
  have hGSmem (i:Fin 18) (hi:i.val < 8):G i∈S:=by rw [hGS i hi];exact hsS _
  have hGTmem (i:Fin 18) (hi:8 ≤ i.val):G i∉S:=by rw [hGT i hi];exact hg _
  have hGinj:Function.Injective G:=by
    intro i j he
    by_cases hi:i.val < 8 <;> by_cases hj:j.val < 8
    · rw [hGS i hi,hGS j hj] at he
      exact Fin.ext (congrArg (fun z:Fin 8=>z.val) (s.injective he))
    · exact (hGTmem j (by omega) (he ▸ hGSmem i hi)).elim
    · exact (hGTmem i (by omega) (he.symm ▸ hGSmem j hj)).elim
    · rw [hGT i (by omega),hGT j (by omega)] at he
      have hh:=congrArg Fin.val (g.injective he)
      exact Fin.ext (by dsimp at hh;omega)
  have houter (i j:Fin 10) (hi:i < j):
      P.Adj (g i) (g j)↔
        (i.val=0 ∧ j.val=1 ∨ i.val=0 ∧ 2 ≤ j.val ∧ j.val < 5 ∨ i.val=1 ∧ 5 ≤ j.val ∧ j.val < 8):=by
    have H:=first8_dense_model_bounds P hm hn S hS hI hα 0 c H0 H1 hU h0 h1 ee hEE
      (fun i=>Fin.elim0 i.1) g hg hgB hgL hg0 hg1 hgF i j hi
    constructor
    · intro ha
      specialize H ha
      have hh:i.val < j.val:=hi
      rw [hl,hh0,hh1] at H
      simp only [mul_zero,zero_add] at H
      omega
    · rintro (h|h|h)
      · obtain ⟨h1',h2'⟩:=h
        have hi':i=0:=Fin.ext h1'
        have hj':j=1:=Fin.ext h2'
        rw [hi',hj',hgU,hgV]
        exact first8_dense_lows_adj P hm hn S hS hI hα u v huL hvL huv
      · obtain ⟨h1',h2',h3'⟩:=h
        have hi':i=0:=Fin.ext h1'
        rw [hi',hgU]
        exact (h0 k0 _ (hgH0 j h2' h3')).mpr rfl
      · obtain ⟨h1',h2',h3'⟩:=h
        have hi':i=1:=Fin.ext h1'
        rw [hi',hgV]
        exact (h1 k1 _ (hgH1 j h2' h3')).mpr rfl
  have hcross (i:Fin 8) (j:Fin 10):
      P.Adj (s i) (g j)↔
        (if j.val=0 then i.val < 3 else if j.val=1 then 3 ≤ i.val ∧ i.val < 6 else
         if j.val < 5 then 3 ≤ i.val else if j.val < 8 then i.val < 3 ∨ 6 ≤ i.val else True):=by
    by_cases h0':j.val=0
    · have hj:j=0:=Fin.ext h0'
      rw [hj,hgU]
      simp only [Fin.val_zero,if_true]
      have ht:s i∈A↔P.Adj (s i) u:=by simp [A,supp,hsS i,P.adj_comm]
      exact ht.symm.trans (hsA i)
    · simp only [if_neg h0']
      by_cases h1':j.val=1
      · have hj:j=1:=Fin.ext h1'
        rw [hj,hgV]
        simp only [Fin.val_one,if_true]
        have ht:s i∈B↔P.Adj (s i) v:=by simp [B,supp,hsS i,P.adj_comm]
        exact ht.symm.trans (hsB i)
      · simp only [if_neg h1']
        have hmem:s i∈supp P S (g j)↔P.Adj (s i) (g j):=by simp [supp,hsS i,P.adj_comm]
        by_cases h5:j.val < 5
        · rw [if_pos h5,←hmem,comp0 _ (hgH0 j (by omega) h5)]
          simp [hsS i,hsA i]
        · simp only [if_neg h5]
          by_cases h8:j.val < 8
          · rw [if_pos h8,←hmem,comp1 _ (hgH1 j (by omega) h8)]
            simp [hsS i,hsB i]
            omega
          · rw [if_neg h8,←hmem]
            have hh:(supp P S (g j)).card=8:=(mem_filter.mp (hgFull j (by omega))).2
            have he:=eq_of_subset_of_card_le (show supp P S (g j)⊆S from filter_subset _ _) (by omega : S.card≤(supp P S (g j)).card)
            simp [he,hsS i]
  have hAdjOrd (i j:Fin 18) (hij:i < j):P.Adj (G i) (G j)↔first8Canonical i j=true:=by
    have hi:i.val < j.val:=hij
    unfold first8Canonical
    simp only [min_eq_left hi.le,max_eq_right hi.le]
    by_cases hj:j.val < 8
    · simp only [if_pos hj,Bool.false_eq_true,iff_false]
      exact fun ha=>hI (hGSmem i (by omega)) (hGSmem j hj) ha.ne ha
    · simp only [if_neg hj]
      by_cases hi8:i.val < 8
      · simp only [if_pos hi8]
        rw [hGS i hi8,hGT j (by omega)]
        have hh:=hcross ⟨i.val,hi8⟩ ⟨j.val-8,by have hh:=j.isLt;omega⟩
        by_cases h8:j.val=8
        · simp [h8] at hh ⊢
          exact hh
        · by_cases h9:j.val=9
          · simp [h8,h9] at hh ⊢
            exact hh
          · by_cases h13:j.val < 13
            · simp [h8,h9,h13,show j.val-8≠0 by omega,show j.val-8≠1 by omega,show j.val-8 < 5 by omega] at hh ⊢
              exact hh
            · by_cases h16:j.val < 16
              · simp [h8,h9,h13,h16,show j.val-8≠0 by omega,show j.val-8≠1 by omega,show ¬j.val-8 < 5 by omega,show j.val-8 < 8 by omega] at hh ⊢
                exact hh
              · simp [h8,h9,h13,h16,show j.val-8≠0 by omega,show j.val-8≠1 by omega,show ¬j.val-8 < 5 by omega,show ¬j.val-8 < 8 by omega] at hh ⊢
                exact hh
      · simp only [if_neg hi8,decide_eq_true_eq]
        rw [hGT i (by omega),hGT j (by omega),houter _ _ (by change i.val-8 < j.val-8;omega)]
        dsimp
        omega
  have hAdj (i j:Fin 18):P.Adj (G i) (G j)↔first8Canonical i j=true:=by
    rcases lt_trichotomy i j with h|rfl|h
    · exact hAdjOrd _ _ h
    · have hf:first8Canonical i i=false:=by unfold first8Canonical;simp;intro hi;rw [if_neg (by omega)];omega
      simp [hf]
    · have he:first8Canonical i j=first8Canonical j i:=by unfold first8Canonical;rw [min_comm,max_comm]
      rw [he,←hAdjOrd j i h,P.adj_comm]
  let E:Fin 18≃Fin 18:=Equiv.ofBijective G (Finite.injective_iff_bijective.mp hGinj)
  let F:Fin 18≃Fin 18:=Equiv.ofBijective first8Perm (Finite.injective_iff_bijective.mp first8Perm_inj)
  refine ⟨E.symm.trans F,?_⟩
  intro i j
  have hh:=hAdj (E.symm i) (E.symm j)
  have he:=first8Canonical_mask (E.symm i) (E.symm j)
  change P.Adj (E (E.symm i)) (E (E.symm j))↔_ at hh
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
  exact hh.trans he


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem first8_class (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 8)
    :∃ e:Fin 18≃Fin 18,∀ i j,P.Adj i j↔(e i).val≠(e j).val ∧
      (0xc8c7c8c70e7039c63e1c1f80180c0c00001df8:Nat).testBit
       (max (e i).val (e j).val*(max (e i).val (e j).val-1)/2+min (e i).val (e j).val)=true:=by
  classical
  let l:Nat:=(lows P S).card
  let c:Fin l≃lows P S:=Fintype.equivOfCardEq (by simp [l])
  have hl:l ≤ 2:=first8_dense_low_card P hm hn S hS hI hα
  obtain ⟨H0,H1,hd,hU,h0,h1,hzero,hone,htwo⟩:=first8_dense_partition P hm hn S hS hI hα c
  obtain ⟨b,hB'⟩:=first8_bal_even P hm hn S hS hI hα
  have hB:(balSet P S).card=2*b:=by omega
  obtain ⟨s₀,hs₀⟩:=card_pos.mp (show 0 < S.card by omega)
  obtain ⟨e,he,heall,heAdj,hepos⟩:=first8_dense_balance_pairs P hm hn S hS hI hα b hB s₀ hs₀
  have hgate:=first8_profile_gate P hm hn S hS hI hα c H0 H1 hd hU h0 h1 hzero hone htwo b hB e he heAdj
  change first8Gate l b H0.card H1.card (fullSet P S).card at hgate
  have hct:2*b+l+H0.card+H1.card+(fullSet P S).card=10:=hgate.2.1
  rcases first8Certificate _ _ _ _ _ hgate with hExc|⟨mode,a,hcert⟩
  · obtain ⟨hls,hbs,h0s,h1s,hFs⟩:=hExc
    exact first8_exception_iso P hm hn S hS hI hα c H0 H1 hd hU h0 h1 hls (by omega) h0s h1s hFs
  · have hmode:=hcert.1
    have makeModel (s:Fin 18) (hs:s∈S):
        ∃ g:Fin 10↪Fin 18,(∀ i,g i∉S) ∧
        (∀ i j:Fin 10,i < j → P.Adj (g i) (g j) → denseBase l b H0.card H1.card i j) ∧
        (∀ (k:Fin l) (s':Fin 18),s'∈supp P S (c k).val → (s'=s∨b=0) →
          ∀ i:Fin 10,i.val≠2*b+k.val → P.Adj s' (g i) → denseNew l b H0.card H1.card (k.val+1) i):=by
      obtain ⟨e,he,heall,heAdj,hepos⟩:=first8_dense_balance_pairs P hm hn S hS hI hα b hB s hs
      obtain ⟨g,hg,hgB,hgL,hg0,hg1,hgF⟩:=dense_label P S b c H0 H1 hd hU hct e he
      refine ⟨g,hg,?_,?_⟩
      · intro i j hij ha
        exact first8_dense_model_bounds P hm hn S hS hI hα b c H0 H1 hU h0 h1 e he heAdj g hg hgB hgL hg0 hg1 hgF i j hij ha
      · intro k s' hs' hcase i hi ha
        have hep:∀ i:Fin b,¬P.Adj s' (e (i,true)):=by
          rcases hcase with rfl|hb
          · exact hepos
          · intro i
            have hh:=i.isLt
            omega
        have H:=first8_dense_swap_neighbor P hm hn S hS hI hα b c H0 H1 h0 h1 e s' k hs' hep g hgB hgL hg0 hg1 i hi ha
        change _ ∨ _ ∨ (k.val=0 ∧ 2*b+l+H0.card ≤ i.val ∧ i.val < 2*b+l+H0.card+H1.card) ∨
          (k.val=1 ∧ 2*b+l ≤ i.val ∧ i.val < 2*b+l+H0.card) at H
        unfold denseNew
        rcases H with h|h|⟨h,h'⟩|⟨h,h'⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega,h'⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega,h'⟩))
    by_cases hm0:mode=0
    · subst mode
      obtain ⟨g,_,hb,_⟩:=makeModel s₀ hs₀
      exact (hn (first8_transport P _ _ _ _ _ a hcert g (dense_repair_zero P _ _ _ _ g hb))).elim
    have h12:mode=1∨mode=2:=by omega
    let k:Fin l:=⟨mode-1,by omega⟩
    have hk:(c k).val∉S:=(mem_sdiff.mp (mem_filter.mp (c k).property).1).2
    obtain ⟨s,hs⟩:=card_pos.mp (support_positive P S hS hI hα _ hk)
    have hsS:s∈S:=(mem_filter.mp hs).1
    obtain ⟨g,hg,hb,hnew⟩:=makeModel s hsS
    let u:Fin 10:=⟨2*b+mode-1,by omega⟩
    have hu:u.val=2*b+mode-1:=rfl
    have hku:k.val+1=mode:=by change mode-1+1=mode;omega
    obtain ⟨G,hG⟩:=dense_repair_one P S l b H0.card H1.card mode h12 u hu g hg s hsS hb (by
      intro i hi ha
      have hn':i.val≠2*b+k.val:=by
        intro he
        apply hi
        apply Fin.ext
        change mode-1+1=mode at hku
        change i.val=2*b+(mode-1) at he
        change i.val=2*b+mode-1
        omega
      have hh:=hnew k s hs (Or.inl rfl) i hn' ha
      rwa [hku] at hh)
    exact (hn (first8_transport P _ _ _ _ _ a hcert G hG)).elim

end E18SparseEight
end OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H3
open OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H3
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1.H3 := by
  classical
  intro P hm hn hα h8 hlow
  obtain ⟨S,hS,hI⟩:=h8
  obtain ⟨e,he⟩:=E18SparseEight.first8_class P hm hn S hS hI hα
  exact ⟨0xc8c7c8c70e7039c63e1c1f80180c0c00001df8,by simp,e,he⟩
