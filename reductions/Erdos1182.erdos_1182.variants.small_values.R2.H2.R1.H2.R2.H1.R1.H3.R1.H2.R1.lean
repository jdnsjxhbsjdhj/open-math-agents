import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1
import Mathlib
-- Credit: @kumagi
/-! Exclude independence eight in the dense 18-vertex case by counting the
balanced complementary matching pairs, small centres, high leaves and full
support vertices. The 67 possible exterior profiles admit explicit maps,
with one or two small-centre replacements where necessary. The remaining
independence-six and -seven classification problems are separate. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_pair_embed :
  ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
    (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18))) (u v:Fin 18)
    (hu:u∉S) (hv:v∉S) (hne:u≠v) (hnuv:¬P.Adj u v)
    (hlo:(S.filter (fun x=>P.Adj u x∨P.Adj v x)).card≤4), ∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j) := by
  have pair_embed (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18))) (u v:Fin 18)
      (hu:u∉S) (hv:v∉S) (hne:u≠v) (hnuv:¬P.Adj u v)
      (hlo:(S.filter (fun x=>P.Adj u x∨P.Adj v x)).card≤4) :
      ∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j):=by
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
    have hbitJ:∀ i j:Fin 10, i<j→((i=0∨i=3)∧j∈J ∨ (j=0∨j=3)∧i∈J)→(72057645653176374:Nat).testBit (i.val*10+j.val)=true:=by decide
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
  exact @pair_embed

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
theorem packed_exterior_disjoint :
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
    {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := by
  have exterior_disjoint (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v):Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)):=by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (P.isIndepSet_neighborSet_of_triangleFree ht z) (mem_filter.mp hz).2.symm (mem_filter.mp hz').2.symm ha.ne ha
  exact @exterior_disjoint

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_cross_degree_sum :
  ∀ (P:SimpleGraph (Fin 18)) [DecidableRel P.Adj] (S:Finset (Fin 18))
    (hI:P.IsIndepSet (S:Set (Fin 18))), (∑ u∈S,P.degree u)=∑ v∈(univ\S),(S.filter (P.Adj v)).card := by
  have cross_degree_sum (P:SimpleGraph (Fin 18)) [DecidableRel P.Adj] (S:Finset (Fin 18))
      (hI:P.IsIndepSet (S:Set (Fin 18))):
      (∑ u∈S,P.degree u)=∑ v∈(univ\S),(S.filter (P.Adj v)).card:=by
    classical
    let T:Finset (Fin 18):=univ\S
    have hfil (u:Fin 18) (hu:u∈S):P.neighborFinset u=T.filter (P.Adj u):=by
      ext v
      rw [mem_neighborFinset,mem_filter]
      constructor
      · intro ha
        exact ⟨mem_sdiff.mpr ⟨mem_univ _,fun hv=>hI hu hv ha.ne ha⟩,ha⟩
      · exact fun h=>h.2
    calc
      _ = ∑ u∈S,∑ v∈T,if P.Adj u v then (1:Nat) else 0:=by
        apply Finset.sum_congr rfl
        intro u hu
        rw [←card_neighborFinset_eq_degree,hfil u hu]
        simp [Finset.sum_boole]
      _ = ∑ v∈T,∑ u∈S,if P.Adj u v then (1:Nat) else 0:=Finset.sum_comm
      _ = _:=by
        apply Finset.sum_congr rfl
        intro v hv
        calc
          _=∑ u∈S,if P.Adj v u then (1:Nat) else 0:=by
            apply Finset.sum_congr rfl;intro u hu
            by_cases h:P.Adj u v
            · simp [h,h.symm]
            · have h':¬P.Adj v u:=fun ha=>h ha.symm
              simp [h,h']
          _=_:=by simp [Finset.sum_boole]
  exact @cross_degree_sum

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_matching_supports :
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
    (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v)
    (hu:(S.filter (P.Adj u)).card=4) (hv:(S.filter (P.Adj v)).card=4), S.filter (P.Adj v)=S\S.filter (P.Adj u) := by
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have matching_supports (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v)
      (hu:(S.filter (P.Adj u)).card=4) (hv:(S.filter (P.Adj v)).card=4):
      S.filter (P.Adj v)=S\S.filter (P.Adj u):=by
    classical
    have hd:=exterior_disjoint P ht S ha
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun h=>Finset.disjoint_left.mp hd h hx⟩
    · rw [card_sdiff_of_subset (filter_subset _ _),hS,hu,hv]
  exact @matching_supports

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_lowGen_complete :
  let lowGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 4).filter fun r=>decide (lo≤r)).flatMap fun r=>(rec r).map (r::·))
  ∀ (L:List Nat) (lo:Nat) (hs:L.Pairwise (·≤·))
    (hlo:∀ r∈L,lo≤r) (hhi:∀ r∈L,r<4), L∈lowGen L.length lo := by
  intro lowGen
  have lowGen_complete (L:List Nat) (lo:Nat) (hs:L.Pairwise (·≤·))
      (hlo:∀ r∈L,lo≤r) (hhi:∀ r∈L,r<4):L∈lowGen L.length lo:=by
    induction L generalizing lo with
    | nil=>simp [lowGen]
    | cons r R ih=>
      simp only [List.length_cons,lowGen]
      apply List.mem_flatMap.mpr
      refine ⟨r,List.mem_filter.mpr ⟨List.mem_range.mpr (hhi r List.mem_cons_self),decide_eq_true (hlo r List.mem_cons_self)⟩,?_⟩
      exact List.mem_map.mpr ⟨R,ih r (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp hs).1 (fun x hx=>hhi x (List.mem_cons_of_mem _ hx)),rfl⟩
  exact @lowGen_complete

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_lowPairCert_sound :
  let lowPairEdge (L:List Nat) (e:Bool) (i j:Fin 10):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<8 then if b<8 then false else (L[a]?.getD 0).testBit (b-8)
    else decide (a≠b) && e
  let lowPairMap (c:Nat) (i:Fin 10):Fin 10:=Fin.ofNat 10 (c/10^i.val)
  let lowPairCert (a:(List Nat×Bool)×Nat):Bool:=decide
      (Function.Injective (lowPairMap a.2) ∧ ∀ i j:Fin 10,i<j→
        (72057645653176374:Nat).testBit (i.val*10+j.val)=false→lowPairEdge a.1.1 a.1.2 (lowPairMap a.2 i) (lowPairMap a.2 j)=false)
  ∀ (a:(List Nat×Bool)×Nat) (ha:lowPairCert a=true)
    (P:SimpleGraph (Fin 18)) (g:Fin 10↪Fin 18)
    (hg:∀ i j,lowPairEdge a.1.1 a.1.2 i j=true↔P.Adj (g i) (g j)), ∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j) := by
  intro lowPairEdge lowPairMap lowPairCert
  have lowPairCert_sound (a:(List Nat×Bool)×Nat) (ha:lowPairCert a=true)
      (P:SimpleGraph (Fin 18)) (g:Fin 10↪Fin 18)
      (hg:∀ i j,lowPairEdge a.1.1 a.1.2 i j=true↔P.Adj (g i) (g j)):
      ∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j):=by
    obtain ⟨hinj,h⟩:=of_decide_eq_true ha
    let f:Fin 10↪Fin 18:=⟨fun i=>g (lowPairMap a.2 i),fun i j he=>hinj (g.injective he)⟩
    refine ⟨f,?_⟩
    intro i j hij hb ha
    have hh:lowPairEdge a.1.1 a.1.2 (lowPairMap a.2 i) (lowPairMap a.2 j)=true:=(hg _ _).mpr ha
    rw [h i j hij hb] at hh
    contradiction
  exact @lowPairCert_sound

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_lowPairTableKeys :
  let rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length
  let lowGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 4).filter fun r=>decide (lo≤r)).flatMap fun r=>(rec r).map (r::·))
  let lowPairEligible (a:List Nat×Bool):Bool:=decide
      (1≤rowCount a.1 0 ∧ rowCount a.1 0≤3 ∧ 1≤rowCount a.1 1 ∧ rowCount a.1 1≤3 ∧
        (a.2=true→3∉a.1) ∧ ¬(rowCount a.1 0=3 ∧ rowCount a.1 1=3 ∧ 3∉a.1))
  let lowPairModels :List (List Nat×Bool):=
    ((lowGen 8 0).flatMap fun L=>[ (L,false),(L,true) ]).filter lowPairEligible
  let lowPairTable:List ((List Nat×Bool)×Nat):=[(([0,0,0,0,0,0,0,3],false),4365210987),(([0,0,0,0,0,0,1,2],false),3254109876),(([0,0,0,0,0,0,1,2],true),3254107698),(([0,0,0,0,0,0,1,3],false),3254190687),(([0,0,0,0,0,0,2,3],false),3254180697),(([0,0,0,0,0,0,3,3],false),3254107986),(([0,0,0,0,0,1,1,2],false),2143097658),(([0,0,0,0,0,1,1,2],true),2143067598),(([0,0,0,0,0,1,1,3],false),2143069578),(([0,0,0,0,0,1,2,2],false),2143078659),(([0,0,0,0,0,1,2,2],true),2143760589),(([0,0,0,0,0,1,2,3],false),2146305987),(([0,0,0,0,0,1,3,3],false),2143059768),(([0,0,0,0,0,2,2,3],false),2143068579),(([0,0,0,0,0,2,3,3],false),2143058769),(([0,0,0,0,0,3,3,3],false),2143079658),(([0,0,0,0,1,1,1,2],false),1032967548),(([0,0,0,0,1,1,1,2],true),1032657498),(([0,0,0,0,1,1,2,2],false),1073256498),(([0,0,0,0,1,1,2,2],true),1073256498),(([0,0,0,0,1,1,2,3],false),1032546978),(([0,0,0,0,1,2,2,2],false),1032768549),(([0,0,0,0,1,2,2,2],true),1032764589),(([0,0,0,0,1,2,2,3],false),1032654879),(([0,0,0,0,1,2,3,3],false),1032549768),(([0,0,0,1,1,1,2,2],false),1072546398),(([0,0,0,1,1,1,2,2],true),1072546398),(([0,0,0,1,1,2,2,2],false),1042763589),(([0,0,0,1,1,2,2,2],true),1042763589),(([0,0,0,1,1,2,2,3],false),1062435798)]
  lowPairTable.map Prod.fst=lowPairModels := by
  intro rowCount lowGen lowPairEligible lowPairModels lowPairTable
  have lowPairTableKeys:lowPairTable.map Prod.fst=lowPairModels:=by decide
  exact @lowPairTableKeys

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_lowPairTableOK :
  let lowPairEdge (L:List Nat) (e:Bool) (i j:Fin 10):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<8 then if b<8 then false else (L[a]?.getD 0).testBit (b-8)
    else decide (a≠b) && e
  let lowPairMap (c:Nat) (i:Fin 10):Fin 10:=Fin.ofNat 10 (c/10^i.val)
  let lowPairCert (a:(List Nat×Bool)×Nat):Bool:=decide
      (Function.Injective (lowPairMap a.2) ∧ ∀ i j:Fin 10,i<j→
        (72057645653176374:Nat).testBit (i.val*10+j.val)=false→lowPairEdge a.1.1 a.1.2 (lowPairMap a.2 i) (lowPairMap a.2 j)=false)
  let lowPairTable:List ((List Nat×Bool)×Nat):=[(([0,0,0,0,0,0,0,3],false),4365210987),(([0,0,0,0,0,0,1,2],false),3254109876),(([0,0,0,0,0,0,1,2],true),3254107698),(([0,0,0,0,0,0,1,3],false),3254190687),(([0,0,0,0,0,0,2,3],false),3254180697),(([0,0,0,0,0,0,3,3],false),3254107986),(([0,0,0,0,0,1,1,2],false),2143097658),(([0,0,0,0,0,1,1,2],true),2143067598),(([0,0,0,0,0,1,1,3],false),2143069578),(([0,0,0,0,0,1,2,2],false),2143078659),(([0,0,0,0,0,1,2,2],true),2143760589),(([0,0,0,0,0,1,2,3],false),2146305987),(([0,0,0,0,0,1,3,3],false),2143059768),(([0,0,0,0,0,2,2,3],false),2143068579),(([0,0,0,0,0,2,3,3],false),2143058769),(([0,0,0,0,0,3,3,3],false),2143079658),(([0,0,0,0,1,1,1,2],false),1032967548),(([0,0,0,0,1,1,1,2],true),1032657498),(([0,0,0,0,1,1,2,2],false),1073256498),(([0,0,0,0,1,1,2,2],true),1073256498),(([0,0,0,0,1,1,2,3],false),1032546978),(([0,0,0,0,1,2,2,2],false),1032768549),(([0,0,0,0,1,2,2,2],true),1032764589),(([0,0,0,0,1,2,2,3],false),1032654879),(([0,0,0,0,1,2,3,3],false),1032549768),(([0,0,0,1,1,1,2,2],false),1072546398),(([0,0,0,1,1,1,2,2],true),1072546398),(([0,0,0,1,1,2,2,2],false),1042763589),(([0,0,0,1,1,2,2,2],true),1042763589),(([0,0,0,1,1,2,2,3],false),1062435798)]
  lowPairTable.all lowPairCert=true := by
  intro lowPairEdge lowPairMap lowPairCert lowPairTable
  have lowPairTableOK:lowPairTable.all lowPairCert=true:=by decide
  exact @lowPairTableOK

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_lowPair_model_embed :
  let rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length
  let lowPairEligible (a:List Nat×Bool):Bool:=decide
      (1≤rowCount a.1 0 ∧ rowCount a.1 0≤3 ∧ 1≤rowCount a.1 1 ∧ rowCount a.1 1≤3 ∧
        (a.2=true→3∉a.1) ∧ ¬(rowCount a.1 0=3 ∧ rowCount a.1 1=3 ∧ 3∉a.1))
  let lowPairEdge (L:List Nat) (e:Bool) (i j:Fin 10):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<8 then if b<8 then false else (L[a]?.getD 0).testBit (b-8)
    else decide (a≠b) && e
  ∀ (L:List Nat) (e:Bool) (hlen:L.length=8) (hs:L.Pairwise (·≤·))
    (hhi:∀ x∈L,x<4) (hvalid:lowPairEligible (L,e)=true)
    (P:SimpleGraph (Fin 18)) (g:Fin 10↪Fin 18)
    (hg:∀ i j,lowPairEdge L e i j=true↔P.Adj (g i) (g j)), ∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j) := by
  intro rowCount lowPairEligible lowPairEdge
  let lowGen : Nat→Nat→List (List Nat) :=
        Nat.rec (fun _=>[[]]) (fun _ rec lo=>((List.range 4).filter fun r=>decide (lo≤r)).flatMap fun r=>(rec r).map (r::·))
  let lowPairModels :List (List Nat×Bool):=
    ((lowGen 8 0).flatMap fun L=>[ (L,false),(L,true) ]).filter lowPairEligible
  let lowPairMap (c:Nat) (i:Fin 10):Fin 10:=Fin.ofNat 10 (c/10^i.val)
  let lowPairCert (a:(List Nat×Bool)×Nat):Bool:=decide
      (Function.Injective (lowPairMap a.2) ∧ ∀ i j:Fin 10,i<j→
        (72057645653176374:Nat).testBit (i.val*10+j.val)=false→lowPairEdge a.1.1 a.1.2 (lowPairMap a.2 i) (lowPairMap a.2 j)=false)
  let lowPairTable:List ((List Nat×Bool)×Nat):=[(([0,0,0,0,0,0,0,3],false),4365210987),(([0,0,0,0,0,0,1,2],false),3254109876),(([0,0,0,0,0,0,1,2],true),3254107698),(([0,0,0,0,0,0,1,3],false),3254190687),(([0,0,0,0,0,0,2,3],false),3254180697),(([0,0,0,0,0,0,3,3],false),3254107986),(([0,0,0,0,0,1,1,2],false),2143097658),(([0,0,0,0,0,1,1,2],true),2143067598),(([0,0,0,0,0,1,1,3],false),2143069578),(([0,0,0,0,0,1,2,2],false),2143078659),(([0,0,0,0,0,1,2,2],true),2143760589),(([0,0,0,0,0,1,2,3],false),2146305987),(([0,0,0,0,0,1,3,3],false),2143059768),(([0,0,0,0,0,2,2,3],false),2143068579),(([0,0,0,0,0,2,3,3],false),2143058769),(([0,0,0,0,0,3,3,3],false),2143079658),(([0,0,0,0,1,1,1,2],false),1032967548),(([0,0,0,0,1,1,1,2],true),1032657498),(([0,0,0,0,1,1,2,2],false),1073256498),(([0,0,0,0,1,1,2,2],true),1073256498),(([0,0,0,0,1,1,2,3],false),1032546978),(([0,0,0,0,1,2,2,2],false),1032768549),(([0,0,0,0,1,2,2,2],true),1032764589),(([0,0,0,0,1,2,2,3],false),1032654879),(([0,0,0,0,1,2,3,3],false),1032549768),(([0,0,0,1,1,1,2,2],false),1072546398),(([0,0,0,1,1,1,2,2],true),1072546398),(([0,0,0,1,1,2,2,2],false),1042763589),(([0,0,0,1,1,2,2,2],true),1042763589),(([0,0,0,1,1,2,2,3],false),1062435798)]
  have lowGen_complete : ∀ (L:List Nat) (lo:Nat) (hs:L.Pairwise (·≤·))
      (hlo:∀ r∈L,lo≤r) (hhi:∀ r∈L,r<4), L∈lowGen L.length lo := @packed_lowGen_complete
  have lowPairCert_sound : ∀ (a:(List Nat×Bool)×Nat) (ha:lowPairCert a=true)
      (P:SimpleGraph (Fin 18)) (g:Fin 10↪Fin 18)
      (hg:∀ i j,lowPairEdge a.1.1 a.1.2 i j=true↔P.Adj (g i) (g j)), ∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j) := @packed_lowPairCert_sound
  have lowPairTableKeys : lowPairTable.map Prod.fst=lowPairModels := @packed_lowPairTableKeys
  have lowPairTableOK : lowPairTable.all lowPairCert=true := @packed_lowPairTableOK
  have lowPair_model_embed (L:List Nat) (e:Bool) (hlen:L.length=8) (hs:L.Pairwise (·≤·))
      (hhi:∀ x∈L,x<4) (hvalid:lowPairEligible (L,e)=true)
      (P:SimpleGraph (Fin 18)) (g:Fin 10↪Fin 18)
      (hg:∀ i j,lowPairEdge L e i j=true↔P.Adj (g i) (g j)):
      ∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j):=by
    have hL:=lowGen_complete L 0 hs (fun _ _=>Nat.zero_le _) hhi
    rw [hlen] at hL
    have hmem:(L,e)∈lowPairModels:=by
      apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨L,hL,?_⟩,hvalid⟩
      cases e <;> simp
    rw [←lowPairTableKeys] at hmem
    obtain ⟨⟨⟨L',e'⟩,c⟩,hm,he⟩:=List.mem_map.mp hmem
    change (L',e')=(L,e) at he
    rw [Prod.mk.injEq] at he
    obtain ⟨hL',he'⟩:=he
    subst L'
    subst e'
    exact lowPairCert_sound ((L,e),c) (List.all_eq_true.mp lowPairTableOK _ hm) P g hg
  exact @lowPair_model_embed

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_encode2_spec :
  let encode2 (p:Fin 2→Bool):Fin 4:=Fin.ofNat 4 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0))
  ∀ (p:Fin 2→Bool) (i:Fin 2), (encode2 p).val.testBit i.val=p i := by
  intro encode2
  have encode2_spec (p:Fin 2→Bool) (i:Fin 2):(encode2 p).val.testBit i.val=p i:=by decide +revert
  exact @encode2_spec

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_encode2_both :
  let encode2 (p:Fin 2→Bool):Fin 4:=Fin.ofNat 4 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0))
  ∀ (p:Fin 2→Bool), (encode2 p).val=3↔p 0=true ∧ p 1=true := by
  intro encode2
  have encode2_both (p:Fin 2→Bool):(encode2 p).val=3↔p 0=true ∧ p 1=true:=by decide +revert
  exact @encode2_both

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_low_pair_structure :
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (u v:Fin 18) (hu:u∉S) (hv:v∉S) (hne:u≠v)
    (hlo:1≤(S.filter (P.Adj u)).card ∧ (S.filter (P.Adj u)).card≤3)
    (hlo':1≤(S.filter (P.Adj v)).card ∧ (S.filter (P.Adj v)).card≤3), (S.filter (P.Adj u)).card=3 ∧ (S.filter (P.Adj v)).card=3 ∧
      Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := by
  let rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length
  let lowPairEligible (a:List Nat×Bool):Bool:=decide
      (1≤rowCount a.1 0 ∧ rowCount a.1 0≤3 ∧ 1≤rowCount a.1 1 ∧ rowCount a.1 1≤3 ∧
        (a.2=true→3∉a.1) ∧ ¬(rowCount a.1 0=3 ∧ rowCount a.1 1=3 ∧ 3∉a.1))
  let lowPairEdge (L:List Nat) (e:Bool) (i j:Fin 10):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<8 then if b<8 then false else (L[a]?.getD 0).testBit (b-8)
    else decide (a≠b) && e
  let encode2 (p:Fin 2→Bool):Fin 4:=Fin.ofNat 4 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0))
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have lowPair_model_embed : ∀ (L:List Nat) (e:Bool) (hlen:L.length=8) (hs:L.Pairwise (·≤·))
      (hhi:∀ x∈L,x<4) (hvalid:lowPairEligible (L,e)=true)
      (P:SimpleGraph (Fin 18)) (g:Fin 10↪Fin 18)
      (hg:∀ i j,lowPairEdge L e i j=true↔P.Adj (g i) (g j)), ∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j) := @packed_lowPair_model_embed
  have encode2_spec : ∀ (p:Fin 2→Bool) (i:Fin 2), (encode2 p).val.testBit i.val=p i := @packed_encode2_spec
  have encode2_both : ∀ (p:Fin 2→Bool), (encode2 p).val=3↔p 0=true ∧ p 1=true := @packed_encode2_both
  have low_pair_structure (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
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
    have hbit (z:Fin 18) (k:Fin 2):(code z).testBit k.val=decide (P.Adj (x k) z):=encode2_spec (fun k=>decide (P.Adj (x k) z)) k
    have hhi:∀ a∈L,a<4:=by
      intro a ha;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha
      exact (encode2 (fun k=>decide (P.Adj (x k) z))).isLt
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
          (encode2_both (fun k=>decide (P.Adj (x k) z))).mp he
        exact ⟨z,(hs _).mp hz,of_decide_eq_true hb.1,of_decide_eq_true hb.2⟩
      · rintro ⟨z,hz,huz,hvz⟩
        exact List.mem_map.mpr ⟨z,(hs _).mpr hz,(encode2_both (fun k=>decide (P.Adj (x k) z))).mpr ⟨decide_eq_true huz,decide_eq_true hvz⟩⟩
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
      · have he:lowPairEdge L edge i j=lowPairEdge L edge j i:=by simp only [lowPairEdge,min_comm,max_comm]
        rw [he,hAdjOrd j i h,P.adj_comm]
    exact hn (lowPair_model_embed L edge hlen hsort hhi hvalid P ⟨g,gi⟩ hg)
  exact @low_pair_structure

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_support_positive :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
    (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u:Fin 18) (hu:u∉S), 1≤(supp P S u).card := by
  intro supp
  have support_positive (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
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
  exact @support_positive

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_adjacent_support_sum :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (S:Finset (Fin 18)) (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v), (supp P S u).card+(supp P S v).card≤8 := by
  intro supp
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have adjacent_support_sum (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v):
      (supp P S u).card+(supp P S v).card≤8:=by
    classical
    have H:=card_le_card (union_subset (filter_subset (P.Adj u) S) (filter_subset (P.Adj v) S))
    rw [card_union_of_disjoint (exterior_disjoint P ht S ha),hS] at H
    exact H
  exact @adjacent_support_sum

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_two_low_neighbors_impossible :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u:Fin 18) (hu4:4≤(supp P S u).card) (v w:Fin 18)
    (hv:v∉S) (hw:w∉S) (hv3:(supp P S v).card≤3) (hw3:(supp P S w).card≤3)
    (huv:P.Adj u v) (huw:P.Adj u w), v=w := by
  intro supp
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have low_pair_structure : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (u v:Fin 18) (hu:u∉S) (hv:v∉S) (hne:u≠v)
      (hlo:1≤(S.filter (P.Adj u)).card ∧ (S.filter (P.Adj u)).card≤3)
      (hlo':1≤(S.filter (P.Adj v)).card ∧ (S.filter (P.Adj v)).card≤3), (S.filter (P.Adj u)).card=3 ∧ (S.filter (P.Adj v)).card=3 ∧
        Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_low_pair_structure
  have support_positive : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S), 1≤(supp P S u).card := @packed_support_positive
  have two_low_neighbors_impossible (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu4:4≤(supp P S u).card) (v w:Fin 18)
      (hv:v∉S) (hw:w∉S) (hv3:(supp P S v).card≤3) (hw3:(supp P S w).card≤3)
      (huv:P.Adj u v) (huw:P.Adj u w):v=w:=by
    classical
    by_contra hne
    obtain ⟨hv3',hw3',hd⟩:=low_pair_structure P ht hn S hS hI v w hv hw hne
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
  exact @two_low_neighbors_impossible

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_missing_has_outside :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (u:Fin 18) (hu:u∉S) (s:Fin 18) (hs:s∈S) (hna:¬P.Adj u s), ∃ v∉S,P.Adj u v ∧ P.Adj v s := by
  have maximal_common : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y), ∃ z,P.Adj x z ∧ P.Adj y z := @packed_maximal_common
  have missing_has_outside (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (u:Fin 18) (hu:u∉S) (s:Fin 18) (hs:s∈S) (hna:¬P.Adj u s):
      ∃ v∉S,P.Adj u v ∧ P.Adj v s:=by
    have hne:u≠s:=fun he=>hu (by simpa [he] using hs)
    obtain ⟨v,hv,hs'⟩:=maximal_common P hm hne hna
    exact ⟨v,fun hvS=>hI hs hvS hs'.ne hs',hv,hs'.symm⟩
  exact @missing_has_outside

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_balanced_partner :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u:Fin 18) (hu:u∉S) (hu4:(supp P S u).card=4), ∃! v,v∉S ∧ (supp P S v).card=4 ∧ P.Adj u v := by
  intro supp
  have pair_embed : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18))) (u v:Fin 18)
      (hu:u∉S) (hv:v∉S) (hne:u≠v) (hnuv:¬P.Adj u v)
      (hlo:(S.filter (fun x=>P.Adj u x∨P.Adj v x)).card≤4), ∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j) := @packed_pair_embed
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have matching_supports : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v)
      (hu:(S.filter (P.Adj u)).card=4) (hv:(S.filter (P.Adj v)).card=4), S.filter (P.Adj v)=S\S.filter (P.Adj u) := @packed_matching_supports
  have adjacent_support_sum : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v), (supp P S u).card+(supp P S v).card≤8 := @packed_adjacent_support_sum
  have two_low_neighbors_impossible : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu4:4≤(supp P S u).card) (v w:Fin 18)
      (hv:v∉S) (hw:w∉S) (hv3:(supp P S v).card≤3) (hw3:(supp P S w).card≤3)
      (huv:P.Adj u v) (huw:P.Adj u w), v=w := @packed_two_low_neighbors_impossible
  have missing_has_outside : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (u:Fin 18) (hu:u∉S) (s:Fin 18) (hs:s∈S) (hna:¬P.Adj u s), ∃ v∉S,P.Adj u v ∧ P.Adj v s := @packed_missing_has_outside
  have balanced_partner (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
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
      have he:=two_low_neighbors_impossible P hm.1 hn S hS hI hα u (by omega) v w hv hw hv3 hw3 huv huw
      subst w
      exact hnt (mem_union_right _ (mem_filter.mpr ⟨ht,hwt⟩))
    obtain ⟨v,hv,hv4,huv⟩:=hex
    refine ⟨v,⟨hv,hv4,huv⟩,?_⟩
    intro w ⟨hw,hw4,huw⟩
    by_contra hne
    have hna:¬P.Adj w v:=fun ha=>(P.isIndepSet_neighborSet_of_triangleFree hm.1 u) huw huv hne ha
    apply hn
    apply pair_embed P S hS hI w v hw hv hne hna
    change (S.filter (fun x=>P.Adj w x∨P.Adj v x)).card≤4
    have hF:S.filter (fun x=>P.Adj w x∨P.Adj v x)=supp P S w∪supp P S v:=by ext x;simp [supp,and_or_left]
    rw [hF]
    have hwc:supp P S w=S\supp P S u:=matching_supports P hm.1 S hS huw hu4 hw4
    have hvc:supp P S v=S\supp P S u:=matching_supports P hm.1 S hS huv hu4 hv4
    rw [hwc,hvc,union_idempotent]
    change (S\S.filter (P.Adj u)).card≤4
    rw [card_sdiff_of_subset (filter_subset _ _),hS]
    exact Nat.sub_le_sub_left (show 4≤(S.filter (P.Adj u)).card by exact le_of_eq hu4.symm) 8
  exact @balanced_partner

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_high_unique_low :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u:Fin 18) (hu:u∉S) (hu5:5≤(supp P S u).card) (hu7:(supp P S u).card≤7), ∃ v, v∉S ∧ (supp P S v).card≤3 ∧ P.Adj u v ∧
      (∀ w∉S,P.Adj u w→w=v) ∧ supp P S v=S\supp P S u := by
  intro supp
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have adjacent_support_sum : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v), (supp P S u).card+(supp P S v).card≤8 := @packed_adjacent_support_sum
  have two_low_neighbors_impossible : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu4:4≤(supp P S u).card) (v w:Fin 18)
      (hv:v∉S) (hw:w∉S) (hv3:(supp P S v).card≤3) (hw3:(supp P S w).card≤3)
      (huv:P.Adj u v) (huw:P.Adj u w), v=w := @packed_two_low_neighbors_impossible
  have missing_has_outside : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (u:Fin 18) (hu:u∉S) (s:Fin 18) (hs:s∈S) (hna:¬P.Adj u s), ∃ v∉S,P.Adj u v ∧ P.Adj v s := @packed_missing_has_outside
  have high_unique_low (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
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
      exact two_low_neighbors_impossible P hm.1 hn S hS hI hα u (by omega) w v hw hv hw3 hv3 huw huv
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
  exact @high_unique_low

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
theorem packed_category_partition :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), lows P S∪balSet P S∪highSet P S∪fullSet P S=extSet S := by
  intro supp lows extSet balSet highSet fullSet
  have category_partition (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8):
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
  exact @category_partition

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_category_disjoint :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)), Disjoint (lows P S) (balSet P S) ∧
    Disjoint (lows P S∪balSet P S) (highSet P S) ∧
    Disjoint (lows P S∪balSet P S∪highSet P S) (fullSet P S) := by
  intro supp lows extSet balSet highSet fullSet
  have category_disjoint (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):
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
  exact @category_disjoint

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_category_card :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), (lows P S).card+(balSet P S).card+(highSet P S).card+(fullSet P S).card=10 := by
  intro supp lows extSet balSet highSet fullSet
  have category_partition : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), lows P S∪balSet P S∪highSet P S∪fullSet P S=extSet S := @packed_category_partition
  have category_disjoint : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)), Disjoint (lows P S) (balSet P S) ∧
      Disjoint (lows P S∪balSet P S) (highSet P S) ∧
      Disjoint (lows P S∪balSet P S∪highSet P S) (fullSet P S) := @packed_category_disjoint
  have category_card (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8):
      (lows P S).card+(balSet P S).card+(highSet P S).card+(fullSet P S).card=10:=by
    obtain ⟨d1,d2,d3⟩:=category_disjoint P S
    have h: (extSet S).card=10:=by unfold extSet;rw [card_sdiff_of_subset (subset_univ _),hS];decide
    rw [←category_partition P S hS,card_union_of_disjoint d3,card_union_of_disjoint d2,card_union_of_disjoint d1] at h
    exact h
  exact @category_card

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_category_sum :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8) (f:Fin 18→Nat), (∑ u∈extSet S,f u)=(∑ u∈lows P S,f u)+(∑ u∈balSet P S,f u)+(∑ u∈highSet P S,f u)+(∑ u∈fullSet P S,f u) := by
  intro supp lows extSet balSet highSet fullSet
  have category_partition : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), lows P S∪balSet P S∪highSet P S∪fullSet P S=extSet S := @packed_category_partition
  have category_disjoint : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)), Disjoint (lows P S) (balSet P S) ∧
      Disjoint (lows P S∪balSet P S) (highSet P S) ∧
      Disjoint (lows P S∪balSet P S∪highSet P S) (fullSet P S) := @packed_category_disjoint
  have category_sum (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8) (f:Fin 18→Nat):
      (∑ u∈extSet S,f u)=(∑ u∈lows P S,f u)+(∑ u∈balSet P S,f u)+(∑ u∈highSet P S,f u)+(∑ u∈fullSet P S,f u):=by
    obtain ⟨d1,d2,d3⟩:=category_disjoint P S
    rw [←category_partition P S hS,Finset.sum_union d3,Finset.sum_union d2,Finset.sum_union d1]
  exact @category_sum

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_countAdj_category :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8) (u:Fin 18), countAdj P (extSet S) u=countAdj P (lows P S) u+countAdj P (balSet P S) u+countAdj P (highSet P S) u+countAdj P (fullSet P S) u := by
  intro supp lows extSet balSet highSet fullSet countAdj
  have category_partition : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), lows P S∪balSet P S∪highSet P S∪fullSet P S=extSet S := @packed_category_partition
  have category_disjoint : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)), Disjoint (lows P S) (balSet P S) ∧
      Disjoint (lows P S∪balSet P S) (highSet P S) ∧
      Disjoint (lows P S∪balSet P S∪highSet P S) (fullSet P S) := @packed_category_disjoint
  have countAdj_category (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8) (u:Fin 18):
      countAdj P (extSet S) u=countAdj P (lows P S) u+countAdj P (balSet P S) u+countAdj P (highSet P S) u+countAdj P (fullSet P S) u:=by
    classical
    unfold countAdj
    obtain ⟨d1,d2,d3⟩:=category_disjoint P S
    rw [←category_partition P S hS,filter_union,card_union_of_disjoint (d3.mono (filter_subset _ _) (filter_subset _ _)),
      filter_union,card_union_of_disjoint (d2.mono (filter_subset _ _) (filter_subset _ _)),
      filter_union,card_union_of_disjoint (d1.mono (filter_subset _ _) (filter_subset _ _))]
  exact @countAdj_category

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_degree_split :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18), P.degree u=(supp P S u).card+countAdj P (extSet S) u := by
  intro supp extSet countAdj
  have degree_split (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):
      P.degree u=(supp P S u).card+countAdj P (extSet S) u:=by
    classical
    have hD:Disjoint (supp P S u) ((extSet S).filter (P.Adj u)):=by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hx).1
    have H:P.neighborFinset u=supp P S u∪(extSet S).filter (P.Adj u):=by
      ext v
      simp [supp,extSet]
      tauto
    rw [←card_neighborFinset_eq_degree,H,card_union_of_disjoint hD]
  exact @degree_split

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_total_ext :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18))), 2*Nat.card P.edgeSet=2*(∑ u∈extSet S,(supp P S u).card)+(∑ u∈extSet S,countAdj P (extSet S) u) := by
  intro supp extSet countAdj
  have cross_degree_sum : ∀ (P:SimpleGraph (Fin 18)) [DecidableRel P.Adj] (S:Finset (Fin 18))
      (hI:P.IsIndepSet (S:Set (Fin 18))), (∑ u∈S,P.degree u)=∑ v∈(univ\S),(S.filter (P.Adj v)).card := @packed_cross_degree_sum
  have degree_split : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18), P.degree u=(supp P S u).card+countAdj P (extSet S) u := @packed_degree_split
  have total_ext (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18))):
      2*Nat.card P.edgeSet=2*(∑ u∈extSet S,(supp P S u).card)+(∑ u∈extSet S,countAdj P (extSet S) u):=by
    classical
    have hSsum:=cross_degree_sum P S hI
    have hsum:=P.sum_degrees_eq_twice_card_edges
    have hU:S∪extSet S=univ:=by ext u;simp [extSet]
    have hd:Disjoint S (extSet S):=Finset.disjoint_left.mpr fun i hi hj=>(mem_sdiff.mp hj).2 hi
    rw [←hU,Finset.sum_union hd,edgeFinset_card,←Nat.card_eq_fintype_card] at hsum
    have hh:(∑ u∈extSet S,P.degree u)=(∑ u∈extSet S,(supp P S u).card)+(∑ u∈extSet S,countAdj P (extSet S) u):=by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u hu=>degree_split P S u
    change (∑ u∈S,P.degree u)=∑ v∈extSet S,(supp P S v).card at hSsum
    rw [hSsum,hh] at hsum
    omega
  exact @total_ext

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_count_unique :
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  ∀ (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18)
    (h:∃! v,v∈A ∧ P.Adj u v), countAdj P A u=1 := by
  intro countAdj
  have count_unique (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18)
      (h:∃! v,v∈A ∧ P.Adj u v):countAdj P A u=1:=by
    classical
    obtain ⟨v,hv,hu⟩:=h
    have he:A.filter (P.Adj u)={v}:=by
      ext x
      rw [mem_filter,mem_singleton]
      exact ⟨hu x,fun h=>h.symm ▸ hv⟩
    unfold countAdj
    rw [he,card_singleton]
  exact @count_unique

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_count_none :
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  ∀ (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18)
    (h:∀ v∈A,¬P.Adj u v), countAdj P A u=0 := by
  intro countAdj
  have count_none (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18)
      (h:∀ v∈A,¬P.Adj u v):countAdj P A u=0:=by
    classical
    unfold countAdj
    apply card_eq_zero.mpr
    ext x
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun hx=>h x hx.1 hx.2
  exact @count_none

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_even_card_of_unique :
  ∀ (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18))
    (h:∀ u∈A,∃! v,v∈A ∧ P.Adj u v), Even A.card := by
  have even_card_of_unique (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18))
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
  exact @even_card_of_unique

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_low_budget :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), Even (balSet P S).card ∧
    2*Nat.card P.edgeSet=
      2*(∑ u∈lows P S,(supp P S u).card)+9*(balSet P S).card+
      (∑ u∈highSet P S,(2*(supp P S u).card+2))+16*(fullSet P S).card+
      2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u) := by
  intro supp lows extSet balSet highSet fullSet countAdj
  have support_positive : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S), 1≤(supp P S u).card := @packed_support_positive
  have adjacent_support_sum : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v), (supp P S u).card+(supp P S v).card≤8 := @packed_adjacent_support_sum
  have balanced_partner : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S) (hu4:(supp P S u).card=4), ∃! v,v∉S ∧ (supp P S v).card=4 ∧ P.Adj u v := @packed_balanced_partner
  have high_unique_low : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S) (hu5:5≤(supp P S u).card) (hu7:(supp P S u).card≤7), ∃ v, v∉S ∧ (supp P S v).card≤3 ∧ P.Adj u v ∧
        (∀ w∉S,P.Adj u w→w=v) ∧ supp P S v=S\supp P S u := @packed_high_unique_low
  have countAdj_cross : ∀ (P:SimpleGraph (Fin 18)) (A B:Finset (Fin 18)), (∑ u∈A,countAdj P B u)=∑ v∈B,countAdj P A v := @packed_countAdj_cross
  have category_sum : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8) (f:Fin 18→Nat), (∑ u∈extSet S,f u)=(∑ u∈lows P S,f u)+(∑ u∈balSet P S,f u)+(∑ u∈highSet P S,f u)+(∑ u∈fullSet P S,f u) := @packed_category_sum
  have countAdj_category : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8) (u:Fin 18), countAdj P (extSet S) u=countAdj P (lows P S) u+countAdj P (balSet P S) u+countAdj P (highSet P S) u+countAdj P (fullSet P S) u := @packed_countAdj_category
  have total_ext : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18))), 2*Nat.card P.edgeSet=2*(∑ u∈extSet S,(supp P S u).card)+(∑ u∈extSet S,countAdj P (extSet S) u) := @packed_total_ext
  have count_unique : ∀ (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18)
      (h:∃! v,v∈A ∧ P.Adj u v), countAdj P A u=1 := @packed_count_unique
  have count_none : ∀ (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18)
      (h:∀ v∈A,¬P.Adj u v), countAdj P A u=0 := @packed_count_none
  have even_card_of_unique : ∀ (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18))
      (h:∀ u∈A,∃! v,v∈A ∧ P.Adj u v), Even A.card := @packed_even_card_of_unique
  have low_budget (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8):
      Even (balSet P S).card ∧
      2*Nat.card P.edgeSet=
        2*(∑ u∈lows P S,(supp P S u).card)+9*(balSet P S).card+
        (∑ u∈highSet P S,(2*(supp P S u).card+2))+16*(fullSet P S).card+
        2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u):=by
    classical
    let L:=lows P S
    let B:=balSet P S
    let H:=highSet P S
    let F:=fullSet P S
    have hL (u:Fin 18) (hu:u∈L):u∉S ∧ (supp P S u).card≤3:=by
      exact ⟨(mem_sdiff.mp (mem_filter.mp hu).1).2,(mem_filter.mp hu).2⟩
    have hB (u:Fin 18) (hu:u∈B):u∉S ∧ (supp P S u).card=4:=by
      exact ⟨(mem_sdiff.mp (mem_filter.mp hu).1).2,(mem_filter.mp hu).2⟩
    have hH (u:Fin 18) (hu:u∈H):u∉S ∧ 5≤(supp P S u).card ∧ (supp P S u).card≤7:=by
      exact ⟨(mem_sdiff.mp (mem_filter.mp hu).1).2,(mem_filter.mp hu).2⟩
    have hF (u:Fin 18) (hu:u∈F):u∉S ∧ (supp P S u).card=8:=by
      exact ⟨(mem_sdiff.mp (mem_filter.mp hu).1).2,(mem_filter.mp hu).2⟩
    have bUnique (u:Fin 18) (hu:u∈B):∃! v,v∈B ∧ P.Adj u v:=by
      obtain ⟨v,⟨hv,hv4,ha⟩,huniq⟩:=balanced_partner P hm hn S hS hI hα u (hB u hu).1 (hB u hu).2
      refine ⟨v,⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,hv4⟩,ha⟩,?_⟩
      intro w hw
      exact huniq w ⟨(hB w hw.1).1,(hB w hw.1).2,hw.2⟩
    have bEven:=even_card_of_unique P B bUnique
    have fNo (u:Fin 18) (hu:u∈F) (v:Fin 18) (hv:v∉S):¬P.Adj u v:=by
      intro ha
      have hc:=adjacent_support_sum P hm.1 S hS ha
      have hp:=support_positive P S hS hI hα v hv
      have hu8:=(hF u hu).2
      omega
    have bDeg (u:Fin 18) (hu:u∈B):countAdj P (extSet S) u=1+countAdj P L u:=by
      have h1:=count_unique P B u (bUnique u hu)
      have h2:countAdj P H u=0:=count_none P H u (fun v hv ha=>by
        have h:=adjacent_support_sum P hm.1 S hS ha
        have h4:=(hB u hu).2
        have h5:=(hH v hv).2.1
        omega)
      have h3:countAdj P F u=0:=count_none P F u (fun v hv ha=>fNo v hv u (hB u hu).1 ha.symm)
      rw [countAdj_category P S hS]
      change _=1+countAdj P L u
      change countAdj P L u+countAdj P B u+countAdj P H u+countAdj P F u=_
      rw [h1,h2,h3];omega
    have hData (u:Fin 18) (hu:u∈H):∃ v,v∈L ∧ P.Adj u v ∧ (∀ w∉S,P.Adj u w→w=v):=by
      obtain ⟨v,hv,hv3,ha,huniq,_⟩:=high_unique_low P hm hn S hS hI hα u (hH u hu).1 (hH u hu).2.1 (hH u hu).2.2
      exact ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,hv3⟩,ha,huniq⟩
    have hLone (u:Fin 18) (hu:u∈H):countAdj P L u=1:=by
      obtain ⟨v,hv,ha,huniq⟩:=hData u hu
      exact count_unique P L u ⟨v,⟨hv,ha⟩,fun w hw=>huniq w (hL w hw.1).1 hw.2⟩
    have hDeg (u:Fin 18) (hu:u∈H):countAdj P (extSet S) u=1:=by
      obtain ⟨v,hv,ha,huniq⟩:=hData u hu
      exact count_unique P (extSet S) u ⟨v,⟨mem_sdiff.mpr ⟨mem_univ _,(hL v hv).1⟩,ha⟩,fun w hw=>huniq w (mem_sdiff.mp hw.1).2 hw.2⟩
    have fDeg (u:Fin 18) (hu:u∈F):countAdj P (extSet S) u=0:=count_none P (extSet S) u (fun v hv=>fNo u hu v (mem_sdiff.mp hv).2)
    have lDeg (u:Fin 18) (hu:u∈L):countAdj P (extSet S) u=countAdj P L u+countAdj P B u+countAdj P H u:=by
      have hz:countAdj P F u=0:=count_none P F u (fun v hv ha=>fNo v hv u (hL u hu).1 ha.symm)
      rw [countAdj_category P S hS]
      change countAdj P L u+countAdj P B u+countAdj P H u+countAdj P F u=_
      rw [hz,add_zero]
    have hCrossH:∑ u∈L,countAdj P H u=H.card:=by
      rw [countAdj_cross P L H]
      calc
        _=∑ u∈H,(1:Nat):=Finset.sum_congr rfl hLone
        _=_:=by simp
    have hCrossB:∑ u∈B,countAdj P L u=∑ u∈L,countAdj P B u:=countAdj_cross P B L
    have extSum:(∑ u∈extSet S,countAdj P (extSet S) u)=
        (∑ u∈L,countAdj P L u)+2*(∑ u∈L,countAdj P B u)+2*H.card+B.card:=by
      rw [category_sum P S hS]
      change (∑ u∈L,countAdj P (extSet S) u)+(∑ u∈B,countAdj P (extSet S) u)+(∑ u∈H,countAdj P (extSet S) u)+(∑ u∈F,countAdj P (extSet S) u)=_
      rw [show (∑ u∈L,countAdj P (extSet S) u)=∑ u∈L,(countAdj P L u+countAdj P B u+countAdj P H u) from Finset.sum_congr rfl lDeg,
        show (∑ u∈B,countAdj P (extSet S) u)=∑ u∈B,(1+countAdj P L u) from Finset.sum_congr rfl bDeg,
        show (∑ u∈H,countAdj P (extSet S) u)=∑ u∈H,(1:Nat) from Finset.sum_congr rfl hDeg,
        show (∑ u∈F,countAdj P (extSet S) u)=∑ u∈F,(0:Nat) from Finset.sum_congr rfl fDeg]
      simp [Finset.sum_add_distrib,Finset.sum_const,Nat.mul_comm]
      rw [hCrossH,hCrossB]
      omega
    have suppSum:(∑ u∈extSet S,(supp P S u).card)=
      (∑ u∈L,(supp P S u).card)+4*B.card+(∑ u∈H,(supp P S u).card)+8*F.card:=by
      rw [category_sum P S hS]
      change (∑ u∈L,(supp P S u).card)+(∑ u∈B,(supp P S u).card)+(∑ u∈H,(supp P S u).card)+(∑ u∈F,(supp P S u).card)=_
      rw [show (∑ u∈B,(supp P S u).card)=∑ u∈B,(4:Nat) from Finset.sum_congr rfl (fun u hu=>(hB u hu).2),
        show (∑ u∈F,(supp P S u).card)=∑ u∈F,(8:Nat) from Finset.sum_congr rfl (fun u hu=>(hF u hu).2)]
      simp [Nat.mul_comm]
    have hh:(∑ u∈H,(2*(supp P S u).card+2))=2*(∑ u∈H,(supp P S u).card)+2*H.card:=by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const]
      simp [Nat.mul_comm]
    refine ⟨bEven,?_⟩
    change 2*Nat.card P.edgeSet=2*(∑ u∈L,(supp P S u).card)+9*B.card+(∑ u∈H,(2*(supp P S u).card+2))+16*F.card+2*(∑ u∈L,countAdj P B u)+(∑ u∈L,countAdj P L u)
    rw [total_ext P S hI,suppSum,extSum,hh]
    omega
  exact @low_budget

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_low_not_contained :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S), ¬supp P S u⊆supp P S v := by
  intro supp lows extSet balSet
  have pair_embed : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18))) (u v:Fin 18)
      (hu:u∉S) (hv:v∉S) (hne:u≠v) (hnuv:¬P.Adj u v)
      (hlo:(S.filter (fun x=>P.Adj u x∨P.Adj v x)).card≤4), ∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j) := @packed_pair_embed
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have support_positive : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S), 1≤(supp P S u).card := @packed_support_positive
  have low_not_contained (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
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
    apply pair_embed P S hS hI u v huS hvS hne hna
    have hF:S.filter (fun x=>P.Adj u x∨P.Adj v x)=supp P S u∪supp P S v:=by ext x;simp [supp,and_or_left]
    rw [hF,union_eq_right.mpr hsub,hv4]
  exact @low_not_contained

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_low_bal_nonadj :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S), ¬P.Adj u v := by
  intro supp lows extSet balSet
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have matching_supports : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v)
      (hu:(S.filter (P.Adj u)).card=4) (hv:(S.filter (P.Adj v)).card=4), S.filter (P.Adj v)=S\S.filter (P.Adj u) := @packed_matching_supports
  have balanced_partner : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S) (hu4:(supp P S u).card=4), ∃! v,v∉S ∧ (supp P S v).card=4 ∧ P.Adj u v := @packed_balanced_partner
  have low_not_contained : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S), ¬supp P S u⊆supp P S v := @packed_low_not_contained
  have low_bal_nonadj (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S):¬P.Adj u v:=by
    classical
    have hvS:v∉S:=(mem_sdiff.mp (mem_filter.mp hv).1).2
    have hv4:(supp P S v).card=4:=(mem_filter.mp hv).2
    obtain ⟨w,⟨hwS,hw4,hvw⟩,_⟩:=balanced_partner P hm hn S hS hI hα v hvS hv4
    have hwB:w∈balSet P S:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hwS⟩,hw4⟩
    have he:supp P S w=S\supp P S v:=matching_supports P hm.1 S hS hvw hv4 hw4
    intro ha
    apply low_not_contained P hm.1 hn S hS hI hα u w hu hwB
    rw [he]
    intro z hz
    exact mem_sdiff.mpr ⟨(mem_filter.mp hz).1,fun hv=>Finset.disjoint_left.mp (exterior_disjoint P hm.1 S ha) hz hv⟩
  exact @low_bal_nonadj

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_low_bal_zero :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), (∑ u∈lows P S,countAdj P (balSet P S) u)=0 := by
  intro supp lows extSet balSet countAdj
  have count_none : ∀ (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18)
      (h:∀ v∈A,¬P.Adj u v), countAdj P A u=0 := @packed_count_none
  have low_bal_nonadj : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S), ¬P.Adj u v := @packed_low_bal_nonadj
  have low_bal_zero (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8):
      (∑ u∈lows P S,countAdj P (balSet P S) u)=0:=by
    classical
    apply Finset.sum_eq_zero
    intro u hu
    exact count_none P (balSet P S) u (fun v hv=>low_bal_nonadj P hm hn S hS hI hα u v hu hv)
  exact @low_bal_zero

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_low_card :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), (lows P S).card≤2 := by
  intro supp lows
  have low_pair_structure : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (u v:Fin 18) (hu:u∉S) (hv:v∉S) (hne:u≠v)
      (hlo:1≤(S.filter (P.Adj u)).card ∧ (S.filter (P.Adj u)).card≤3)
      (hlo':1≤(S.filter (P.Adj v)).card ∧ (S.filter (P.Adj v)).card≤3), (S.filter (P.Adj u)).card=3 ∧ (S.filter (P.Adj v)).card=3 ∧
        Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_low_pair_structure
  have support_positive : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S), 1≤(supp P S u).card := @packed_support_positive
  have dense_low_card (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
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
      exact low_pair_structure P hm.1 hn S hS hI (u i) (u j) (hlo i).1 (hlo j).1
        (fun he=>hne (e.injective (Subtype.ext he))) (hlo i).2 (hlo j).2
    obtain ⟨h0,h1,d01⟩:=hpair 0 1 (by decide)
    obtain ⟨_,h2,d02⟩:=hpair 0 2 (by decide)
    obtain ⟨_,_,d12⟩:=hpair 1 2 (by decide)
    have hD:Disjoint (supp P S (u 0)∪supp P S (u 1)) (supp P S (u 2)):=disjoint_union_left.mpr ⟨d02,d12⟩
    have H:=card_le_card (union_subset (union_subset (filter_subset (P.Adj (u 0)) S) (filter_subset (P.Adj (u 1)) S)) (filter_subset (P.Adj (u 2)) S))
    change (supp P S (u 0)∪supp P S (u 1)∪supp P S (u 2)).card≤S.card at H
    rw [card_union_of_disjoint hD,card_union_of_disjoint d01,h0,h1,h2,hS] at H
    omega
  exact @dense_low_card

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_full_no :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (ha:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    {u v:Fin 18} (hu:u∈fullSet P S) (hv:v∉S), ¬P.Adj u v := by
  intro supp extSet fullSet
  have support_positive : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S), 1≤(supp P S u).card := @packed_support_positive
  have adjacent_support_sum : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v), (supp P S u).card+(supp P S v).card≤8 := @packed_adjacent_support_sum
  have dense_full_no (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (ha:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      {u v:Fin 18} (hu:u∈fullSet P S) (hv:v∉S):¬P.Adj u v:=by
    intro h
    have H:=adjacent_support_sum P ht S hS h
    have hp:=support_positive P S hS hI ha v hv
    have h8:(supp P S u).card=8:=(mem_filter.mp hu).2
    omega
  exact @dense_full_no

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_low_high :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u:Fin 18) (hu:u∈lows P S), ∃ v∈highSet P S,P.Adj u v := by
  intro supp lows extSet highSet
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  have missing_has_outside : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (u:Fin 18) (hu:u∉S) (s:Fin 18) (hs:s∈S) (hna:¬P.Adj u s), ∃ v∉S,P.Adj u v ∧ P.Adj v s := @packed_missing_has_outside
  have category_partition : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), lows P S∪balSet P S∪highSet P S∪fullSet P S=extSet S := @packed_category_partition
  have low_bal_nonadj : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S), ¬P.Adj u v := @packed_low_bal_nonadj
  have dense_low_card : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), (lows P S).card≤2 := @packed_dense_low_card
  have dense_full_no : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (ha:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      {u v:Fin 18} (hu:u∈fullSet P S) (hv:v∉S), ¬P.Adj u v := @packed_dense_full_no
  have dense_low_high (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∈lows P S):∃ v∈highSet P S,P.Adj u v:=by
    classical
    let L:=lows P S
    have hL:=dense_low_card P hm hn S hS hI hα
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
        · exact (low_bal_nonadj P hm hn S hS hI hα u v hu h huv).elim
      · exact ⟨v,h,huv⟩
    · exact (dense_full_no P hm.1 S hS hI hα h huS huv.symm).elim
  exact @dense_low_high

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_matching_index :
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (T S:Finset (Fin 18)) (k:Nat) (hT:T.card=2*k) (s₀:Fin 18) (hs₀:s₀∈S)
    (hmatch:∀ u∈T,∃! v,v∈T ∧ P.Adj u v)
    (hc:∀ u v,u∈T→v∈T→P.Adj u v→S.filter (P.Adj v)=S\S.filter (P.Adj u)), ∃ e:(Fin k×Bool)↪Fin 18,
      (∀ i,e i∈T) ∧ (∀ x∈T,∃ i,e i=x) ∧
      (∀ i j,P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2) ∧
      (∀ i:Fin k,¬P.Adj s₀ (e (i,true))) := by
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have dense_matching_index (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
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
  exact @dense_matching_index

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_denseCertificate :
  let denseEdge (l b h0 h1 mode : Nat) (i j : Fin 10) : Bool :=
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
  let denseGate (l b h0 h1 F : Nat) : Prop :=
    l≤2 ∧ 2*b+l+h0+h1+F=10 ∧ 2≤b+l ∧
    (l=0 → h0=0 ∧ h1=0) ∧
    (l=1 → 0<h0 ∧ h1=0) ∧
    (l=2 → 0<h0 ∧ 0<h1) ∧
    (l<h0+h1 ∨ 0<F)
  let denseModeGate (l b h0 h1 F mode:Nat) : Prop :=
    mode≤l ∨ (mode=3 ∧ l=2 ∧ b=0 ∧ h0=3 ∧ h1=3 ∧ F=2)
  let denseMap (a:List Nat) (i:Fin 10):Fin 10:=⟨a[i.val]?.getD 0 % 10, Nat.mod_lt _ (by decide)⟩
  let denseOK (l b h0 h1 F mode:Nat) (a:List Nat):Prop :=
    denseModeGate l b h0 h1 F mode ∧ Function.Injective (denseMap a) ∧
    ∀ i j:Fin 10,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→
      denseEdge l b h0 h1 mode (denseMap a i) (denseMap a j)=false
  ∀ (l b h0 h1 F:Nat) (h:denseGate l b h0 h1 F), ∃ mode a,denseOK l b h0 h1 F mode a := by
  intro denseEdge denseGate denseModeGate denseMap denseOK
  have denseCertificate (l b h0 h1 F:Nat) (h:denseGate l b h0 h1 F) :
    ∃ mode a,denseOK l b h0 h1 F mode a:=by
    have denseCell0 : denseOK 0 2 0 0 6 0 [0, 1, 2, 3, 4, 5, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell1 : denseOK 0 3 0 0 4 0 [0, 1, 2, 3, 8, 4, 5, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell2 : denseOK 0 4 0 0 2 0 [0, 2, 1, 4, 5, 6, 7, 3, 8, 9] := by unfold denseOK denseModeGate; decide
    have denseCell3 : denseOK 1 1 1 0 6 0 [0, 1, 2, 3, 4, 5, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell4 : denseOK 1 1 2 0 5 0 [2, 0, 1, 5, 3, 4, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell5 : denseOK 1 1 3 0 4 0 [2, 0, 3, 1, 4, 5, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell6 : denseOK 1 1 4 0 3 0 [3, 2, 4, 5, 9, 0, 1, 6, 7, 8] := by unfold denseOK denseModeGate; decide
    have denseCell7 : denseOK 1 1 5 0 2 1 [2, 0, 1, 3, 8, 9, 6, 7, 4, 5] := by unfold denseOK denseModeGate; decide
    have denseCell8 : denseOK 1 1 6 0 1 1 [0, 2, 1, 9, 3, 4, 7, 8, 5, 6] := by unfold denseOK denseModeGate; decide
    have denseCell9 : denseOK 1 1 7 0 0 1 [0, 1, 2, 3, 4, 5, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell10 : denseOK 1 2 1 0 4 0 [0, 1, 2, 3, 8, 4, 5, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell11 : denseOK 1 2 2 0 3 0 [4, 0, 2, 1, 5, 6, 3, 9, 7, 8] := by unfold denseOK denseModeGate; decide
    have denseCell12 : denseOK 1 2 3 0 2 0 [0, 4, 5, 6, 1, 2, 3, 7, 8, 9] := by unfold denseOK denseModeGate; decide
    have denseCell13 : denseOK 1 2 4 0 1 1 [4, 0, 2, 1, 9, 7, 3, 8, 5, 6] := by unfold denseOK denseModeGate; decide
    have denseCell14 : denseOK 1 2 5 0 0 1 [0, 2, 4, 3, 1, 5, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell15 : denseOK 1 3 1 0 2 0 [0, 2, 1, 4, 5, 6, 7, 3, 8, 9] := by unfold denseOK denseModeGate; decide
    have denseCell16 : denseOK 1 3 2 0 1 1 [6, 0, 2, 5, 4, 9, 3, 1, 7, 8] := by unfold denseOK denseModeGate; decide
    have denseCell17 : denseOK 1 3 3 0 0 1 [6, 0, 2, 5, 4, 9, 3, 1, 7, 8] := by unfold denseOK denseModeGate; decide
    have denseCell18 : denseOK 2 0 1 1 6 0 [0, 1, 2, 3, 4, 5, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell19 : denseOK 2 0 1 2 5 0 [1, 0, 2, 5, 3, 4, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell20 : denseOK 2 0 2 1 5 0 [0, 1, 2, 4, 3, 5, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell21 : denseOK 2 0 1 3 4 0 [1, 0, 3, 2, 4, 5, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell22 : denseOK 2 0 2 2 4 0 [0, 1, 2, 4, 3, 8, 9, 5, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell23 : denseOK 2 0 3 1 4 0 [0, 1, 2, 5, 3, 4, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell24 : denseOK 2 0 1 4 3 2 [1, 2, 7, 0, 8, 9, 5, 6, 3, 4] := by unfold denseOK denseModeGate; decide
    have denseCell25 : denseOK 2 0 2 3 3 0 [1, 0, 4, 2, 5, 6, 9, 3, 7, 8] := by unfold denseOK denseModeGate; decide
    have denseCell26 : denseOK 2 0 3 2 3 0 [0, 1, 2, 5, 3, 4, 9, 6, 7, 8] := by unfold denseOK denseModeGate; decide
    have denseCell27 : denseOK 2 0 4 1 3 1 [0, 6, 7, 1, 8, 9, 4, 5, 2, 3] := by unfold denseOK denseModeGate; decide
    have denseCell28 : denseOK 2 0 1 5 2 2 [1, 2, 0, 3, 8, 9, 6, 7, 4, 5] := by unfold denseOK denseModeGate; decide
    have denseCell29 : denseOK 2 0 2 4 2 2 [1, 2, 3, 0, 8, 9, 6, 7, 4, 5] := by unfold denseOK denseModeGate; decide
    have denseCell30 : denseOK 2 0 3 3 2 3 [0, 8, 5, 7, 9, 6, 1, 4, 2, 3] := by unfold denseOK denseModeGate; decide
    have denseCell31 : denseOK 2 0 4 2 2 1 [0, 6, 7, 1, 8, 9, 4, 5, 2, 3] := by unfold denseOK denseModeGate; decide
    have denseCell32 : denseOK 2 0 5 1 2 1 [0, 7, 1, 2, 8, 9, 5, 6, 3, 4] := by unfold denseOK denseModeGate; decide
    have denseCell33 : denseOK 2 0 1 6 1 2 [1, 2, 0, 3, 9, 4, 7, 8, 5, 6] := by unfold denseOK denseModeGate; decide
    have denseCell34 : denseOK 2 0 2 5 1 2 [1, 2, 3, 0, 9, 4, 7, 8, 5, 6] := by unfold denseOK denseModeGate; decide
    have denseCell35 : denseOK 2 0 3 4 1 2 [1, 2, 3, 0, 4, 9, 7, 8, 5, 6] := by unfold denseOK denseModeGate; decide
    have denseCell36 : denseOK 2 0 4 3 1 1 [0, 6, 7, 1, 8, 9, 4, 5, 2, 3] := by unfold denseOK denseModeGate; decide
    have denseCell37 : denseOK 2 0 5 2 1 1 [0, 7, 8, 1, 9, 2, 5, 6, 3, 4] := by unfold denseOK denseModeGate; decide
    have denseCell38 : denseOK 2 0 6 1 1 1 [0, 8, 1, 2, 9, 3, 6, 7, 4, 5] := by unfold denseOK denseModeGate; decide
    have denseCell39 : denseOK 2 0 1 7 0 2 [2, 0, 1, 3, 4, 5, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell40 : denseOK 2 0 2 6 0 2 [0, 2, 3, 1, 4, 5, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell41 : denseOK 2 0 3 5 0 2 [0, 2, 3, 1, 4, 5, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell42 : denseOK 2 0 4 4 0 1 [0, 6, 7, 1, 8, 9, 4, 5, 2, 3] := by unfold denseOK denseModeGate; decide
    have denseCell43 : denseOK 2 0 5 3 0 1 [0, 7, 8, 1, 9, 2, 5, 6, 3, 4] := by unfold denseOK denseModeGate; decide
    have denseCell44 : denseOK 2 0 6 2 0 1 [0, 8, 9, 1, 2, 3, 6, 7, 4, 5] := by unfold denseOK denseModeGate; decide
    have denseCell45 : denseOK 2 0 7 1 0 1 [9, 0, 1, 2, 3, 4, 7, 8, 5, 6] := by unfold denseOK denseModeGate; decide
    have denseCell46 : denseOK 2 1 1 1 4 0 [2, 3, 0, 1, 4, 8, 9, 5, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell47 : denseOK 2 1 1 2 3 0 [3, 2, 0, 1, 5, 6, 9, 4, 7, 8] := by unfold denseOK denseModeGate; decide
    have denseCell48 : denseOK 2 1 2 1 3 0 [2, 3, 0, 1, 4, 5, 9, 6, 7, 8] := by unfold denseOK denseModeGate; decide
    have denseCell49 : denseOK 2 1 1 3 2 0 [2, 3, 5, 6, 4, 0, 1, 7, 8, 9] := by unfold denseOK denseModeGate; decide
    have denseCell50 : denseOK 2 1 2 2 2 0 [2, 3, 0, 6, 4, 5, 1, 7, 8, 9] := by unfold denseOK denseModeGate; decide
    have denseCell51 : denseOK 2 1 3 1 2 0 [3, 2, 4, 5, 7, 0, 1, 6, 8, 9] := by unfold denseOK denseModeGate; decide
    have denseCell52 : denseOK 2 1 1 4 1 2 [3, 0, 4, 1, 9, 7, 2, 8, 5, 6] := by unfold denseOK denseModeGate; decide
    have denseCell53 : denseOK 2 1 2 3 1 2 [3, 0, 4, 2, 5, 9, 8, 1, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell54 : denseOK 2 1 3 2 1 1 [2, 0, 7, 3, 8, 9, 6, 1, 4, 5] := by unfold denseOK denseModeGate; decide
    have denseCell55 : denseOK 2 1 4 1 1 1 [2, 0, 8, 1, 9, 6, 3, 7, 4, 5] := by unfold denseOK denseModeGate; decide
    have denseCell56 : denseOK 2 1 1 5 0 2 [0, 3, 4, 2, 1, 5, 8, 9, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell57 : denseOK 2 1 2 4 0 2 [3, 0, 4, 2, 5, 8, 9, 1, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell58 : denseOK 2 1 3 3 0 1 [2, 0, 7, 3, 8, 9, 6, 1, 4, 5] := by unfold denseOK denseModeGate; decide
    have denseCell59 : denseOK 2 1 4 2 0 1 [2, 0, 8, 3, 9, 6, 7, 1, 4, 5] := by unfold denseOK denseModeGate; decide
    have denseCell60 : denseOK 2 1 5 1 0 1 [0, 2, 9, 3, 1, 4, 7, 8, 5, 6] := by unfold denseOK denseModeGate; decide
    have denseCell61 : denseOK 2 2 1 1 2 0 [4, 5, 0, 1, 6, 2, 3, 7, 8, 9] := by unfold denseOK denseModeGate; decide
    have denseCell62 : denseOK 2 2 1 2 1 2 [5, 0, 2, 4, 6, 9, 3, 1, 7, 8] := by unfold denseOK denseModeGate; decide
    have denseCell63 : denseOK 2 2 2 1 1 1 [4, 0, 2, 5, 8, 9, 3, 1, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell64 : denseOK 2 2 1 3 0 2 [5, 0, 2, 4, 6, 9, 3, 1, 7, 8] := by unfold denseOK denseModeGate; decide
    have denseCell65 : denseOK 2 2 2 2 0 1 [4, 0, 2, 5, 8, 9, 3, 1, 6, 7] := by unfold denseOK denseModeGate; decide
    have denseCell66 : denseOK 2 2 3 1 0 1 [4, 0, 2, 5, 9, 8, 3, 1, 6, 7] := by unfold denseOK denseModeGate; decide
    unfold denseGate at h
    have hl:l=0∨l=1∨l=2:=by omega
    rcases hl with rfl|rfl|rfl
    · have hb:b=2∨b=3∨b=4:=by omega
      rcases hb with rfl|rfl|rfl
      · have hh0:h0=0:=by omega
        rcases hh0 with rfl
        · have hc:(h1=0 ∧ F=6):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell0⟩
      · have hh0:h0=0:=by omega
        rcases hh0 with rfl
        · have hc:(h1=0 ∧ F=4):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell1⟩
      · have hh0:h0=0:=by omega
        rcases hh0 with rfl
        · have hc:(h1=0 ∧ F=2):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell2⟩
    · have hb:b=1∨b=2∨b=3:=by omega
      rcases hb with rfl|rfl|rfl
      · have hh0:h0=1∨h0=2∨h0=3∨h0=4∨h0=5∨h0=6∨h0=7:=by omega
        rcases hh0 with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · have hc:(h1=0 ∧ F=6):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell3⟩
        · have hc:(h1=0 ∧ F=5):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell4⟩
        · have hc:(h1=0 ∧ F=4):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell5⟩
        · have hc:(h1=0 ∧ F=3):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell6⟩
        · have hc:(h1=0 ∧ F=2):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell7⟩
        · have hc:(h1=0 ∧ F=1):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell8⟩
        · have hc:(h1=0 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell9⟩
      · have hh0:h0=1∨h0=2∨h0=3∨h0=4∨h0=5:=by omega
        rcases hh0 with rfl|rfl|rfl|rfl|rfl
        · have hc:(h1=0 ∧ F=4):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell10⟩
        · have hc:(h1=0 ∧ F=3):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell11⟩
        · have hc:(h1=0 ∧ F=2):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell12⟩
        · have hc:(h1=0 ∧ F=1):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell13⟩
        · have hc:(h1=0 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell14⟩
      · have hh0:h0=1∨h0=2∨h0=3:=by omega
        rcases hh0 with rfl|rfl|rfl
        · have hc:(h1=0 ∧ F=2):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell15⟩
        · have hc:(h1=0 ∧ F=1):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell16⟩
        · have hc:(h1=0 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell17⟩
    · have hb:b=0∨b=1∨b=2:=by omega
      rcases hb with rfl|rfl|rfl
      · have hh0:h0=1∨h0=2∨h0=3∨h0=4∨h0=5∨h0=6∨h0=7:=by omega
        rcases hh0 with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · have hc:(h1=1 ∧ F=6)∨(h1=2 ∧ F=5)∨(h1=3 ∧ F=4)∨(h1=4 ∧ F=3)∨(h1=5 ∧ F=2)∨(h1=6 ∧ F=1)∨(h1=7 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell18⟩
          · exact ⟨_,_,denseCell19⟩
          · exact ⟨_,_,denseCell21⟩
          · exact ⟨_,_,denseCell24⟩
          · exact ⟨_,_,denseCell28⟩
          · exact ⟨_,_,denseCell33⟩
          · exact ⟨_,_,denseCell39⟩
        · have hc:(h1=1 ∧ F=5)∨(h1=2 ∧ F=4)∨(h1=3 ∧ F=3)∨(h1=4 ∧ F=2)∨(h1=5 ∧ F=1)∨(h1=6 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell20⟩
          · exact ⟨_,_,denseCell22⟩
          · exact ⟨_,_,denseCell25⟩
          · exact ⟨_,_,denseCell29⟩
          · exact ⟨_,_,denseCell34⟩
          · exact ⟨_,_,denseCell40⟩
        · have hc:(h1=1 ∧ F=4)∨(h1=2 ∧ F=3)∨(h1=3 ∧ F=2)∨(h1=4 ∧ F=1)∨(h1=5 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell23⟩
          · exact ⟨_,_,denseCell26⟩
          · exact ⟨_,_,denseCell30⟩
          · exact ⟨_,_,denseCell35⟩
          · exact ⟨_,_,denseCell41⟩
        · have hc:(h1=1 ∧ F=3)∨(h1=2 ∧ F=2)∨(h1=3 ∧ F=1)∨(h1=4 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell27⟩
          · exact ⟨_,_,denseCell31⟩
          · exact ⟨_,_,denseCell36⟩
          · exact ⟨_,_,denseCell42⟩
        · have hc:(h1=1 ∧ F=2)∨(h1=2 ∧ F=1)∨(h1=3 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell32⟩
          · exact ⟨_,_,denseCell37⟩
          · exact ⟨_,_,denseCell43⟩
        · have hc:(h1=1 ∧ F=1)∨(h1=2 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell38⟩
          · exact ⟨_,_,denseCell44⟩
        · have hc:(h1=1 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell45⟩
      · have hh0:h0=1∨h0=2∨h0=3∨h0=4∨h0=5:=by omega
        rcases hh0 with rfl|rfl|rfl|rfl|rfl
        · have hc:(h1=1 ∧ F=4)∨(h1=2 ∧ F=3)∨(h1=3 ∧ F=2)∨(h1=4 ∧ F=1)∨(h1=5 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell46⟩
          · exact ⟨_,_,denseCell47⟩
          · exact ⟨_,_,denseCell49⟩
          · exact ⟨_,_,denseCell52⟩
          · exact ⟨_,_,denseCell56⟩
        · have hc:(h1=1 ∧ F=3)∨(h1=2 ∧ F=2)∨(h1=3 ∧ F=1)∨(h1=4 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell48⟩
          · exact ⟨_,_,denseCell50⟩
          · exact ⟨_,_,denseCell53⟩
          · exact ⟨_,_,denseCell57⟩
        · have hc:(h1=1 ∧ F=2)∨(h1=2 ∧ F=1)∨(h1=3 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell51⟩
          · exact ⟨_,_,denseCell54⟩
          · exact ⟨_,_,denseCell58⟩
        · have hc:(h1=1 ∧ F=1)∨(h1=2 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell55⟩
          · exact ⟨_,_,denseCell59⟩
        · have hc:(h1=1 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell60⟩
      · have hh0:h0=1∨h0=2∨h0=3:=by omega
        rcases hh0 with rfl|rfl|rfl
        · have hc:(h1=1 ∧ F=2)∨(h1=2 ∧ F=1)∨(h1=3 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell61⟩
          · exact ⟨_,_,denseCell62⟩
          · exact ⟨_,_,denseCell64⟩
        · have hc:(h1=1 ∧ F=1)∨(h1=2 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell63⟩
          · exact ⟨_,_,denseCell65⟩
        · have hc:(h1=1 ∧ F=0):=by omega
          rcases hc with ⟨rfl,rfl⟩
          · exact ⟨_,_,denseCell66⟩
  exact @denseCertificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_partition :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (c:Fin (lows P S).card ≃ lows P S), ∃ H0 H1:Finset (Fin 18),
      Disjoint H0 H1 ∧ H0∪H1=highSet P S ∧
      (∀ k:Fin (lows P S).card,∀ v∈H0,P.Adj (c k).val v↔k.val=0) ∧
      (∀ k:Fin (lows P S).card,∀ v∈H1,P.Adj (c k).val v↔k.val=1) ∧
      ((lows P S).card=0→H0.card=0 ∧ H1.card=0) ∧
      ((lows P S).card=1→0<H0.card ∧ H1.card=0) ∧
      ((lows P S).card=2→0<H0.card ∧ 0<H1.card) := by
  intro supp lows extSet highSet
  have high_unique_low : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S) (hu5:5≤(supp P S u).card) (hu7:(supp P S u).card≤7), ∃ v, v∉S ∧ (supp P S v).card≤3 ∧ P.Adj u v ∧
        (∀ w∉S,P.Adj u w→w=v) ∧ supp P S v=S\supp P S u := @packed_high_unique_low
  have dense_low_card : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), (lows P S).card≤2 := @packed_dense_low_card
  have dense_low_high : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∈lows P S), ∃ v∈highSet P S,P.Adj u v := @packed_dense_low_high
  have dense_partition (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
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
    have hL:L.card≤2:=dense_low_card P hm hn S hS hI hα
    have hD (v:Fin 18) (hv:v∈H):∃! k:Fin L.card,P.Adj (c k).val v:=by
      have hvS:v∉S:=(mem_sdiff.mp (mem_filter.mp hv).1).2
      obtain ⟨u,huS,hu3,hvu,huniq,_⟩:=high_unique_low P hm hn S hS hI hα v hvS (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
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
    have hpos (k:Fin L.card):∃ v∈H,P.Adj (c k).val v:=dense_low_high P hm hn S hS hI hα _ (c k).property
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
  exact @dense_partition

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_balance_pairs :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (b:Nat) (hB:(balSet P S).card=2*b) (s:Fin 18) (hs:s∈S), ∃ e:(Fin b×Bool)↪Fin 18,(∀ i,e i∈balSet P S) ∧
      (∀ v∈balSet P S,∃ i,e i=v) ∧
      (∀ i j,P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2) ∧
      (∀ i:Fin b,¬P.Adj s (e (i,true))) := by
  intro supp extSet balSet
  have matching_supports : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v)
      (hu:(S.filter (P.Adj u)).card=4) (hv:(S.filter (P.Adj v)).card=4), S.filter (P.Adj v)=S\S.filter (P.Adj u) := @packed_matching_supports
  have balanced_partner : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S) (hu4:(supp P S u).card=4), ∃! v,v∉S ∧ (supp P S v).card=4 ∧ P.Adj u v := @packed_balanced_partner
  have dense_matching_index : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (T S:Finset (Fin 18)) (k:Nat) (hT:T.card=2*k) (s₀:Fin 18) (hs₀:s₀∈S)
      (hmatch:∀ u∈T,∃! v,v∈T ∧ P.Adj u v)
      (hc:∀ u v,u∈T→v∈T→P.Adj u v→S.filter (P.Adj v)=S\S.filter (P.Adj u)), ∃ e:(Fin k×Bool)↪Fin 18,
        (∀ i,e i∈T) ∧ (∀ x∈T,∃ i,e i=x) ∧
        (∀ i j,P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2) ∧
        (∀ i:Fin k,¬P.Adj s₀ (e (i,true))) := @packed_dense_matching_index
  have dense_balance_pairs (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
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
      obtain ⟨v,⟨hv,hv4,ha⟩,huniq⟩:=balanced_partner P hm hn S hS hI hα u
        (mem_sdiff.mp (mem_filter.mp hu).1).2 (mem_filter.mp hu).2
      refine ⟨v,⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,hv4⟩,ha⟩,?_⟩
      intro w hw
      exact huniq w ⟨(mem_sdiff.mp (mem_filter.mp hw.1).1).2,(mem_filter.mp hw.1).2,hw.2⟩
    · intro u v hu hv ha
      exact matching_supports P hm.1 S hS ha (mem_filter.mp hu).2 (mem_filter.mp hv).2
  exact @dense_balance_pairs

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_profile_gate :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  let denseGate (l b h0 h1 F : Nat) : Prop :=
    l≤2 ∧ 2*b+l+h0+h1+F=10 ∧ 2≤b+l ∧
    (l=0 → h0=0 ∧ h1=0) ∧
    (l=1 → 0<h0 ∧ h1=0) ∧
    (l=2 → 0<h0 ∧ 0<h1) ∧
    (l<h0+h1 ∨ 0<F)
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (hE:47≤Nat.card P.edgeSet)
    (c:Fin (lows P S).card ≃ lows P S)
    (H0 H1:Finset (Fin 18)) (hd:Disjoint H0 H1) (hU:H0∪H1=highSet P S)
    (h0:∀ k:Fin (lows P S).card,∀ v∈H0,P.Adj (c k).val v↔k.val=0)
    (h1:∀ k:Fin (lows P S).card,∀ v∈H1,P.Adj (c k).val v↔k.val=1)
    (hzero:(lows P S).card=0→H0.card=0 ∧ H1.card=0)
    (hone:(lows P S).card=1→0<H0.card ∧ H1.card=0)
    (htwo:(lows P S).card=2→0<H0.card ∧ 0<H1.card)
    (b:Nat) (hB:(balSet P S).card=2*b)
    (e:(Fin b×Bool)↪Fin 18) (he:∀ i,e i∈balSet P S)
    (heAdj:∀ i j,P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2), denseGate (lows P S).card b H0.card H1.card (fullSet P S).card := by
  intro supp lows extSet balSet highSet fullSet denseGate
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  have adjacent_support_sum : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v), (supp P S u).card+(supp P S v).card≤8 := @packed_adjacent_support_sum
  have high_unique_low : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S) (hu5:5≤(supp P S u).card) (hu7:(supp P S u).card≤7), ∃ v, v∉S ∧ (supp P S v).card≤3 ∧ P.Adj u v ∧
        (∀ w∉S,P.Adj u w→w=v) ∧ supp P S v=S\supp P S u := @packed_high_unique_low
  have category_disjoint : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)), Disjoint (lows P S) (balSet P S) ∧
      Disjoint (lows P S∪balSet P S) (highSet P S) ∧
      Disjoint (lows P S∪balSet P S∪highSet P S) (fullSet P S) := @packed_category_disjoint
  have category_card : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), (lows P S).card+(balSet P S).card+(highSet P S).card+(fullSet P S).card=10 := @packed_category_card
  have low_budget : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), Even (balSet P S).card ∧
      2*Nat.card P.edgeSet=
        2*(∑ u∈lows P S,(supp P S u).card)+9*(balSet P S).card+
        (∑ u∈highSet P S,(2*(supp P S u).card+2))+16*(fullSet P S).card+
        2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u) := @packed_low_budget
  have low_bal_zero : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), (∑ u∈lows P S,countAdj P (balSet P S) u)=0 := @packed_low_bal_zero
  have dense_low_card : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), (lows P S).card≤2 := @packed_dense_low_card
  have dense_profile_gate (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hE:47≤Nat.card P.edgeSet)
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
      denseGate (lows P S).card b H0.card H1.card (fullSet P S).card:=by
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
    have hL:L.card≤2:=dense_low_card P hm hn S hS hI hα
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
    refine ⟨hL,hcard',hbl,hzero,hone,htwo,?_⟩
    by_contra! hbad
    change H0.card+H1.card≤L.card ∧ F.card≤0 at hbad
    have hcH:H.card=L.card:=by
      rcases (show L.card=0∨L.card=1∨L.card=2 by omega) with h|h|h
      · have hh:=hzero h;omega
      · have hh:=hone h;omega
      · have hh:=htwo h;omega
    have hf:F.card=0:=by omega
    have hsmall (u:Fin 18) (hu:u∈L):countAdj P L u≤1:=by
      have hs:L.filter (P.Adj u)⊆L.erase u:=fun v hv=>mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
      have hh:=card_le_card hs
      rw [card_erase_of_mem hu] at hh
      change countAdj P L u≤L.card-1 at hh
      omega
    have hLL:∑ u∈L,countAdj P L u≤L.card:=by
      calc
        _ ≤ ∑ u∈L,(1:Nat) := sum_le_sum hsmall
        _ = _ := by simp
    have hpair (k:Fin L.card) (v:Fin 18) (hv:v∈H) (ha:P.Adj (c k).val v):
        (supp P S v).card+(supp P S (c k).val).card=8:=by
      have hvS:v∉S:=(mem_sdiff.mp (mem_filter.mp hv).1).2
      obtain ⟨u,hu,_,_,huniq,hcomp⟩:=high_unique_low P hm hn S hS hI hα v hvS (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
      have hkS:(c k).val∉S:=(mem_sdiff.mp (mem_filter.mp (c k).property).1).2
      have heq: (c k).val=u:=huniq _ hkS ha.symm
      rw [heq,hcomp,card_sdiff_of_subset (show supp P S v⊆S from filter_subset _ _),hS]
      have hle:(supp P S v).card≤8:=by rw [←hS];exact card_le_card (filter_subset _ _)
      omega
    obtain ⟨_,hbudget⟩:=low_budget P hm hn S hS hI hα
    change 2*Nat.card P.edgeSet=2*(∑ u∈L,(supp P S u).card)+9*B.card+
        (∑ u∈H,(2*(supp P S u).card+2))+16*F.card+
        2*(∑ u∈L,countAdj P B u)+(∑ u∈L,countAdj P L u) at hbudget
    have hLB:∑ u∈L,countAdj P B u=0:=low_bal_zero P hm hn S hS hI hα
    rw [hLB,hf,hB] at hbudget
    have hsum:2*(∑ u∈L,(supp P S u).card)+(∑ u∈H,(2*(supp P S u).card+2))=18*L.card:=by
      rcases (show L.card=0∨L.card=1∨L.card=2 by omega) with h|h|h
      · rw [card_eq_zero.mp h,card_eq_zero.mp (show H.card=0 by omega)]
        simp
      · let k:Fin L.card:=⟨0,by omega⟩
        have hLk:L={(c k).val}:=by
          apply eq_of_subset_of_card_le
          · intro u hu
            have he:c.symm ⟨u,hu⟩=k:=Fin.ext (by change (c.symm ⟨u,hu⟩).val=0;have hh:=(c.symm ⟨u,hu⟩).isLt;change _<L.card at hh;omega)
            have H:=congrArg (fun x=>(c x).val) he
            simpa using H
          · simp [h]
        have h0c:H0.card=1:=by have hh:=hone h;omega
        have h1c:H1.card=0:=(hone h).2
        obtain ⟨v,hv⟩:=card_eq_one.mp h0c
        have hv0:v∈H0:=by rw [hv];simp
        have hvH:v∈H:=by rw [←hU];exact mem_union_left _ hv0
        have hp:=hpair k v hvH ((h0 k v hv0).mpr rfl)
        have hHv:H={v}:=by rw [←hU,hv,card_eq_zero.mp h1c,union_empty]
        rw [hLk,hHv,Finset.sum_singleton,Finset.sum_singleton]
        simp
        omega
      · let k:Fin L.card:=⟨0,by omega⟩
        let j:Fin L.card:=⟨1,by omega⟩
        have hne:(c k).val≠(c j).val:=fun he=>by have hh:=congrArg Fin.val (c.injective (Subtype.ext he));contradiction
        have hLk:L={(c k).val,(c j).val}:=by
          apply eq_of_subset_of_card_le
          · intro u hu
            have he:(c.symm ⟨u,hu⟩).val=0∨(c.symm ⟨u,hu⟩).val=1:=by
              have hh:=(c.symm ⟨u,hu⟩).isLt;change _<L.card at hh;omega
            rcases he with he|he
            · have H:=congrArg (fun x=>(c x).val) (show c.symm ⟨u,hu⟩=k from Fin.ext he)
              exact mem_insert.mpr (Or.inl (by simpa using H))
            · have H:=congrArg (fun x=>(c x).val) (show c.symm ⟨u,hu⟩=j from Fin.ext he)
              exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by simpa using H)))
          · simp [hne,h]
        have h0c:H0.card=1:=by have hh:=htwo h;omega
        have h1c:H1.card=1:=by have hh:=htwo h;omega
        obtain ⟨v,hv⟩:=card_eq_one.mp h0c
        obtain ⟨w,hw⟩:=card_eq_one.mp h1c
        have hv0:v∈H0:=by rw [hv];simp
        have hw1:w∈H1:=by rw [hw];simp
        have hvH:v∈H:=by rw [←hU];exact mem_union_left _ hv0
        have hwH:w∈H:=by rw [←hU];exact mem_union_right _ hw1
        have hne' : v≠w :=fun he=>disjoint_left.mp hd hv0 (he.symm ▸ hw1)
        have hp:=hpair k v hvH ((h0 k v hv0).mpr rfl)
        have hp':=hpair j w hwH ((h1 j w hw1).mpr rfl)
        have hHv:H={v,w}:=by rw [←hU,hv,hw];ext x;simp
        rw [hLk,hHv,Finset.sum_insert (by simpa using hne),Finset.sum_insert (by simpa using hne'),Finset.sum_singleton,Finset.sum_singleton]
        simp [hne]
        omega
    have hBtot:2*b+2*L.card=10:=by omega
    omega
  exact @dense_profile_gate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_label :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  ∀ (P:SimpleGraph (Fin 18))
    (S:Finset (Fin 18)) (b:Nat) (c:Fin (lows P S).card ≃ lows P S)
    (H0 H1:Finset (Fin 18)) (hd:Disjoint H0 H1) (hU:H0∪H1=highSet P S)
    (hct:2 * b + (lows P S).card + H0.card + H1.card + (fullSet P S).card=10)
    (e:(Fin b×Bool)↪Fin 18) (he:∀ i,e i∈balSet P S), ∃ g:Fin 10↪Fin 18,
      (∀ i,g i∉S)  ∧
      (∀ (i:Fin 10) (hi:i.val < 2 * b),g i=e (⟨i.val / 2,by omega⟩,decide (i.val % 2=1)))  ∧
      (∀ (i:Fin 10) (hi:2 * b ≤ i.val  ∧  i.val < 2 * b + (lows P S).card),
        g i=(c ⟨i.val - 2 * b,by omega⟩).val)  ∧
      (∀ (i:Fin 10),2 * b + (lows P S).card ≤ i.val → i.val < 2 * b + (lows P S).card + H0.card → g i∈H0)  ∧
      (∀ (i:Fin 10),2 * b + (lows P S).card + H0.card ≤ i.val → i.val < 2 * b + (lows P S).card + H0.card + H1.card → g i∈H1)  ∧
      (∀ (i:Fin 10),2 * b + (lows P S).card + H0.card + H1.card ≤ i.val → g i∈fullSet P S) := by
  intro supp lows extSet balSet highSet fullSet
  have category_disjoint : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)), Disjoint (lows P S) (balSet P S) ∧
      Disjoint (lows P S∪balSet P S) (highSet P S) ∧
      Disjoint (lows P S∪balSet P S∪highSet P S) (fullSet P S) := @packed_category_disjoint
  have dense_label (P:SimpleGraph (Fin 18))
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
  exact @dense_label

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_model_bounds :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (72057645653176374:Nat).testBit (i.val * 10 + j.val)=false → ¬P.Adj (f i) (f j))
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
    (i j:Fin 10) (hij:i < j) (ha:P.Adj (g i) (g j)), (j.val < 2 * b  ∧  i.val / 2=j.val / 2)  ∨
    (2 * b ≤ i.val  ∧  j.val < 2 * b + (lows P S).card)  ∨
    (i.val=2 * b  ∧  2 * b + (lows P S).card ≤ j.val  ∧  j.val < 2 * b + (lows P S).card + H0.card)  ∨
    (i.val=2 * b + 1  ∧  2 * b + (lows P S).card + H0.card ≤ j.val  ∧  j.val < 2 * b + (lows P S).card + H0.card + H1.card) := by
  intro supp lows extSet balSet highSet fullSet
  have adjacent_support_sum : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v), (supp P S u).card+(supp P S v).card≤8 := @packed_adjacent_support_sum
  have low_bal_nonadj : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S), ¬P.Adj u v := @packed_low_bal_nonadj
  have dense_full_no : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (ha:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      {u v:Fin 18} (hu:u∈fullSet P S) (hv:v∉S), ¬P.Adj u v := @packed_dense_full_no
  have dense_model_bounds (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (72057645653176374:Nat).testBit (i.val * 10 + j.val)=false → ¬P.Adj (f i) (f j))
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
      · exact (low_bal_nonadj P hm hn S hS hI hα _ _ (hLmem j ⟨by omega,hjl⟩) (hBmem i hbi) ha.symm).elim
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
  exact @dense_model_bounds

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_swap_neighbor :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (72057645653176374:Nat).testBit (i.val * 10 + j.val)=false → ¬P.Adj (f i) (f j))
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
    (i:Fin 10) (hi:i.val ≠ 2 * b + k.val) (ha:P.Adj s (g i)), (i.val < 2 * b  ∧  i.val % 2=0)  ∨
    (2 * b + (lows P S).card + H0.card + H1.card ≤ i.val)  ∨
    (k.val=0  ∧  2 * b + (lows P S).card + H0.card ≤ i.val  ∧  i.val < 2 * b + (lows P S).card + H0.card + H1.card)  ∨
    (k.val=1  ∧  2 * b + (lows P S).card ≤ i.val  ∧  i.val < 2 * b + (lows P S).card + H0.card) := by
  intro supp lows
  have low_pair_structure : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (u v:Fin 18) (hu:u∉S) (hv:v∉S) (hne:u≠v)
      (hlo:1≤(S.filter (P.Adj u)).card ∧ (S.filter (P.Adj u)).card≤3)
      (hlo':1≤(S.filter (P.Adj v)).card ∧ (S.filter (P.Adj v)).card≤3), (S.filter (P.Adj u)).card=3 ∧ (S.filter (P.Adj v)).card=3 ∧
        Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_low_pair_structure
  have support_positive : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S), 1≤(supp P S u).card := @packed_support_positive
  have dense_low_card : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), (lows P S).card≤2 := @packed_dense_low_card
  have dense_swap_neighbor (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (72057645653176374:Nat).testBit (i.val * 10 + j.val)=false → ¬P.Adj (f i) (f j))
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
    have hL: (lows P S).card ≤ 2:=dense_low_card P hm hn S hS hI hα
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
      obtain ⟨_,_,hd⟩:=low_pair_structure P hm.1 hn S hS hI (c k).val (c j).val hu hv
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
  exact @dense_swap_neighbor

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_transport :
  let denseEdge (l b h0 h1 mode : Nat) (i j : Fin 10) : Bool :=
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
  let denseModeGate (l b h0 h1 F mode:Nat) : Prop :=
    mode≤l ∨ (mode=3 ∧ l=2 ∧ b=0 ∧ h0=3 ∧ h1=3 ∧ F=2)
  let denseMap (a:List Nat) (i:Fin 10):Fin 10:=⟨a[i.val]?.getD 0 % 10, Nat.mod_lt _ (by decide)⟩
  let denseOK (l b h0 h1 F mode:Nat) (a:List Nat):Prop :=
    denseModeGate l b h0 h1 F mode ∧ Function.Injective (denseMap a) ∧
    ∀ i j:Fin 10,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→
      denseEdge l b h0 h1 mode (denseMap a i) (denseMap a j)=false
  ∀ (P:SimpleGraph (Fin 18))
    (l b h0 h1 F mode:Nat) (a:List Nat) (hcert:denseOK l b h0 h1 F mode a)
    (g:Fin 10↪Fin 18)
    (hg:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseEdge l b h0 h1 mode i j=true), ∃ f:Fin 10↪Fin 18,∀ i j,i<j → (72057645653176374:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j) := by
  intro denseEdge denseModeGate denseMap denseOK
  have dense_transport (P:SimpleGraph (Fin 18))
      (l b h0 h1 F mode:Nat) (a:List Nat) (hcert:denseOK l b h0 h1 F mode a)
      (g:Fin 10↪Fin 18)
      (hg:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseEdge l b h0 h1 mode i j=true):
      ∃ f:Fin 10↪Fin 18,∀ i j,i<j → (72057645653176374:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j):=by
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
  exact @dense_transport

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_repair_zero :
  let denseEdge (l b h0 h1 mode : Nat) (i j : Fin 10) : Bool :=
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
  let denseBase (l b h0 h1:Nat) (i j:Fin 10):Prop :=
    (j.val < 2*b ∧ i.val/2=j.val/2) ∨
    (2*b ≤ i.val ∧ j.val < 2*b+l) ∨
    (i.val=2*b ∧ 2*b+l ≤ j.val ∧ j.val < 2*b+l+h0) ∨
    (i.val=2*b+1 ∧ 2*b+l+h0 ≤ j.val ∧ j.val < 2*b+l+h0+h1)
  ∀ (P:SimpleGraph (Fin 18)) (l b h0 h1:Nat)
    (g:Fin 10↪Fin 18) (hb:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseBase l b h0 h1 i j), ∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseEdge l b h0 h1 0 i j=true := by
  intro denseEdge denseBase
  have dense_repair_zero (P:SimpleGraph (Fin 18)) (l b h0 h1:Nat)
      (g:Fin 10↪Fin 18) (hb:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseBase l b h0 h1 i j):
      ∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseEdge l b h0 h1 0 i j=true:=by
    intro i j hij ha
    have hx:i.val<j.val:=hij
    have hh:=hb i j hij ha
    unfold denseEdge
    simp only [min_eq_left hx.le,max_eq_right hx.le,if_neg hx.ne,show (0:Nat)≠3 by decide,ne_eq,not_true_eq_false,false_and,false_or,if_false,decide_eq_true_eq]
    exact hh
  exact @dense_repair_zero

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_repair_one :
  let denseEdge (l b h0 h1 mode : Nat) (i j : Fin 10) : Bool :=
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
  let denseBase (l b h0 h1:Nat) (i j:Fin 10):Prop :=
    (j.val < 2*b ∧ i.val/2=j.val/2) ∨
    (2*b ≤ i.val ∧ j.val < 2*b+l) ∨
    (i.val=2*b ∧ 2*b+l ≤ j.val ∧ j.val < 2*b+l+h0) ∨
    (i.val=2*b+1 ∧ 2*b+l+h0 ≤ j.val ∧ j.val < 2*b+l+h0+h1)
  let denseNew (l b h0 h1 mode:Nat) (i:Fin 10):Prop :=
    (i.val < 2*b ∧ i.val%2=0) ∨
    (2*b+l+h0+h1 ≤ i.val) ∨
    (mode=1 ∧ 2*b+l+h0 ≤ i.val ∧ i.val < 2*b+l+h0+h1) ∨
    (mode=2 ∧ 2*b+l ≤ i.val ∧ i.val < 2*b+l+h0)
  ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
    (l b h0 h1 mode:Nat) (hm:mode=1∨mode=2)
    (u:Fin 10) (hu:u.val=2*b+mode-1)
    (g:Fin 10↪Fin 18) (hg:∀ i,g i∉S) (s:Fin 18) (hs:s∈S)
    (hb:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseBase l b h0 h1 i j)
    (hnew:∀ i:Fin 10,i≠u → P.Adj s (g i) → denseNew l b h0 h1 mode i), ∃ e:Fin 10↪Fin 18,∀ i j:Fin 10,i<j → P.Adj (e i) (e j) → denseEdge l b h0 h1 mode i j=true := by
  intro denseEdge denseBase denseNew
  have dense_repair_one (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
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
  exact @dense_repair_one

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_repair_special :
  let denseEdge (l b h0 h1 mode : Nat) (i j : Fin 10) : Bool :=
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
  let denseBase (l b h0 h1:Nat) (i j:Fin 10):Prop :=
    (j.val < 2*b ∧ i.val/2=j.val/2) ∨
    (2*b ≤ i.val ∧ j.val < 2*b+l) ∨
    (i.val=2*b ∧ 2*b+l ≤ j.val ∧ j.val < 2*b+l+h0) ∨
    (i.val=2*b+1 ∧ 2*b+l+h0 ≤ j.val ∧ j.val < 2*b+l+h0+h1)
  let denseNew (l b h0 h1 mode:Nat) (i:Fin 10):Prop :=
    (i.val < 2*b ∧ i.val%2=0) ∨
    (2*b+l+h0+h1 ≤ i.val) ∨
    (mode=1 ∧ 2*b+l+h0 ≤ i.val ∧ i.val < 2*b+l+h0+h1) ∨
    (mode=2 ∧ 2*b+l ≤ i.val ∧ i.val < 2*b+l+h0)
  ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
    (hI:P.IsIndepSet (S:Set (Fin 18))) (g:Fin 10↪Fin 18)
    (hg:∀ i,g i∉S) (s t:Fin 18) (hs:s∈S) (ht:t∈S) (hne:s≠t)
    (hb:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseBase 2 0 3 3 i j)
    (hsN:∀ i:Fin 10,i≠0 → P.Adj s (g i) → denseNew 2 0 3 3 1 i)
    (htN:∀ i:Fin 10,i≠0 → P.Adj t (g i) → denseNew 2 0 3 3 1 i), ∃ e:Fin 10↪Fin 18,∀ i j:Fin 10,i<j → P.Adj (e i) (e j) → denseEdge 2 0 3 3 3 i j=true := by
  intro denseEdge denseBase denseNew
  have dense_repair_special (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hI:P.IsIndepSet (S:Set (Fin 18))) (g:Fin 10↪Fin 18)
      (hg:∀ i,g i∉S) (s t:Fin 18) (hs:s∈S) (ht:t∈S) (hne:s≠t)
      (hb:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseBase 2 0 3 3 i j)
      (hsN:∀ i:Fin 10,i≠0 → P.Adj s (g i) → denseNew 2 0 3 3 1 i)
      (htN:∀ i:Fin 10,i≠0 → P.Adj t (g i) → denseNew 2 0 3 3 1 i):
      ∃ e:Fin 10↪Fin 18,∀ i j:Fin 10,i<j → P.Adj (e i) (e j) → denseEdge 2 0 3 3 3 i j=true:=by
    classical
    let G (i:Fin 10):Fin 18:=if i=0 then s else if i=7 then t else g i
    have hgI:Function.Injective G:=by
      intro i j he
      by_cases hi:i=0 <;> by_cases hj:j=0
      · exact hi.trans hj.symm
      · by_cases hj':j=7
        · exact (hne (by simpa [G,hi,hj,hj'] using he)).elim
        · have hh:s=g j:=by simpa [G,hi,hj,hj'] using he
          exact (hg j (hh ▸ hs)).elim
      · by_cases hi':i=7
        · exact (hne (by simpa [G,hi,hj,hi'] using he.symm)).elim
        · have hh:g i=s:=by simpa [G,hi,hj,hi'] using he
          exact (hg i (hh.symm ▸ hs)).elim
      · by_cases hi':i=7 <;> by_cases hj':j=7
        · exact hi'.trans hj'.symm
        · have hh:t=g j:=by simpa [G,hi,hj,hi',hj'] using he
          exact (hg j (hh ▸ ht)).elim
        · have hh:g i=t:=by simpa [G,hi,hj,hi',hj'] using he
          exact (hg i (hh.symm ▸ ht)).elim
        · exact g.injective (by simpa [G,hi,hj,hi',hj'] using he)
    refine ⟨⟨G,hgI⟩,?_⟩
    intro i j hij ha
    have hpre (i j:Fin 10) (hij:i<j) (hni:i≠0) (hnj:j≠0) (hni':i≠7) (hnj':j≠7)
        (ha:P.Adj (G i) (G j)):denseEdge 2 0 3 3 3 i j=true:=by
      have H:=hb i j hij (by simpa [G,hni,hnj,hni',hnj'] using ha)
      have hf : ∀ i j:Fin 10,i<j → i≠0 → j≠0 → i≠7 → j≠7 →
          denseBase 2 0 3 3 i j → denseEdge 2 0 3 3 3 i j=true:=by unfold denseBase; decide
      exact hf i j hij hni hnj hni' hnj' H
    have hs0 (j:Fin 10) (hj:0<j) (hj7:j≠7) (ha:P.Adj (G 0) (G j)):
        denseEdge 2 0 3 3 3 0 j=true:=by
      have hj0:j≠0:=hj.ne.symm
      have H:=hsN j hj0 (by simpa [G,hj0,hj7] using ha)
      have hf:∀ j:Fin 10,0<j → j≠7 → denseNew 2 0 3 3 1 j → denseEdge 2 0 3 3 3 0 j=true:=by unfold denseNew; decide
      exact hf j hj hj7 H
    have ht7 (j:Fin 10) (hj:j≠7) (hj0:j≠0) (ha:P.Adj (G 7) (G j)):
        denseEdge 2 0 3 3 3 7 j=true:=by
      have H:=htN j hj0 (by simpa [G,hj,hj0] using ha)
      have hf:∀ j:Fin 10,j≠7 → j≠0 → denseNew 2 0 3 3 1 j → denseEdge 2 0 3 3 3 7 j=true:=by unfold denseNew; decide
      exact hf j hj hj0 H
    by_cases hi:i=0
    · subst i
      by_cases hj:j=7
      · subst j
        exact (hI hs ht hne (by simpa [G] using ha)).elim
      · exact hs0 j hij hj ha
    have hj:j≠0:=by omega
    by_cases hi':i=7
    · subst i;exact ht7 j hij.ne.symm hj ha
    by_cases hj':j=7
    · subst j
      have hs:∀ i:Fin 10,denseEdge 2 0 3 3 3 7 i=denseEdge 2 0 3 3 3 i 7:=by decide
      rw [←hs];exact ht7 i hi' hi ha.symm
    exact hpre i j hij hi hj hi' hj' ha
  exact @dense_repair_special

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_no_eight :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (72057645653176374:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 8)
    (hE:47 ≤ Nat.card P.edgeSet), False := by
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  let denseEdge (l b h0 h1 mode : Nat) (i j : Fin 10) : Bool :=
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
  let denseGate (l b h0 h1 F : Nat) : Prop :=
    l≤2 ∧ 2*b+l+h0+h1+F=10 ∧ 2≤b+l ∧
    (l=0 → h0=0 ∧ h1=0) ∧
    (l=1 → 0<h0 ∧ h1=0) ∧
    (l=2 → 0<h0 ∧ 0<h1) ∧
    (l<h0+h1 ∨ 0<F)
  let denseModeGate (l b h0 h1 F mode:Nat) : Prop :=
    mode≤l ∨ (mode=3 ∧ l=2 ∧ b=0 ∧ h0=3 ∧ h1=3 ∧ F=2)
  let denseMap (a:List Nat) (i:Fin 10):Fin 10:=⟨a[i.val]?.getD 0 % 10, Nat.mod_lt _ (by decide)⟩
  let denseOK (l b h0 h1 F mode:Nat) (a:List Nat):Prop :=
    denseModeGate l b h0 h1 F mode ∧ Function.Injective (denseMap a) ∧
    ∀ i j:Fin 10,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→
      denseEdge l b h0 h1 mode (denseMap a i) (denseMap a j)=false
  let denseBase (l b h0 h1:Nat) (i j:Fin 10):Prop :=
    (j.val < 2*b ∧ i.val/2=j.val/2) ∨
    (2*b ≤ i.val ∧ j.val < 2*b+l) ∨
    (i.val=2*b ∧ 2*b+l ≤ j.val ∧ j.val < 2*b+l+h0) ∨
    (i.val=2*b+1 ∧ 2*b+l+h0 ≤ j.val ∧ j.val < 2*b+l+h0+h1)
  let denseNew (l b h0 h1 mode:Nat) (i:Fin 10):Prop :=
    (i.val < 2*b ∧ i.val%2=0) ∨
    (2*b+l+h0+h1 ≤ i.val) ∨
    (mode=1 ∧ 2*b+l+h0 ≤ i.val ∧ i.val < 2*b+l+h0+h1) ∨
    (mode=2 ∧ 2*b+l ≤ i.val ∧ i.val < 2*b+l+h0)
  have low_pair_structure : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (u v:Fin 18) (hu:u∉S) (hv:v∉S) (hne:u≠v)
      (hlo:1≤(S.filter (P.Adj u)).card ∧ (S.filter (P.Adj u)).card≤3)
      (hlo':1≤(S.filter (P.Adj v)).card ∧ (S.filter (P.Adj v)).card≤3), (S.filter (P.Adj u)).card=3 ∧ (S.filter (P.Adj v)).card=3 ∧
        Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_low_pair_structure
  have support_positive : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S), 1≤(supp P S u).card := @packed_support_positive
  have low_budget : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), Even (balSet P S).card ∧
      2*Nat.card P.edgeSet=
        2*(∑ u∈lows P S,(supp P S u).card)+9*(balSet P S).card+
        (∑ u∈highSet P S,(2*(supp P S u).card+2))+16*(fullSet P S).card+
        2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u) := @packed_low_budget
  have dense_low_card : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), (lows P S).card≤2 := @packed_dense_low_card
  have denseCertificate : ∀ (l b h0 h1 F:Nat) (h:denseGate l b h0 h1 F), ∃ mode a,denseOK l b h0 h1 F mode a := @packed_denseCertificate
  have dense_partition : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (c:Fin (lows P S).card ≃ lows P S), ∃ H0 H1:Finset (Fin 18),
        Disjoint H0 H1 ∧ H0∪H1=highSet P S ∧
        (∀ k:Fin (lows P S).card,∀ v∈H0,P.Adj (c k).val v↔k.val=0) ∧
        (∀ k:Fin (lows P S).card,∀ v∈H1,P.Adj (c k).val v↔k.val=1) ∧
        ((lows P S).card=0→H0.card=0 ∧ H1.card=0) ∧
        ((lows P S).card=1→0<H0.card ∧ H1.card=0) ∧
        ((lows P S).card=2→0<H0.card ∧ 0<H1.card) := @packed_dense_partition
  have dense_balance_pairs : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (b:Nat) (hB:(balSet P S).card=2*b) (s:Fin 18) (hs:s∈S), ∃ e:(Fin b×Bool)↪Fin 18,(∀ i,e i∈balSet P S) ∧
        (∀ v∈balSet P S,∃ i,e i=v) ∧
        (∀ i j,P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2) ∧
        (∀ i:Fin b,¬P.Adj s (e (i,true))) := @packed_dense_balance_pairs
  have dense_profile_gate : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hE:47≤Nat.card P.edgeSet)
      (c:Fin (lows P S).card ≃ lows P S)
      (H0 H1:Finset (Fin 18)) (hd:Disjoint H0 H1) (hU:H0∪H1=highSet P S)
      (h0:∀ k:Fin (lows P S).card,∀ v∈H0,P.Adj (c k).val v↔k.val=0)
      (h1:∀ k:Fin (lows P S).card,∀ v∈H1,P.Adj (c k).val v↔k.val=1)
      (hzero:(lows P S).card=0→H0.card=0 ∧ H1.card=0)
      (hone:(lows P S).card=1→0<H0.card ∧ H1.card=0)
      (htwo:(lows P S).card=2→0<H0.card ∧ 0<H1.card)
      (b:Nat) (hB:(balSet P S).card=2*b)
      (e:(Fin b×Bool)↪Fin 18) (he:∀ i,e i∈balSet P S)
      (heAdj:∀ i j,P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2), denseGate (lows P S).card b H0.card H1.card (fullSet P S).card := @packed_dense_profile_gate
  have dense_label : ∀ (P:SimpleGraph (Fin 18))
      (S:Finset (Fin 18)) (b:Nat) (c:Fin (lows P S).card ≃ lows P S)
      (H0 H1:Finset (Fin 18)) (hd:Disjoint H0 H1) (hU:H0∪H1=highSet P S)
      (hct:2 * b + (lows P S).card + H0.card + H1.card + (fullSet P S).card=10)
      (e:(Fin b×Bool)↪Fin 18) (he:∀ i,e i∈balSet P S), ∃ g:Fin 10↪Fin 18,
        (∀ i,g i∉S)  ∧
        (∀ (i:Fin 10) (hi:i.val < 2 * b),g i=e (⟨i.val / 2,by omega⟩,decide (i.val % 2=1)))  ∧
        (∀ (i:Fin 10) (hi:2 * b ≤ i.val  ∧  i.val < 2 * b + (lows P S).card),
          g i=(c ⟨i.val - 2 * b,by omega⟩).val)  ∧
        (∀ (i:Fin 10),2 * b + (lows P S).card ≤ i.val → i.val < 2 * b + (lows P S).card + H0.card → g i∈H0)  ∧
        (∀ (i:Fin 10),2 * b + (lows P S).card + H0.card ≤ i.val → i.val < 2 * b + (lows P S).card + H0.card + H1.card → g i∈H1)  ∧
        (∀ (i:Fin 10),2 * b + (lows P S).card + H0.card + H1.card ≤ i.val → g i∈fullSet P S) := @packed_dense_label
  have dense_model_bounds : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (72057645653176374:Nat).testBit (i.val * 10 + j.val)=false → ¬P.Adj (f i) (f j))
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
      (i j:Fin 10) (hij:i < j) (ha:P.Adj (g i) (g j)), (j.val < 2 * b  ∧  i.val / 2=j.val / 2)  ∨
      (2 * b ≤ i.val  ∧  j.val < 2 * b + (lows P S).card)  ∨
      (i.val=2 * b  ∧  2 * b + (lows P S).card ≤ j.val  ∧  j.val < 2 * b + (lows P S).card + H0.card)  ∨
      (i.val=2 * b + 1  ∧  2 * b + (lows P S).card + H0.card ≤ j.val  ∧  j.val < 2 * b + (lows P S).card + H0.card + H1.card) := @packed_dense_model_bounds
  have dense_swap_neighbor : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (72057645653176374:Nat).testBit (i.val * 10 + j.val)=false → ¬P.Adj (f i) (f j))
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
      (i:Fin 10) (hi:i.val ≠ 2 * b + k.val) (ha:P.Adj s (g i)), (i.val < 2 * b  ∧  i.val % 2=0)  ∨
      (2 * b + (lows P S).card + H0.card + H1.card ≤ i.val)  ∨
      (k.val=0  ∧  2 * b + (lows P S).card + H0.card ≤ i.val  ∧  i.val < 2 * b + (lows P S).card + H0.card + H1.card)  ∨
      (k.val=1  ∧  2 * b + (lows P S).card ≤ i.val  ∧  i.val < 2 * b + (lows P S).card + H0.card) := @packed_dense_swap_neighbor
  have dense_transport : ∀ (P:SimpleGraph (Fin 18))
      (l b h0 h1 F mode:Nat) (a:List Nat) (hcert:denseOK l b h0 h1 F mode a)
      (g:Fin 10↪Fin 18)
      (hg:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseEdge l b h0 h1 mode i j=true), ∃ f:Fin 10↪Fin 18,∀ i j,i<j → (72057645653176374:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j) := @packed_dense_transport
  have dense_repair_zero : ∀ (P:SimpleGraph (Fin 18)) (l b h0 h1:Nat)
      (g:Fin 10↪Fin 18) (hb:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseBase l b h0 h1 i j), ∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseEdge l b h0 h1 0 i j=true := @packed_dense_repair_zero
  have dense_repair_one : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (l b h0 h1 mode:Nat) (hm:mode=1∨mode=2)
      (u:Fin 10) (hu:u.val=2*b+mode-1)
      (g:Fin 10↪Fin 18) (hg:∀ i,g i∉S) (s:Fin 18) (hs:s∈S)
      (hb:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseBase l b h0 h1 i j)
      (hnew:∀ i:Fin 10,i≠u → P.Adj s (g i) → denseNew l b h0 h1 mode i), ∃ e:Fin 10↪Fin 18,∀ i j:Fin 10,i<j → P.Adj (e i) (e j) → denseEdge l b h0 h1 mode i j=true := @packed_dense_repair_one
  have dense_repair_special : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hI:P.IsIndepSet (S:Set (Fin 18))) (g:Fin 10↪Fin 18)
      (hg:∀ i,g i∉S) (s t:Fin 18) (hs:s∈S) (ht:t∈S) (hne:s≠t)
      (hb:∀ i j:Fin 10,i<j → P.Adj (g i) (g j) → denseBase 2 0 3 3 i j)
      (hsN:∀ i:Fin 10,i≠0 → P.Adj s (g i) → denseNew 2 0 3 3 1 i)
      (htN:∀ i:Fin 10,i≠0 → P.Adj t (g i) → denseNew 2 0 3 3 1 i), ∃ e:Fin 10↪Fin 18,∀ i j:Fin 10,i<j → P.Adj (e i) (e j) → denseEdge 2 0 3 3 3 i j=true := @packed_dense_repair_special
  have dense_no_eight (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (72057645653176374:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 8)
      (hE:47 ≤ Nat.card P.edgeSet):False:=by
    classical
    let l:Nat:=(lows P S).card
    let c:Fin l≃lows P S:=Fintype.equivOfCardEq (by simp [l])
    have hl:l ≤ 2:=dense_low_card P hm hn S hS hI hα
    obtain ⟨H0,H1,hd,hU,h0,h1,hzero,hone,htwo⟩:=dense_partition P hm hn S hS hI hα c
    obtain ⟨⟨b,hB'⟩,_⟩:=low_budget P hm hn S hS hI hα
    have hB:(balSet P S).card=2*b:=by omega
    obtain ⟨s₀,hs₀⟩:=card_pos.mp (show 0 < S.card by omega)
    obtain ⟨e,he,heall,heAdj,hepos⟩:=dense_balance_pairs P hm hn S hS hI hα b hB s₀ hs₀
    have hgate:=dense_profile_gate P hm hn S hS hI hα hE c H0 H1 hd hU h0 h1 hzero hone htwo b hB e he heAdj
    change denseGate l b H0.card H1.card (fullSet P S).card at hgate
    have hct:2*b+l+H0.card+H1.card+(fullSet P S).card=10:=hgate.2.1
    obtain ⟨mode,a,hcert⟩:=denseCertificate _ _ _ _ _ hgate
    have hmode:=hcert.1
    have makeModel (s:Fin 18) (hs:s∈S):
        ∃ g:Fin 10↪Fin 18,(∀ i,g i∉S) ∧
        (∀ i j:Fin 10,i < j → P.Adj (g i) (g j) → denseBase l b H0.card H1.card i j) ∧
        (∀ (k:Fin l) (s':Fin 18),s'∈supp P S (c k).val → (s'=s∨b=0) →
          ∀ i:Fin 10,i.val≠2*b+k.val → P.Adj s' (g i) → denseNew l b H0.card H1.card (k.val+1) i):=by
      obtain ⟨e,he,heall,heAdj,hepos⟩:=dense_balance_pairs P hm hn S hS hI hα b hB s hs
      obtain ⟨g,hg,hgB,hgL,hg0,hg1,hgF⟩:=dense_label P S b c H0 H1 hd hU hct e he
      refine ⟨g,hg,?_,?_⟩
      · intro i j hij ha
        exact dense_model_bounds P hm hn S hS hI hα b c H0 H1 hU h0 h1 e he heAdj g hg hgB hgL hg0 hg1 hgF i j hij ha
      · intro k s' hs' hcase i hi ha
        have hep:∀ i:Fin b,¬P.Adj s' (e (i,true)):=by
          rcases hcase with rfl|hb
          · exact hepos
          · intro i
            have hh:=i.isLt
            omega
        have H:=dense_swap_neighbor P hm hn S hS hI hα b c H0 H1 h0 h1 e s' k hs' hep g hgB hgL hg0 hg1 i hi ha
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
      exact hn (dense_transport P _ _ _ _ _ _ a hcert g (dense_repair_zero P _ _ _ _ g hb))
    rcases hmode with hmode|⟨hmode,hls,hbs,h0s,h1s,hFs⟩
    · have h12:mode=1∨mode=2:=by omega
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
      exact hn (dense_transport P _ _ _ _ _ _ a hcert G hG)
    · let k:Fin l:=⟨0,by omega⟩
      let j:Fin l:=⟨1,by omega⟩
      have hk:(c k).val∉S:=(mem_sdiff.mp (mem_filter.mp (c k).property).1).2
      have hj:(c j).val∉S:=(mem_sdiff.mp (mem_filter.mp (c j).property).1).2
      have hne:(c k).val≠(c j).val:=fun he=>by have hh:=congrArg Fin.val (c.injective (Subtype.ext he));change 0=1 at hh;omega
      obtain ⟨hc3,_,_⟩:=low_pair_structure P hm.1 hn S hS hI (c k).val (c j).val hk hj hne
        ⟨support_positive P S hS hI hα _ hk,(mem_filter.mp (c k).property).2⟩
        ⟨support_positive P S hS hI hα _ hj,(mem_filter.mp (c j).property).2⟩
      change (supp P S (c k).val).card=3 at hc3
      obtain ⟨s,hs⟩:=card_pos.mp (show 0<(supp P S (c k).val).card by omega)
      obtain ⟨t,ht⟩:=card_pos.mp (show 0<((supp P S (c k).val).erase s).card by rw [card_erase_of_mem hs,hc3];decide)
      have ht':t∈supp P S (c k).val:=(mem_erase.mp ht).2
      have hne':s≠t:=(mem_erase.mp ht).1.symm
      have hsS:s∈S:=(mem_filter.mp hs).1
      have htS:t∈S:=(mem_filter.mp ht').1
      obtain ⟨g,hg,hb,hnew⟩:=makeModel s hsS
      have hbs':∀ i j:Fin 10,i < j → P.Adj (g i) (g j) → denseBase 2 0 3 3 i j:=by simpa [hls,hbs,h0s,h1s] using hb
      have hnew' (s':Fin 18) (hs':s'∈supp P S (c k).val):
          ∀ i:Fin 10,i≠0 → P.Adj s' (g i) → denseNew 2 0 3 3 1 i:=by
        intro i hi ha
        have hv:i.val≠2*b+k.val:=by
          intro he;apply hi;apply Fin.ext
          simpa [hbs,k] using he
        have hh:=hnew k s' hs' (Or.inr hbs) i hv ha
        simpa [hls,hbs,h0s,h1s,k] using hh
      obtain ⟨G,hG⟩:=dense_repair_special P S hI g hg s t hsS htS hne' hbs' (hnew' s hs) (hnew' t ht')
      have hcert':denseOK 2 0 3 3 2 3 a:=by simpa [hls,hbs,h0s,h1s,hFs,hmode] using hcert
      exact hn (dense_transport P _ _ _ _ _ _ a hcert' G hG)
  exact @dense_no_eight

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_dense_alpha_le7 :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (72057645653176374:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 8)
    (hE:47 ≤ Nat.card P.edgeSet), ∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18)) → S.card ≤ 7 := by
  have dense_no_eight : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (72057645653176374:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 8)
      (hE:47 ≤ Nat.card P.edgeSet), False := @packed_dense_no_eight
  have dense_alpha_le7 (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (72057645653176374:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 8)
      (hE:47 ≤ Nat.card P.edgeSet):
      ∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18)) → S.card ≤ 7:=by
    intro S hI
    by_contra! h
    have hS:S.card=8:=by have hh:=hα S hI;omega
    exact dense_no_eight P hm hn S hS hI hα hE
  exact @dense_alpha_le7
def H1 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →
  47 ≤ Nat.card P.edgeSet →
  ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ (0xc229c119110c223403fc003412254a2900d080 : ℕ).testBit (c (e i).val (e j).val)=true
def H2 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))) →
  47 ≤ Nat.card P.edgeSet →
  ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ (0xc229c119110c223403fc003412254a2900d080 : ℕ).testBit (c (e i).val (e j).val)=true
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1.H2 := by
  classical
  have dense_alpha_le7 : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i < j → (72057645653176374:Nat).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 8)
      (hE:47 ≤ Nat.card P.edgeSet), ∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18)) → S.card ≤ 7 := @packed_dense_alpha_le7
  intro h1 h2 P hm hn hα hE
  have h7:=dense_alpha_le7 P hm hn hα hE
  by_cases he:∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))
  · exact h2 P hm hn h7 he hE
  · apply h1 P hm hn _ hE
    intro S hI
    by_contra! h
    exact he ⟨S,by have hh:=h7 S hI;omega,hI⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1
