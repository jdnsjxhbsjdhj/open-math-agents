import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1
import Mathlib
-- Credit: @kumagi
/-! Exclude the independence-eight case by passing to five complementary
exterior pairs. The balanced and small-support cases have strictly finite
column certificates, with row permutations chosen to minimize the next two
columns. Both finite subproblems have independently checked local certificates;
the split avoids one monolithic checker run. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1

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
theorem packed_large_support_complement :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card)
    (u:Fin 18) (hu:u∉S), ((S.filter (P.Adj u)).card=4 ∧ ∃ v, v∉S ∧ P.Adj u v) ∨ (S.filter (P.Adj u)).card=8 := by
  have maximal_common : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y), ∃ z,P.Adj x z ∧ P.Adj y z := @packed_maximal_common
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have large_support_complement (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card)
      (u:Fin 18) (hu:u∉S):
      ((S.filter (P.Adj u)).card=4 ∧ ∃ v, v∉S ∧ P.Adj u v) ∨ (S.filter (P.Adj u)).card=8:=by
    classical
    by_cases hfull:(S.filter (P.Adj u)).card=8
    · exact Or.inr hfull
    · left
      have hsub: S.filter (P.Adj u)⊆S:=filter_subset _ _
      have hproper:(S.filter (P.Adj u)).card<S.card:=lt_of_le_of_ne (card_le_card hsub) (by rwa [hS])
      have hn:¬S⊆S.filter (P.Adj u):=fun h=> (not_le_of_gt hproper) (card_le_card h)
      obtain ⟨s,hs,hns⟩:=Finset.not_subset.mp hn
      have hna:¬P.Adj u s:=fun h=>hns (mem_filter.mpr ⟨hs,h⟩)
      have hus:u≠s:=fun he=>hu (by simpa [he] using hs)
      obtain ⟨v,huv,hsv⟩:=maximal_common P hm hus hna
      have hv:v∉S:=fun hv=>hI hs hv hsv.ne hsv
      have hdu:=exterior_disjoint P hm.1 S huv
      have hsum:=card_le_card (union_subset (filter_subset (P.Adj u) S) (filter_subset (P.Adj v) S))
      rw [card_union_of_disjoint hdu,hS] at hsum
      have h4u:=hfour u hu
      have h4v:=hfour v hv
      exact ⟨by omega,v,hv,huv⟩
  exact @large_support_complement

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_exterior_unique_neighbor :
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card)
    (u v w:Fin 18) (hu:u∉S) (hv:v∉S) (hw:w∉S)
    (huv:P.Adj u v) (huw:P.Adj u w), v=w := by
  have pair_embed : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18))) (u v:Fin 18)
      (hu:u∉S) (hv:v∉S) (hne:u≠v) (hnuv:¬P.Adj u v)
      (hlo:(S.filter (fun x=>P.Adj u x∨P.Adj v x)).card≤4), ∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j) := @packed_pair_embed
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have exterior_unique_neighbor (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card)
      (u v w:Fin 18) (hu:u∉S) (hv:v∉S) (hw:w∉S)
      (huv:P.Adj u v) (huw:P.Adj u w):v=w:=by
    classical
    by_contra hne
    have hdu:=exterior_disjoint P ht S huv
    have hdw:=exterior_disjoint P ht S huw
    let U:=S.filter (P.Adj u)
    let V:=S.filter (P.Adj v)
    let W:=S.filter (P.Adj w)
    have hvsub:V⊆S\U:=by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun h=>Finset.disjoint_left.mp hdu h hx⟩
    have hwsub:W⊆S\U:=by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun h=>Finset.disjoint_left.mp hdw h hx⟩
    have hC:(S\U).card≤4:=by
      rw [card_sdiff_of_subset (filter_subset _ _),hS]
      have h:=hfour u hu
      omega
    have heq:V=S\U:=eq_of_subset_of_card_le hvsub (hC.trans (hfour v hv))
    have heq':W=S\U:=eq_of_subset_of_card_le hwsub (hC.trans (hfour w hw))
    have hna:¬P.Adj v w:=fun ha=>(P.isIndepSet_neighborSet_of_triangleFree ht u) huv huw hne ha
    apply hn
    apply pair_embed P S hS hI v w hv hw hne hna
    have hF:S.filter (fun x=>P.Adj v x∨P.Adj w x)=V∪W:=by ext x;simp [V,W,and_or_left]
    rw [hF,heq,heq',union_idempotent]
    exact hC
  exact @exterior_unique_neighbor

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
theorem packed_matching_case :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (hE:Nat.card P.edgeSet≤46)
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card), ∀ u∉S,(S.filter (P.Adj u)).card=4 ∧ ∃! v,v∉S ∧ P.Adj u v := by
  have large_support_complement : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card)
      (u:Fin 18) (hu:u∉S), ((S.filter (P.Adj u)).card=4 ∧ ∃ v, v∉S ∧ P.Adj u v) ∨ (S.filter (P.Adj u)).card=8 := @packed_large_support_complement
  have exterior_unique_neighbor : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card)
      (u v w:Fin 18) (hu:u∉S) (hv:v∉S) (hw:w∉S)
      (huv:P.Adj u v) (huw:P.Adj u w), v=w := @packed_exterior_unique_neighbor
  have cross_degree_sum : ∀ (P:SimpleGraph (Fin 18)) [DecidableRel P.Adj] (S:Finset (Fin 18))
      (hI:P.IsIndepSet (S:Set (Fin 18))), (∑ u∈S,P.degree u)=∑ v∈(univ\S),(S.filter (P.Adj v)).card := @packed_cross_degree_sum
  have matching_case (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card):
      ∀ u∉S,(S.filter (P.Adj u)).card=4 ∧ ∃! v,v∉S ∧ P.Adj u v:=by
    classical
    let T:Finset (Fin 18):=univ\S
    have hT:T.card=10:=by rw [show T=univ\S from rfl,card_sdiff_of_subset (subset_univ S),hS];decide
    have hdeg (u:Fin 18) (hu:u∉S):5≤P.degree u:=by
      rcases large_support_complement P hm S hS hI hfour u hu with ⟨h4,v,hv,ha⟩|h8
      · have hs:insert v (S.filter (P.Adj u))⊆P.neighborFinset u:=by
          intro x hx
          rcases mem_insert.mp hx with rfl|hx
          · exact (P.mem_neighborFinset _ _).mpr ha
          · exact (P.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
        have hnv:v∉S.filter (P.Adj u):=fun h=>hv (mem_filter.mp h).1
        have H:=card_le_card hs
        rw [card_insert_of_notMem hnv,h4,card_neighborFinset_eq_degree] at H
        exact H
      · have H:=card_le_card (show S.filter (P.Adj u)⊆P.neighborFinset u from fun x hx=>(P.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2)
        rw [h8,card_neighborFinset_eq_degree] at H
        omega
    have hsumS:=cross_degree_sum P S hI
    have hsum:=P.sum_degrees_eq_twice_card_edges
    have hE':P.edgeFinset.card≤46:=by
      rw [edgeFinset_card,←Nat.card_eq_fintype_card]
      exact hE
    have htotal:(∑ u∈S,P.degree u)+(∑ u∈T,P.degree u)≤92:=by
      have H:S∪T=univ:=by ext i;simp [T]
      have hd:Disjoint S T:=Finset.disjoint_left.mpr fun i hi hj=>(mem_sdiff.mp hj).2 hi
      rw [←Finset.sum_union hd,H,hsum]
      omega
    have hnofull (u:Fin 18) (hu:u∉S):(S.filter (P.Adj u)).card≠8:=by
      intro h8
      have huT:u∈T:=mem_sdiff.mpr ⟨mem_univ _,hu⟩
      have hT9:(T.erase u).card=9:=by rw [card_erase_of_mem huT,hT]
      have hA:36≤∑ v∈T.erase u,(S.filter (P.Adj v)).card:=by
        calc
          _=∑ v∈T.erase u,(4:Nat):=by simp [hT9]
          _≤_:=Finset.sum_le_sum fun v hv=>hfour v (mem_sdiff.mp (mem_erase.mp hv).2).2
      have hB:45≤∑ v∈T.erase u,P.degree v:=by
        calc
          _=∑ v∈T.erase u,(5:Nat):=by simp [hT9]
          _≤_:=Finset.sum_le_sum fun v hv=>hdeg v (mem_sdiff.mp (mem_erase.mp hv).2).2
      have hdeg8:8≤P.degree u:=by
        have H:=card_le_card (show S.filter (P.Adj u)⊆P.neighborFinset u from fun x hx=>(P.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2)
        rw [h8,card_neighborFinset_eq_degree] at H
        exact H
      have h1:=Finset.sum_erase_add (s:=T) (f:=fun v=>(S.filter (P.Adj v)).card) huT
      have h2:=Finset.sum_erase_add (s:=T) (f:=fun v=>P.degree v) huT
      change (∑ v∈T.erase u,(S.filter (P.Adj v)).card)+(S.filter (P.Adj u)).card=∑ v∈T,(S.filter (P.Adj v)).card at h1
      change (∑ v∈T.erase u,P.degree v)+P.degree u=∑ v∈T,P.degree v at h2
      change (∑ v∈S,P.degree v)=∑ v∈T,(S.filter (P.Adj v)).card at hsumS
      omega
    intro u hu
    rcases large_support_complement P hm S hS hI hfour u hu with ⟨h4,v,hv,ha⟩|h8
    · refine ⟨h4,v,⟨hv,ha⟩,?_⟩
      intro w hw
      exact exterior_unique_neighbor P hm.1 hn S hS hI hfour u w v hu hw.1 hv hw.2 ha
    · exact (hnofull u hu h8).elim
  exact @matching_case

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
theorem packed_matching_index :
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (S:Finset (Fin 18)) (hS:S.card=8) (s₀:Fin 18) (hs₀:s₀∈S)
    (hmatch:∀ u∉S,(S.filter (P.Adj u)).card=4 ∧ ∃! v,v∉S ∧ P.Adj u v), ∃ e:(Fin 5×Bool)↪Fin 18,
      (∀ i,e i∉S) ∧
      (∀ x∉S,∃ i,e i=x) ∧
      (∀ i j,P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2) ∧
      (∀ k:Fin 5,¬P.Adj s₀ (e (k,true))) ∧
      (∀ k:Fin 5,∀ x∈S,P.Adj x (e (k,false))↔¬P.Adj x (e (k,true))) := by
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have matching_supports : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v)
      (hu:(S.filter (P.Adj u)).card=4) (hv:(S.filter (P.Adj v)).card=4), S.filter (P.Adj v)=S\S.filter (P.Adj u) := @packed_matching_supports
  have matching_index (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) (s₀:Fin 18) (hs₀:s₀∈S)
      (hmatch:∀ u∉S,(S.filter (P.Adj u)).card=4 ∧ ∃! v,v∉S ∧ P.Adj u v):
      ∃ e:(Fin 5×Bool)↪Fin 18,
        (∀ i,e i∉S) ∧
        (∀ x∉S,∃ i,e i=x) ∧
        (∀ i j,P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2) ∧
        (∀ k:Fin 5,¬P.Adj s₀ (e (k,true))) ∧
        (∀ k:Fin 5,∀ x∈S,P.Adj x (e (k,false))↔¬P.Adj x (e (k,true))) :=by
    classical
    let T:Finset (Fin 18):=univ\S
    have hT:T.card=10:=by rw [show T=univ\S from rfl,card_sdiff_of_subset (subset_univ S),hS];decide
    have hnot (x:T):x.val∉S:=(mem_sdiff.mp x.property).2
    let F:T→T:=fun x=>let v:=Classical.choose (hmatch x.val (hnot x)).2.exists
      ⟨v,mem_sdiff.mpr ⟨mem_univ _,(Classical.choose_spec (hmatch x.val (hnot x)).2.exists).1⟩⟩
    have hF (x:T):P.Adj x.val (F x).val:=(Classical.choose_spec (hmatch x.val (hnot x)).2.exists).2
    have huniq (x y:T) (hy:P.Adj x.val y.val):y=F x:=by
      apply Subtype.ext
      obtain ⟨z,hz,huz⟩:=(hmatch x.val (hnot x)).2
      exact (huz y.val ⟨hnot y,hy⟩).trans (huz (F x).val ⟨hnot (F x),hF x⟩).symm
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
    have hn: (univ:Finset T).card=10:=by simp [hT]
    have hsum:=card_union_of_disjoint hd
    rw [hu,hn,←hab] at hsum
    have hA:A.card=5:=by omega
    let a:Fin 5≃A:=Fintype.equivOfCardEq (by simp [hA])
    let X (k:Fin 5):T:=(a k).val
    have hXA (k:Fin 5):X k∈A:=(a k).property
    have hXinj:Function.Injective X:=fun i j he=>a.injective (Subtype.ext he)
    let G (k:Fin 5) (side:Bool):T:=
      if P.Adj s₀ (X k).val then (if side then F (X k) else X k)
      else (if side then X k else F (X k))
    have hGpair (k:Fin 5) (s:Bool):G k (!s)=F (G k s):=by
      cases s <;> by_cases h:P.Adj s₀ (X k).val <;> simp [G,h] <;> exact (hinv _).symm
    have hGclass (k:Fin 5) (s:Bool):G k s=X k ∨ G k s=F (X k):=by
      cases s <;> by_cases h:P.Adj s₀ (X k).val <;> simp [G,h]
    have hFXB (k:Fin 5):F (X k)∈B:=by
      rw [←hAB]
      exact mem_map.mpr ⟨X k,hXA k,rfl⟩
    have hsame (i j:Fin 5) (s t:Bool) (he:G i s=G j t):i=j:=by
      rcases hGclass i s with h1|h1 <;> rcases hGclass j t with h2|h2
      · exact hXinj (h1.symm.trans (he.trans h2))
      · exact (Finset.disjoint_left.mp hd (hXA i) ((h1.symm.trans (he.trans h2)).symm ▸ hFXB j)).elim
      · exact (Finset.disjoint_left.mp hd (hXA j) ((h2.symm.trans (he.symm.trans h1)).symm ▸ hFXB i)).elim
      · exact hXinj (hinv.injective (h1.symm.trans (he.trans h2)))
    have boolOther:∀ s t:Bool,s≠t→t=!s:=by decide
    have boolNe:∀ s:Bool,s≠!s:=by decide
    have hGinj:Function.Injective (fun x:Fin 5×Bool=>G x.1 x.2):=by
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
    let e:(Fin 5×Bool)↪Fin 18:=⟨fun i=>(G i.1 i.2).val,fun i j he=>hGinj (Subtype.ext he)⟩
    have hsurj:Function.Surjective (fun i:Fin 5×Bool=>G i.1 i.2):=by
      apply (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [hT]))).mp
      exact hGinj
    have hAdj (i j:Fin 5×Bool):P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2:=by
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
    have hcomp (k:Fin 5) (x:Fin 18) (hx:x∈S):
        P.Adj x (e (k,false))↔¬P.Adj x (e (k,true)):=by
      have hh:=matching_supports P ht S hS ((hAdj (k,true) (k,false)).mpr (by simp))
        (hmatch _ (hnot (G k true))).1 (hmatch _ (hnot (G k false))).1
      have hm:(x∈S.filter (P.Adj (e (k,false))))↔x∈S\S.filter (P.Adj (e (k,true))):=by rw [hh]
      simpa [hx,P.adj_comm] using hm
    have hpos (k:Fin 5):¬P.Adj s₀ (e (k,true)):=by
      change ¬P.Adj s₀ (G k true).val
      by_cases h:P.Adj s₀ (X k).val
      · have hd:=exterior_disjoint P ht S (hF (X k))
        simp only [G,if_pos h]
        intro ha
        exact Finset.disjoint_left.mp hd (mem_filter.mpr ⟨hs₀,h.symm⟩)
          (mem_filter.mpr ⟨hs₀,ha.symm⟩)
      · simpa [G,h] using h
    refine ⟨e,fun i=>hnot _,?_,hAdj,hpos,hcomp⟩
    intro x hx
    obtain ⟨i,hi⟩:=hsurj ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  exact @matching_index

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_encode5_spec :
  let encode5 (p:Fin 5→Bool):Fin 32:=
    Fin.ofNat 32 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))
  ∀ (p:Fin 5→Bool) (i:Fin 5), (encode5 p).val.testBit i.val=p i := by
  intro encode5
  have encode5_spec (p:Fin 5→Bool) (i:Fin 5):(encode5 p).val.testBit i.val=p i:=by decide +revert
  exact @encode5_spec

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_encode5_zero :
  let encode5 (p:Fin 5→Bool):Fin 32:=
    Fin.ofNat 32 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))
  ∀ (p:Fin 5→Bool) (h:∀ i,p i=false), (encode5 p).val=0 := by
  intro encode5
  have encode5_zero (p:Fin 5→Bool) (h:∀ i,p i=false):(encode5 p).val=0:=by simp [encode5,h]
  exact @encode5_zero

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_bit_complement :
  ∀ (x:Fin 32) (i:Fin 5), (31-x.val).testBit i.val=(!(x.val.testBit i.val)) := by
  have bit_complement (x:Fin 32) (i:Fin 5):(31-x.val).testBit i.val=(!(x.val.testBit i.val)):=by decide +revert
  exact @bit_complement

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
theorem packed_low_card :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (hE:Nat.card P.edgeSet≤46)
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
  have low_card (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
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
  exact @low_card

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
theorem packed_high_complement_to_low :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (u:Fin 18) (hu:u∈highSet P S), ∃ v∈lows P S,P.Adj u v ∧ (supp P S u).card=8-(supp P S v).card := by
  intro supp lows extSet highSet
  have high_unique_low : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S) (hu5:5≤(supp P S u).card) (hu7:(supp P S u).card≤7), ∃ v, v∉S ∧ (supp P S v).card≤3 ∧ P.Adj u v ∧
        (∀ w∉S,P.Adj u w→w=v) ∧ supp P S v=S\supp P S u := @packed_high_unique_low
  have high_complement_to_low (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∈highSet P S):∃ v∈lows P S,P.Adj u v ∧ (supp P S u).card=8-(supp P S v).card:=by
    classical
    have hu':u∉S:=(mem_sdiff.mp (mem_filter.mp hu).1).2
    obtain ⟨v,hv,hv3,ha,huniq,hcomp⟩:=high_unique_low P hm hn S hS hI hα u hu' (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2
    refine ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,hv3⟩,ha,?_⟩
    have h:=congrArg Finset.card hcomp
    have hsub:supp P S u⊆S:=filter_subset _ _
    rw [card_sdiff_of_subset hsub,hS] at h
    have hle:=card_le_card hsub
    omega
  exact @high_complement_to_low

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_low1_case :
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
    (hE:Nat.card P.edgeSet≤46)
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (hL:(lows P S).card=1), (balSet P S).card=8 ∧ (highSet P S).card=1 ∧ (fullSet P S).card=0 ∧
      (∑ u∈lows P S,countAdj P (balSet P S) u)≤1 := by
  intro supp lows extSet balSet highSet fullSet countAdj
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have support_positive : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S), 1≤(supp P S u).card := @packed_support_positive
  have adjacent_support_sum : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v), (supp P S u).card+(supp P S v).card≤8 := @packed_adjacent_support_sum
  have missing_has_outside : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (u:Fin 18) (hu:u∉S) (s:Fin 18) (hs:s∈S) (hna:¬P.Adj u s), ∃ v∉S,P.Adj u v ∧ P.Adj v s := @packed_missing_has_outside
  have category_partition : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), lows P S∪balSet P S∪highSet P S∪fullSet P S=extSet S := @packed_category_partition
  have category_card : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), (lows P S).card+(balSet P S).card+(highSet P S).card+(fullSet P S).card=10 := @packed_category_card
  have count_none : ∀ (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18)
      (h:∀ v∈A,¬P.Adj u v), countAdj P A u=0 := @packed_count_none
  have low_budget : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), Even (balSet P S).card ∧
      2*Nat.card P.edgeSet=
        2*(∑ u∈lows P S,(supp P S u).card)+9*(balSet P S).card+
        (∑ u∈highSet P S,(2*(supp P S u).card+2))+16*(fullSet P S).card+
        2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u) := @packed_low_budget
  have high_complement_to_low : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∈highSet P S), ∃ v∈lows P S,P.Adj u v ∧ (supp P S u).card=8-(supp P S v).card := @packed_high_complement_to_low
  have low1_case (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hL:(lows P S).card=1):
      (balSet P S).card=8 ∧ (highSet P S).card=1 ∧ (fullSet P S).card=0 ∧
        (∑ u∈lows P S,countAdj P (balSet P S) u)≤1:=by
    classical
    obtain ⟨u,hue⟩:=card_eq_one.mp hL
    let d:Nat:=(supp P S u).card
    have huL:u∈lows P S:=by rw [hue];simp
    have hu:u∉S:=(mem_sdiff.mp (mem_filter.mp huL).1).2
    have hd1:1≤d:=support_positive P S hS hI hα u hu
    have hd3:d≤3:=(mem_filter.mp huL).2
    obtain ⟨heven,hbudget⟩:=low_budget P hm hn S hS hI hα
    obtain ⟨k,hk⟩:=heven
    have hcard:=category_card P S hS
    have hHs (v:Fin 18) (hv:v∈highSet P S):(supp P S v).card=8-d:=by
      obtain ⟨w,hw,_,hh⟩:=high_complement_to_low P hm hn S hS hI hα v hv
      rw [hue] at hw
      have he:w=u:=mem_singleton.mp hw
      subst w
      exact hh
    have hsumH:(∑ v∈highSet P S,(2*(supp P S v).card+2))=(2*(8-d)+2)*(highSet P S).card:=by
      calc
        _=∑ v∈highSet P S,(2*(8-d)+2):=Finset.sum_congr rfl fun v hv=>by rw [hHs v hv]
        _=_:=by simp [Nat.mul_comm]
    have hLL:(∑ v∈lows P S,countAdj P (lows P S) v)=0:=by
      rw [hue,Finset.sum_singleton]
      exact count_none P {u} u (fun v hv=>by rw [mem_singleton.mp hv];exact fun ha=>ha.ne rfl)
    have hLB:(∑ v∈lows P S,countAdj P (balSet P S) v)=countAdj P (balSet P S) u:=by rw [hue,Finset.sum_singleton]
    have hsumL:(∑ v∈lows P S,(supp P S v).card)=d:=by rw [hue,Finset.sum_singleton]
    rw [hsumL,hsumH,hLL,hLB] at hbudget
    have hHF:(highSet P S).card+(fullSet P S).card=1:=by
      rw [hL,hk] at hcard
      have hd:d=1∨d=2∨d=3:=by omega
      rcases hd with hh|hh|hh <;> rw [hh] at hbudget <;> omega
    have hnoF:(fullSet P S).card=0:=by
      by_contra! hF
      have hH:(highSet P S).card=0:=by omega
      have hB:(balSet P S).card=8:=by omega
      have hF1:(fullSet P S).card=1:=by omega
      have hmissing:(supp P S u).card<S.card:=by rw [hS];change d<8;omega
      have hns:¬S⊆supp P S u:=fun hs=>(not_le_of_gt hmissing) (card_le_card hs)
      obtain ⟨s,hs,hns'⟩:=Finset.not_subset.mp hns
      obtain ⟨v,hv,huv,_⟩:=missing_has_outside P hm S hI u hu s hs (fun ha=>hns' (mem_filter.mpr ⟨hs,ha⟩))
      have extB (w:Fin 18) (hw:w∉S) (huw:P.Adj u w):w∈balSet P S:=by
        have he:w∈extSet S:=mem_sdiff.mpr ⟨mem_univ _,hw⟩
        rw [←category_partition P S hS] at he
        rcases mem_union.mp he with he|he
        · rcases mem_union.mp he with he|he
          · rcases mem_union.mp he with he|he
            · rw [hue] at he
              exact (huw.ne (mem_singleton.mp he).symm).elim
            · exact he
          · rw [card_eq_zero.mp hH] at he
            exact (notMem_empty _ he).elim
        · have hw8:(supp P S w).card=8:=(mem_filter.mp he).2
          have hh:=adjacent_support_sum P hm.1 S hS huw
          change d+(supp P S w).card≤8 at hh
          omega
      have hvB:=extB v hv huv
      have hproper:(supp P S u∪supp P S v).card<S.card:=by
        have hd:Disjoint (supp P S u) (supp P S v):=exterior_disjoint P hm.1 S huv
        rw [card_union_of_disjoint hd,hS]
        change d+(supp P S v).card<8
        have hv4:(supp P S v).card=4:=(mem_filter.mp hvB).2
        omega
      have hns2:¬S⊆supp P S u∪supp P S v:=fun h=>(not_le_of_gt hproper) (card_le_card h)
      obtain ⟨t,ht,hnt⟩:=Finset.not_subset.mp hns2
      obtain ⟨w,hw,huw,hwt⟩:=missing_has_outside P hm S hI u hu t ht (fun ha=>hnt (mem_union_left _ (mem_filter.mpr ⟨ht,ha⟩)))
      have hwB:=extB w hw huw
      have hne:v≠w:=by intro he;subst w;exact hnt (mem_union_right _ (mem_filter.mpr ⟨ht,hwt⟩))
      have hsub:({v,w}:Finset (Fin 18))⊆(balSet P S).filter (P.Adj u):=by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact mem_filter.mpr ⟨hvB,huv⟩
        · rw [mem_singleton.mp hx]
          exact mem_filter.mpr ⟨hwB,huw⟩
      have hX:=card_le_card hsub
      rw [card_insert_of_notMem (by simpa using hne),card_singleton] at hX
      change 2≤countAdj P (balSet P S) u at hX
      rw [hB,hH,hF1] at hbudget
      omega
    have hH1:(highSet P S).card=1:=by omega
    have hB8:(balSet P S).card=8:=by omega
    refine ⟨hB8,hH1,hnoF,?_⟩
    rw [hLB]
    rw [hB8,hH1,hnoF] at hbudget
    omega
  exact @low1_case

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_low2_counts :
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
    (hE:Nat.card P.edgeSet≤46)
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (hL:(lows P S).card=2), (fullSet P S).card=0 ∧
      ((balSet P S).card=6 ∧ (highSet P S).card=2 ∧
        2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u)≤2 ∨
       (balSet P S).card=8 ∧ (highSet P S).card=0 ∧
        2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u)≤8) := by
  intro supp lows extSet balSet highSet fullSet countAdj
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
  have high_complement_to_low : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∈highSet P S), ∃ v∈lows P S,P.Adj u v ∧ (supp P S u).card=8-(supp P S v).card := @packed_high_complement_to_low
  have low2_counts (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hL:(lows P S).card=2):
      (fullSet P S).card=0 ∧
        ((balSet P S).card=6 ∧ (highSet P S).card=2 ∧
          2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u)≤2 ∨
         (balSet P S).card=8 ∧ (highSet P S).card=0 ∧
          2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u)≤8):=by
    classical
    have hL3 (u:Fin 18) (hu:u∈lows P S):(supp P S u).card=3:=by
      have hE2:((lows P S).erase u).card=1:=by rw [card_erase_of_mem hu,hL]
      obtain ⟨v,hv⟩:=card_pos.mp (show 0<((lows P S).erase u).card by omega)
      have hvL: v∈lows P S:=(mem_erase.mp hv).2
      have hne:u≠v:=(mem_erase.mp hv).1.symm
      have hu':u∉S:=(mem_sdiff.mp (mem_filter.mp hu).1).2
      have hv':v∉S:=(mem_sdiff.mp (mem_filter.mp hvL).1).2
      exact (low_pair_structure P hm.1 hn S hS hI u v hu' hv' hne ⟨support_positive P S hS hI hα u hu',(mem_filter.mp hu).2⟩
        ⟨support_positive P S hS hI hα v hv',(mem_filter.mp hvL).2⟩).1
    have hH5 (v:Fin 18) (hv:v∈highSet P S):(supp P S v).card=5:=by
      obtain ⟨u,hu,_,he⟩:=high_complement_to_low P hm hn S hS hI hα v hv
      rw [hL3 u hu] at he
      exact he
    have hsumL:(∑ v∈lows P S,(supp P S v).card)=6:=by
      calc
        _=∑ v∈lows P S,(3:Nat):=Finset.sum_congr rfl hL3
        _=_:=by simp [hL]
    have hsumH:(∑ v∈highSet P S,(2*(supp P S v).card+2))=12*(highSet P S).card:=by
      calc
        _=∑ v∈highSet P S,(12:Nat):=Finset.sum_congr rfl (fun v hv=>by rw [hH5 v hv])
        _=_:=by simp [Nat.mul_comm]
    obtain ⟨heven,hbudget⟩:=low_budget P hm hn S hS hI hα
    obtain ⟨k,hk⟩:=heven
    have hcard:=category_card P S hS
    rw [hL,hk] at hcard
    rw [hsumL,hsumH,hk] at hbudget
    omega
  exact @low2_counts

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_low2_each_high :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (hE:Nat.card P.edgeSet≤46)
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (hL:(lows P S).card=2) (hH:(highSet P S).card=2), ∀ u∈lows P S, ∃! v,v∈highSet P S ∧ P.Adj u v := by
  intro supp lows extSet highSet
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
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
  have missing_has_outside : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (u:Fin 18) (hu:u∉S) (s:Fin 18) (hs:s∈S) (hna:¬P.Adj u s), ∃ v∉S,P.Adj u v ∧ P.Adj v s := @packed_missing_has_outside
  have high_unique_low : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S) (hu5:5≤(supp P S u).card) (hu7:(supp P S u).card≤7), ∃ v, v∉S ∧ (supp P S v).card≤3 ∧ P.Adj u v ∧
        (∀ w∉S,P.Adj u w→w=v) ∧ supp P S v=S\supp P S u := @packed_high_unique_low
  have countAdj_cross : ∀ (P:SimpleGraph (Fin 18)) (A B:Finset (Fin 18)), (∑ u∈A,countAdj P B u)=∑ v∈B,countAdj P A v := @packed_countAdj_cross
  have category_partition : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), lows P S∪balSet P S∪highSet P S∪fullSet P S=extSet S := @packed_category_partition
  have category_disjoint : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)), Disjoint (lows P S) (balSet P S) ∧
      Disjoint (lows P S∪balSet P S) (highSet P S) ∧
      Disjoint (lows P S∪balSet P S∪highSet P S) (fullSet P S) := @packed_category_disjoint
  have count_unique : ∀ (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18)
      (h:∃! v,v∈A ∧ P.Adj u v), countAdj P A u=1 := @packed_count_unique
  have count_none : ∀ (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18)
      (h:∀ v∈A,¬P.Adj u v), countAdj P A u=0 := @packed_count_none
  have low2_counts : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hL:(lows P S).card=2), (fullSet P S).card=0 ∧
        ((balSet P S).card=6 ∧ (highSet P S).card=2 ∧
          2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u)≤2 ∨
         (balSet P S).card=8 ∧ (highSet P S).card=0 ∧
          2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u)≤8) := @packed_low2_counts
  have low2_each_high (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hL:(lows P S).card=2) (hH:(highSet P S).card=2):
      ∀ u∈lows P S, ∃! v,v∈highSet P S ∧ P.Adj u v:=by
    classical
    let L:=lows P S
    let B:=balSet P S
    let H:=highSet P S
    let F:=fullSet P S
    obtain ⟨hF,hcase⟩:=low2_counts P hm hn hE S hS hI hα hL
    have hbudget:2*(∑ u∈L,countAdj P B u)+(∑ u∈L,countAdj P L u)≤2:=by
      rcases hcase with ⟨_,_,h⟩|⟨_,h,_⟩
      · exact h
      · omega
    have hL3 (u:Fin 18) (hu:u∈L):(supp P S u).card=3:=by
      have hE2:(L.erase u).card=1:=by rw [card_erase_of_mem hu];change (lows P S).card-1=1;omega
      obtain ⟨v,hv⟩:=card_pos.mp (show 0<(L.erase u).card by omega)
      have hvL:v∈L:=(mem_erase.mp hv).2
      have hne:u≠v:=(mem_erase.mp hv).1.symm
      have hu':u∉S:=(mem_sdiff.mp (mem_filter.mp hu).1).2
      have hv':v∉S:=(mem_sdiff.mp (mem_filter.mp hvL).1).2
      exact (low_pair_structure P hm.1 hn S hS hI u v hu' hv' hne ⟨support_positive P S hS hI hα u hu',(mem_filter.mp hu).2⟩
        ⟨support_positive P S hS hI hα v hv',(mem_filter.mp hvL).2⟩).1
    have hHighOne (v:Fin 18) (hv:v∈H):countAdj P L v=1:=by
      have hvS:v∉S:=(mem_sdiff.mp (mem_filter.mp hv).1).2
      obtain ⟨u,hu,hu3,hvu,huniq,_⟩:=high_unique_low P hm hn S hS hI hα v hvS (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
      exact count_unique P L v ⟨u,⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hu⟩,hu3⟩,hvu⟩,fun w hw=>huniq w (mem_sdiff.mp (mem_filter.mp hw.1).1).2 hw.2⟩
    have hCross:(∑ u∈L,countAdj P H u)=2:=by
      rw [countAdj_cross P L H]
      calc
        _=∑ v∈H,(1:Nat):=Finset.sum_congr rfl hHighOne
        _=_:=by simp [H,hH]
    have hpair (u:Fin 18) (hu:u∈L):∃ v,u≠v ∧ L={u,v}:=by
      have hE2:(L.erase u).card=1:=by rw [card_erase_of_mem hu];change (lows P S).card-1=1;omega
      obtain ⟨v,hv⟩:=card_eq_one.mp hE2
      have hne:u≠v:=by
        have hv':v∈L.erase u:=by rw [hv];simp
        exact (mem_erase.mp hv').1.symm
      exact ⟨v,hne,by rw [←hv,insert_erase hu]⟩
    have hpos (u:Fin 18) (hu:u∈L):1≤countAdj P H u:=by
      by_contra! h
      have hzero:countAdj P H u=0:=by omega
      have hnH:∀ v∈H,¬P.Adj u v:=by
        intro v hv ha
        have hv':v∈H.filter (P.Adj u):=mem_filter.mpr ⟨hv,ha⟩
        have hz:H.filter (P.Adj u)=∅:=card_eq_zero.mp hzero
        rw [hz] at hv'
        exact notMem_empty _ hv'
      have huS:u∉S:=(mem_sdiff.mp (mem_filter.mp hu).1).2
      have h3:=hL3 u hu
      have extBL (v:Fin 18) (hv:v∉S) (ha:P.Adj u v):v∈B∪L:=by
        have he:v∈extSet S:=mem_sdiff.mpr ⟨mem_univ _,hv⟩
        rw [←category_partition P S hS] at he
        rcases mem_union.mp he with he|he
        · rcases mem_union.mp he with he|he
          · rcases mem_union.mp he with he|he
            · exact mem_union_right _ he
            · exact mem_union_left _ he
          · exact (hnH v he ha).elim
        · have hz:fullSet P S=∅:=card_eq_zero.mp hF
          rw [hz] at he
          exact (notMem_empty _ he).elim
      have hproper:(supp P S u).card<S.card:=by omega
      obtain ⟨s,hs,hns⟩:=Finset.not_subset.mp (show ¬S⊆supp P S u from fun h=>(not_le_of_gt hproper) (card_le_card h))
      obtain ⟨v,hv,huv,hvs⟩:=missing_has_outside P hm S hI u huS s hs (fun ha=>hns (mem_filter.mpr ⟨hs,ha⟩))
      have hvBL:=extBL v hv huv
      have hv4:(supp P S v).card≤4:=by
        rcases mem_union.mp hvBL with h|h
        · exact le_of_eq (mem_filter.mp h).2
        · exact ((mem_filter.mp h).2).trans (by decide)
      have hd:Disjoint (supp P S u) (supp P S v):=exterior_disjoint P hm.1 S huv
      have hp2:(supp P S u∪supp P S v).card<S.card:=by rw [card_union_of_disjoint hd,hS,h3];omega
      obtain ⟨t,ht,hnt⟩:=Finset.not_subset.mp (show ¬S⊆supp P S u∪supp P S v from fun h=>(not_le_of_gt hp2) (card_le_card h))
      obtain ⟨w,hw,huw,hwt⟩:=missing_has_outside P hm S hI u huS t ht (fun ha=>hnt (mem_union_left _ (mem_filter.mpr ⟨ht,ha⟩)))
      have hwBL:=extBL w hw huw
      have hvw:v≠w:=by intro he;subst w;exact hnt (mem_union_right _ (mem_filter.mpr ⟨ht,hwt⟩))
      have hsub:({v,w}:Finset (Fin 18))⊆(B∪L).filter (P.Adj u):=by
        intro x hx;rcases mem_insert.mp hx with rfl|hx
        · exact mem_filter.mpr ⟨hvBL,huv⟩
        · rw [mem_singleton.mp hx];exact mem_filter.mpr ⟨hwBL,huw⟩
      have h2:=card_le_card hsub
      have hdBL:Disjoint B L:=(category_disjoint P S).1.symm
      rw [card_insert_of_notMem (by simpa using hvw),card_singleton,filter_union,
        card_union_of_disjoint (hdBL.mono (filter_subset _ _) (filter_subset _ _))] at h2
      change 2≤countAdj P B u+countAdj P L u at h2
      have hX:countAdj P B u≤∑ x∈L,countAdj P B x:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) hu
      obtain ⟨z,huz,hLpair⟩:=hpair u hu
      have hLL:countAdj P L u=countAdj P L z:=by
        have hz:z∈L:=by rw [hLpair];simp
        by_cases ha:P.Adj u z
        · have hu1:=count_unique P L u ⟨z,⟨hz,ha⟩,fun w hw=>by
            have hm:=hw.1
            rw [hLpair] at hm
            rcases mem_insert.mp hm with rfl|hh
            · exact (hw.2.ne rfl).elim
            · exact mem_singleton.mp hh⟩
          have hz1:=count_unique P L z ⟨u,⟨hu,ha.symm⟩,fun w hw=>by
            have hm:=hw.1
            rw [hLpair] at hm
            rcases mem_insert.mp hm with rfl|hh
            · rfl
            · have he:w=z:=mem_singleton.mp hh
              subst w
              exact (hw.2.ne rfl).elim⟩
          omega
        · have ha':¬P.Adj z u:=fun he=>ha he.symm
          have hu0:=count_none P L u (fun w hw=>by
            rw [hLpair] at hw
            rcases mem_insert.mp hw with rfl|hh
            · exact P.irrefl
            · rw [mem_singleton.mp hh];exact ha)
          have hz0:=count_none P L z (fun w hw=>by
            rw [hLpair] at hw
            rcases mem_insert.mp hw with rfl|hh
            · exact ha'
            · rw [mem_singleton.mp hh];exact P.irrefl)
          omega
      have hY:(∑ x∈L,countAdj P L x)=2*countAdj P L u:=by
        rw [show L={u,z} from hLpair,Finset.sum_insert (by simpa using huz),Finset.sum_singleton]

        rw [←hLpair,hLL]
        omega
      rw [hY] at hbudget
      omega
    intro u hu
    have hcu:=hpos u hu
    obtain ⟨v,hne,hLpair⟩:=hpair u hu
    have hv:v∈L:=by rw [hLpair];simp
    have hcv:=hpos v hv
    have hc: countAdj P H u+countAdj P H v=2:=by
      rw [hLpair,Finset.sum_insert (by simpa using hne),Finset.sum_singleton] at hCross
      exact hCross
    have h1:countAdj P H u=1:=by omega
    have he:(H.filter (P.Adj u)).card=1:=h1
    obtain ⟨w,hw⟩:=card_eq_one.mp he
    have hw':w∈H.filter (P.Adj u):=by rw [hw];simp
    refine ⟨w,mem_filter.mp hw',?_⟩
    intro z hz
    have hz':z∈H.filter (P.Adj u):=mem_filter.mpr hz
    rw [hw] at hz'
    exact mem_singleton.mp hz'
  exact @low2_each_high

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
theorem packed_low1_simplified :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (hE:Nat.card P.edgeSet≤46)
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (hL:(lows P S).card=1), (balSet P S).card=8 ∧ (highSet P S).card=1 ∧ (fullSet P S).card=0 ∧ Nat.card P.edgeSet=45 ∧
      (∀ u∈lows P S,2≤(supp P S u).card) ∧
      (∀ u∉S,∃! v,v∉S ∧ P.Adj u v) := by
  intro supp lows extSet balSet highSet fullSet
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  have matching_supports : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v)
      (hu:(S.filter (P.Adj u)).card=4) (hv:(S.filter (P.Adj v)).card=4), S.filter (P.Adj v)=S\S.filter (P.Adj u) := @packed_matching_supports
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
  have category_partition : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), lows P S∪balSet P S∪highSet P S∪fullSet P S=extSet S := @packed_category_partition
  have count_none : ∀ (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18)
      (h:∀ v∈A,¬P.Adj u v), countAdj P A u=0 := @packed_count_none
  have low_budget : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), Even (balSet P S).card ∧
      2*Nat.card P.edgeSet=
        2*(∑ u∈lows P S,(supp P S u).card)+9*(balSet P S).card+
        (∑ u∈highSet P S,(2*(supp P S u).card+2))+16*(fullSet P S).card+
        2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u) := @packed_low_budget
  have high_complement_to_low : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∈highSet P S), ∃ v∈lows P S,P.Adj u v ∧ (supp P S u).card=8-(supp P S v).card := @packed_high_complement_to_low
  have low1_case : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hL:(lows P S).card=1), (balSet P S).card=8 ∧ (highSet P S).card=1 ∧ (fullSet P S).card=0 ∧
        (∑ u∈lows P S,countAdj P (balSet P S) u)≤1 := @packed_low1_case
  have low_not_contained : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S), ¬supp P S u⊆supp P S v := @packed_low_not_contained
  have low_bal_nonadj : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S), ¬P.Adj u v := @packed_low_bal_nonadj
  have low_bal_zero : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), (∑ u∈lows P S,countAdj P (balSet P S) u)=0 := @packed_low_bal_zero
  have low1_simplified (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hL:(lows P S).card=1):
      (balSet P S).card=8 ∧ (highSet P S).card=1 ∧ (fullSet P S).card=0 ∧ Nat.card P.edgeSet=45 ∧
        (∀ u∈lows P S,2≤(supp P S u).card) ∧
        (∀ u∉S,∃! v,v∉S ∧ P.Adj u v):=by
    classical
    obtain ⟨hB,hH,hF,_⟩:=low1_case P hm hn hE S hS hI hα hL
    obtain ⟨u,huL⟩:=card_eq_one.mp hL
    obtain ⟨v,hvH⟩:=card_eq_one.mp hH
    have hu:u∉S:=(mem_sdiff.mp (mem_filter.mp (show u∈lows P S by rw [huL];simp)).1).2
    have hv:v∉S:=(mem_sdiff.mp (mem_filter.mp (show v∈highSet P S by rw [hvH];simp)).1).2
    have hVH:v∈highSet P S:=by rw [hvH];simp
    obtain ⟨w,hw,ha,hcomp⟩:=high_complement_to_low P hm hn S hS hI hα v hVH
    rw [huL] at hw
    have he:w=u:=mem_singleton.mp hw
    subst w
    obtain ⟨_,hbudget⟩:=low_budget P hm hn S hS hI hα
    have hz:=low_bal_zero P hm hn S hS hI hα
    have hzL:(∑ x∈lows P S,countAdj P (lows P S) x)=0:=by
      rw [huL,Finset.sum_singleton]
      exact count_none P {u} u (fun x hx=>by rw [mem_singleton.mp hx];exact P.irrefl)
    rw [hB,hF,hz,hzL,huL,hvH,Finset.sum_singleton,Finset.sum_singleton,hcomp] at hbudget
    have hule: (supp P S u).card≤8:=by rw [←hS];exact card_le_card (filter_subset _ _)
    have hE45:Nat.card P.edgeSet=45:=by omega
    refine ⟨hB,hH,hF,hE45,?_,?_⟩
    · intro x hx
      have hxU:x=u:=by rw [huL] at hx;exact mem_singleton.mp hx
      subst x
      have hpos:=support_positive P S hS hI hα u hu
      by_contra! h
      have h1:(supp P S u).card=1:=by omega
      obtain ⟨s,hs⟩:=card_eq_one.mp h1
      obtain ⟨b,hb⟩:=card_pos.mp (show 0<(balSet P S).card by omega)
      have hb4:(supp P S b).card=4:=(mem_filter.mp hb).2
      have hbS:b∉S:=(mem_sdiff.mp (mem_filter.mp hb).1).2
      obtain ⟨c,hc,hcU⟩:=balanced_partner P hm hn S hS hI hα b hbS hb4
      have hcB:c∈balSet P S:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hc.1⟩,hc.2.1⟩
      have hcbc:supp P S c=S\supp P S b:=matching_supports P hm.1 S hS hc.2.2 hb4 hc.2.1
      have huLow:u∈lows P S:=by rw [huL];simp
      by_cases hsb:s∈supp P S b
      · apply low_not_contained P hm.1 hn S hS hI hα u b huLow hb
        rw [hs]
        exact singleton_subset_iff.mpr hsb
      · apply low_not_contained P hm.1 hn S hS hI hα u c huLow hcB
        rw [hs,hcbc]
        exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_filter.mp (show s∈supp P S u by rw [hs];simp)).1,hsb⟩)
    · intro z hz
      have hzT:z∈extSet S:=mem_sdiff.mpr ⟨mem_univ _,hz⟩
      rw [←category_partition P S hS] at hzT
      rcases mem_union.mp hzT with hzT|hzT
      · rcases mem_union.mp hzT with hzT|hzT
        · rcases mem_union.mp hzT with hzL|hzB
          · rw [huL] at hzL
            have he:z=u:=mem_singleton.mp hzL
            subst z
            refine ⟨v,⟨hv,ha.symm⟩,?_⟩
            intro t ⟨ht,hat⟩
            have htT:t∈extSet S:=mem_sdiff.mpr ⟨mem_univ _,ht⟩
            rw [←category_partition P S hS] at htT
            rcases mem_union.mp htT with htT|htT
            · rcases mem_union.mp htT with htT|htT
              · rcases mem_union.mp htT with htL|htB
                · rw [huL] at htL
                  exact (hat.ne (mem_singleton.mp htL).symm).elim
                · exact (low_bal_nonadj P hm hn S hS hI hα u t (by rw [huL];simp) htB hat).elim
              · rw [hvH] at htT;exact mem_singleton.mp htT
            · rw [card_eq_zero.mp hF] at htT;exact (notMem_empty _ htT).elim
          · obtain ⟨p,⟨hp,hp4,ha'⟩,huniq⟩:=balanced_partner P hm hn S hS hI hα z hz (mem_filter.mp hzB).2
            refine ⟨p,⟨hp,ha'⟩,?_⟩
            intro t ⟨ht,hat⟩
            have htT:t∈extSet S:=mem_sdiff.mpr ⟨mem_univ _,ht⟩
            rw [←category_partition P S hS] at htT
            rcases mem_union.mp htT with htT|htT
            · rcases mem_union.mp htT with htT|htT
              · rcases mem_union.mp htT with htL|htB
                · exact (low_bal_nonadj P hm hn S hS hI hα t z htL hzB hat.symm).elim
                · exact huniq t ⟨ht,(mem_filter.mp htB).2,hat⟩
              · have H:=adjacent_support_sum P hm.1 S hS hat
                have hz4:(supp P S z).card=4:=(mem_filter.mp hzB).2
                have ht5:5≤(supp P S t).card:=(mem_filter.mp htT).2.1
                omega
            · rw [card_eq_zero.mp hF] at htT;exact (notMem_empty _ htT).elim
        · obtain ⟨p,hp,hp3,hap,huniq,_⟩:=high_unique_low P hm hn S hS hI hα z hz (mem_filter.mp hzT).2.1 (mem_filter.mp hzT).2.2
          exact ⟨p,⟨hp,hap⟩,fun t ht=>huniq t ht.1 ht.2⟩
      · rw [card_eq_zero.mp hF] at hzT;exact (notMem_empty _ hzT).elim
  exact @low1_simplified

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_low2_simplified :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (hE:Nat.card P.edgeSet≤46)
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (hL:(lows P S).card=2), (balSet P S).card=6 ∧ (highSet P S).card=2 ∧ (fullSet P S).card=0 ∧ Nat.card P.edgeSet=46 ∧
      (∀ u∈lows P S,∃! v,v∈highSet P S ∧ P.Adj u v) ∧
      (∀ u∈lows P S,∀ v∈lows P S,u≠v→P.Adj u v) := by
  intro supp lows extSet balSet highSet fullSet
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  have maximal_common : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y), ∃ z,P.Adj x z ∧ P.Adj y z := @packed_maximal_common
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
  have missing_has_outside : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (u:Fin 18) (hu:u∉S) (s:Fin 18) (hs:s∈S) (hna:¬P.Adj u s), ∃ v∉S,P.Adj u v ∧ P.Adj v s := @packed_missing_has_outside
  have high_unique_low : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u:Fin 18) (hu:u∉S) (hu5:5≤(supp P S u).card) (hu7:(supp P S u).card≤7), ∃ v, v∉S ∧ (supp P S v).card≤3 ∧ P.Adj u v ∧
        (∀ w∉S,P.Adj u w→w=v) ∧ supp P S v=S\supp P S u := @packed_high_unique_low
  have category_partition : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), lows P S∪balSet P S∪highSet P S∪fullSet P S=extSet S := @packed_category_partition
  have count_unique : ∀ (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18)
      (h:∃! v,v∈A ∧ P.Adj u v), countAdj P A u=1 := @packed_count_unique
  have low_budget : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), Even (balSet P S).card ∧
      2*Nat.card P.edgeSet=
        2*(∑ u∈lows P S,(supp P S u).card)+9*(balSet P S).card+
        (∑ u∈highSet P S,(2*(supp P S u).card+2))+16*(fullSet P S).card+
        2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u) := @packed_low_budget
  have low2_counts : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hL:(lows P S).card=2), (fullSet P S).card=0 ∧
        ((balSet P S).card=6 ∧ (highSet P S).card=2 ∧
          2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u)≤2 ∨
         (balSet P S).card=8 ∧ (highSet P S).card=0 ∧
          2*(∑ u∈lows P S,countAdj P (balSet P S) u)+(∑ u∈lows P S,countAdj P (lows P S) u)≤8) := @packed_low2_counts
  have low2_each_high : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hL:(lows P S).card=2) (hH:(highSet P S).card=2), ∀ u∈lows P S, ∃! v,v∈highSet P S ∧ P.Adj u v := @packed_low2_each_high
  have low_bal_nonadj : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S), ¬P.Adj u v := @packed_low_bal_nonadj
  have low_bal_zero : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), (∑ u∈lows P S,countAdj P (balSet P S) u)=0 := @packed_low_bal_zero
  have low2_simplified (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hL:(lows P S).card=2):
      (balSet P S).card=6 ∧ (highSet P S).card=2 ∧ (fullSet P S).card=0 ∧ Nat.card P.edgeSet=46 ∧
        (∀ u∈lows P S,∃! v,v∈highSet P S ∧ P.Adj u v) ∧
        (∀ u∈lows P S,∀ v∈lows P S,u≠v→P.Adj u v):=by
    classical
    obtain ⟨hF,hcase⟩:=low2_counts P hm hn hE S hS hI hα hL
    obtain ⟨u,hu⟩:=card_pos.mp (show 0<(lows P S).card by omega)
    have hE2:((lows P S).erase u).card=1:=by rw [card_erase_of_mem hu,hL]
    obtain ⟨v,hvE⟩:=card_eq_one.mp hE2
    have hv':v∈(lows P S).erase u:=by rw [hvE];simp
    have hv:= (mem_erase.mp hv').2
    have hne:u≠v:=(mem_erase.mp hv').1.symm
    have hpair:lows P S={u,v}:=by rw [←hvE,insert_erase hu]
    have huS:u∉S:=(mem_sdiff.mp (mem_filter.mp hu).1).2
    have hvS:v∉S:=(mem_sdiff.mp (mem_filter.mp hv).1).2
    obtain ⟨hu3,hv3,hd⟩:=low_pair_structure P hm.1 hn S hS hI u v huS hvS hne
      ⟨support_positive P S hS hI hα u huS,(mem_filter.mp hu).2⟩
      ⟨support_positive P S hS hI hα v hvS,(mem_filter.mp hv).2⟩
    change (supp P S u).card=3 at hu3
    change (supp P S v).card=3 at hv3
    change Disjoint (supp P S u) (supp P S v) at hd
    have extLH (x y:Fin 18) (hx:x∈lows P S) (hy:y∉S) (ha:P.Adj x y):
        y∈lows P S ∨ y∈highSet P S:=by
      have hey:y∈extSet S:=mem_sdiff.mpr ⟨mem_univ _,hy⟩
      rw [←category_partition P S hS] at hey
      rcases mem_union.mp hey with h|h
      · rcases mem_union.mp h with h|h
        · rcases mem_union.mp h with h|h
          · exact Or.inl h
          · exact (low_bal_nonadj P hm hn S hS hI hα x y hx h ha).elim
        · exact Or.inr h
      · rw [card_eq_zero.mp hF] at h;exact (notMem_empty _ h).elim
    have hBH:(balSet P S).card=6 ∧ (highSet P S).card=2:=by
      rcases hcase with h|⟨_,hH,_⟩
      · exact ⟨h.1,h.2.1⟩
      · have hproper:(supp P S u∪supp P S v).card<S.card:=by rw [card_union_of_disjoint hd,hS,hu3,hv3];omega
        obtain ⟨t,ht,hnt⟩:=not_subset.mp (show ¬S⊆supp P S u∪supp P S v from fun h=>(not_le_of_gt hproper) (card_le_card h))
        obtain ⟨w,hw,huw,hwt⟩:=missing_has_outside P hm S hI u huS t ht (fun ha=>hnt (mem_union_left _ (mem_filter.mpr ⟨ht,ha⟩)))
        rcases extLH u w hu hw huw with h|h
        · rw [hpair] at h
          rcases mem_insert.mp h with rfl|h
          · exact (huw.ne rfl).elim
          · have he:w=v:=mem_singleton.mp h
            subst w
            exact (hnt (mem_union_right _ (mem_filter.mpr ⟨ht,hwt⟩))).elim
        · rw [card_eq_zero.mp hH] at h;exact (notMem_empty _ h).elim
    obtain ⟨hB,hH⟩:=hBH
    have huv:P.Adj u v:=by
      by_contra hna
      obtain ⟨w,huw,hvw⟩:=maximal_common P hm hne hna
      have hw:w∉S:=by
        intro hw
        exact disjoint_left.mp hd (mem_filter.mpr ⟨hw,huw⟩) (mem_filter.mpr ⟨hw,hvw⟩)
      rcases extLH u w hu hw huw with h|h
      · rw [hpair] at h
        rcases mem_insert.mp h with rfl|h
        · exact huw.ne rfl
        · have he:w=v:=mem_singleton.mp h
          subst w
          exact hvw.ne rfl
      · obtain ⟨t,_,_,_,huniq,_⟩:=high_unique_low P hm hn S hS hI hα w hw (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
        exact hne ((huniq u huS huw.symm).trans (huniq v hvS hvw.symm).symm)
    have hLadj:∀ x∈lows P S,∀ y∈lows P S,x≠y→P.Adj x y:=by
      intro x hx y hy hxy
      rw [hpair] at hx hy
      rcases mem_insert.mp hx with rfl|hx
      · rcases mem_insert.mp hy with rfl|hy
        · exact (hxy rfl).elim
        · rwa [mem_singleton.mp hy]
      · rw [mem_singleton.mp hx]
        rcases mem_insert.mp hy with rfl|hy
        · exact huv.symm
        · exact (hxy ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
    have hY:(∑ x∈lows P S,countAdj P (lows P S) x)=2:=by
      rw [hpair,Finset.sum_insert (by simpa using hne),Finset.sum_singleton]
      have hu1:countAdj P {u,v} u=1:=count_unique P {u,v} u ⟨v,⟨by simp,huv⟩,fun w hw=>by
        rcases mem_insert.mp hw.1 with rfl|h
        · exact (hw.2.ne rfl).elim
        · exact mem_singleton.mp h⟩
      have hv1:countAdj P {u,v} v=1:=count_unique P {u,v} v ⟨u,⟨by simp,huv.symm⟩,fun w hw=>by
        rcases mem_insert.mp hw.1 with rfl|h
        · rfl
        · have he:w=v:=mem_singleton.mp h
          subst w
          exact (hw.2.ne rfl).elim⟩
      rw [hu1,hv1]
    have hhigh (x:Fin 18) (hx:x∈highSet P S):(supp P S x).card=5:=by
      obtain ⟨y,hy,hy3,ha,_,hcomp⟩:=high_unique_low P hm hn S hS hI hα x (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
      have hyL:y∈lows P S:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hy⟩,hy3⟩
      rw [hpair] at hyL
      have hy3':(supp P S y).card=3:=by
        rcases mem_insert.mp hyL with rfl|h
        · exact hu3
        · rwa [mem_singleton.mp h]
      rw [hcomp,card_sdiff_of_subset (show supp P S x⊆S from filter_subset _ _),hS] at hy3'
      have hle:(supp P S x).card≤8:=by rw [←hS];exact card_le_card (filter_subset _ _)
      omega
    obtain ⟨_,hbudget⟩:=low_budget P hm hn S hS hI hα
    have hHS:(∑ x∈highSet P S,(2*(supp P S x).card+2))=24:=by
      calc
        _=∑ x∈highSet P S,(12:Nat):=Finset.sum_congr rfl (fun x hx=>by rw [hhigh x hx])
        _=_:=by simp [hH]
    have hLS:(∑ x∈lows P S,(supp P S x).card)=6:=by rw [hpair,Finset.sum_insert (by simpa using hne),Finset.sum_singleton,hu3,hv3]
    rw [hLS,hB,hHS,hF,low_bal_zero P hm hn S hS hI hα,hY] at hbudget
    exact ⟨hB,hH,hF,by omega,low2_each_high P hm hn hE S hS hI hα hL hH,hLadj⟩
  exact @low2_simplified

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_generalized_matching_index :
  ∀ (P Q:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hsub:Q≤P)
    (S:Finset (Fin 18)) (hS:S.card=8) (s₀:Fin 18) (hs₀:s₀∈S)
    (hmatch:∀ u∉S,∃! v,v∉S ∧ Q.Adj u v)
    (hc:∀ u v,u∉S→v∉S→Q.Adj u v→S.filter (P.Adj v)=S\S.filter (P.Adj u)), ∃ e:(Fin 5×Bool)↪Fin 18,
      (∀ i,e i∉S) ∧
      (∀ x∉S,∃ i,e i=x) ∧
      (∀ i j,Q.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2) ∧
      (∀ k:Fin 5,¬P.Adj s₀ (e (k,true))) ∧
      (∀ k:Fin 5,∀ x∈S,P.Adj x (e (k,false))↔¬P.Adj x (e (k,true))) := by
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have generalized_matching_index (P Q:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hsub:Q≤P)
      (S:Finset (Fin 18)) (hS:S.card=8) (s₀:Fin 18) (hs₀:s₀∈S)
      (hmatch:∀ u∉S,∃! v,v∉S ∧ Q.Adj u v)
      (hc:∀ u v,u∉S→v∉S→Q.Adj u v→S.filter (P.Adj v)=S\S.filter (P.Adj u)):
      ∃ e:(Fin 5×Bool)↪Fin 18,
        (∀ i,e i∉S) ∧
        (∀ x∉S,∃ i,e i=x) ∧
        (∀ i j,Q.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2) ∧
        (∀ k:Fin 5,¬P.Adj s₀ (e (k,true))) ∧
        (∀ k:Fin 5,∀ x∈S,P.Adj x (e (k,false))↔¬P.Adj x (e (k,true))) :=by
    classical
    let T:Finset (Fin 18):=univ\S
    have hT:T.card=10:=by rw [show T=univ\S from rfl,card_sdiff_of_subset (subset_univ S),hS];decide
    have hnot (x:T):x.val∉S:=(mem_sdiff.mp x.property).2
    let F:T→T:=fun x=>let v:=Classical.choose (hmatch x.val (hnot x)).exists
      ⟨v,mem_sdiff.mpr ⟨mem_univ _,(Classical.choose_spec (hmatch x.val (hnot x)).exists).1⟩⟩
    have hF (x:T):Q.Adj x.val (F x).val:=(Classical.choose_spec (hmatch x.val (hnot x)).exists).2
    have huniq (x y:T) (hy:Q.Adj x.val y.val):y=F x:=by
      apply Subtype.ext
      obtain ⟨z,hz,huz⟩:=(hmatch x.val (hnot x))
      exact (huz y.val ⟨hnot y,hy⟩).trans (huz (F x).val ⟨hnot (F x),hF x⟩).symm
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
    have hn: (univ:Finset T).card=10:=by simp [hT]
    have hsum:=card_union_of_disjoint hd
    rw [hu,hn,←hab] at hsum
    have hA:A.card=5:=by omega
    let a:Fin 5≃A:=Fintype.equivOfCardEq (by simp [hA])
    let X (k:Fin 5):T:=(a k).val
    have hXA (k:Fin 5):X k∈A:=(a k).property
    have hXinj:Function.Injective X:=fun i j he=>a.injective (Subtype.ext he)
    let G (k:Fin 5) (side:Bool):T:=
      if P.Adj s₀ (X k).val then (if side then F (X k) else X k)
      else (if side then X k else F (X k))
    have hGpair (k:Fin 5) (s:Bool):G k (!s)=F (G k s):=by
      cases s <;> by_cases h:P.Adj s₀ (X k).val <;> simp [G,h] <;> exact (hinv _).symm
    have hGclass (k:Fin 5) (s:Bool):G k s=X k ∨ G k s=F (X k):=by
      cases s <;> by_cases h:P.Adj s₀ (X k).val <;> simp [G,h]
    have hFXB (k:Fin 5):F (X k)∈B:=by
      rw [←hAB]
      exact mem_map.mpr ⟨X k,hXA k,rfl⟩
    have hsame (i j:Fin 5) (s t:Bool) (he:G i s=G j t):i=j:=by
      rcases hGclass i s with h1|h1 <;> rcases hGclass j t with h2|h2
      · exact hXinj (h1.symm.trans (he.trans h2))
      · exact (Finset.disjoint_left.mp hd (hXA i) ((h1.symm.trans (he.trans h2)).symm ▸ hFXB j)).elim
      · exact (Finset.disjoint_left.mp hd (hXA j) ((h2.symm.trans (he.symm.trans h1)).symm ▸ hFXB i)).elim
      · exact hXinj (hinv.injective (h1.symm.trans (he.trans h2)))
    have boolOther:∀ s t:Bool,s≠t→t=!s:=by decide
    have boolNe:∀ s:Bool,s≠!s:=by decide
    have hGinj:Function.Injective (fun x:Fin 5×Bool=>G x.1 x.2):=by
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
    let e:(Fin 5×Bool)↪Fin 18:=⟨fun i=>(G i.1 i.2).val,fun i j he=>hGinj (Subtype.ext he)⟩
    have hsurj:Function.Surjective (fun i:Fin 5×Bool=>G i.1 i.2):=by
      apply (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [hT]))).mp
      exact hGinj
    have hAdj (i j:Fin 5×Bool):Q.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2:=by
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
        change Q.Adj (G i s).val (G i (!s)).val
        rw [hGpair]
        exact hF _
    have hcomp (k:Fin 5) (x:Fin 18) (hx:x∈S):
        P.Adj x (e (k,false))↔¬P.Adj x (e (k,true)):=by
      have hh:=hc (e (k,true)) (e (k,false)) (hnot _) (hnot _) ((hAdj (k,true) (k,false)).mpr (by simp))
      have hm:(x∈S.filter (P.Adj (e (k,false))))↔x∈S\S.filter (P.Adj (e (k,true))):=by rw [hh]
      simpa [hx,P.adj_comm] using hm
    have hpos (k:Fin 5):¬P.Adj s₀ (e (k,true)):=by
      change ¬P.Adj s₀ (G k true).val
      by_cases h:P.Adj s₀ (X k).val
      · have hd:=exterior_disjoint P ht S (hsub (hF (X k)))
        simp only [G,if_pos h]
        intro ha
        exact Finset.disjoint_left.mp hd (mem_filter.mpr ⟨hs₀,h.symm⟩)
          (mem_filter.mpr ⟨hs₀,ha.symm⟩)
      · simpa [G,h] using h
    refine ⟨e,fun i=>hnot _,?_,hAdj,hpos,hcomp⟩
    intro x hx
    obtain ⟨i,hi⟩:=hsurj ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  exact @generalized_matching_index

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_low_actual_pair :
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (hE:Nat.card P.edgeSet≤46)
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (hLpos:1≤(lows P S).card), ∃ e:(Fin 5×Bool)↪Fin 18,
      (∀ i,e i∉S) ∧ (∀ x∉S,∃ i,e i=x) ∧
      (∀ i j,P.Adj (e i) (e j)↔
        (i.1=j.1 ∧ i.2≠j.2) ∨ (e i∈lows P S ∧ e j∈lows P S ∧ i≠j)) ∧
      (∃ s₀∈S,∀ k:Fin 5,¬P.Adj s₀ (e (k,true))) ∧
      (∀ k:Fin 5,∀ x∈S,P.Adj x (e (k,false))↔¬P.Adj x (e (k,true))) ∧
      (∀ k:Fin 5,2≤(supp P S (e (k,true))).card ∧ (supp P S (e (k,true))).card≤4) ∧
      (∀ k:Fin 5,e (k,false)∉lows P S) := by
  intro supp lows
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let highSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>5≤(supp P S u).card ∧ (supp P S u).card≤7
  let fullSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=8
  have matching_supports : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      (hS:S.card=8) {u v:Fin 18} (ha:P.Adj u v)
      (hu:(S.filter (P.Adj u)).card=4) (hv:(S.filter (P.Adj v)).card=4), S.filter (P.Adj v)=S\S.filter (P.Adj u) := @packed_matching_supports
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
  have low_card : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), (lows P S).card≤2 := @packed_low_card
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
  have category_partition : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hS:S.card=8), lows P S∪balSet P S∪highSet P S∪fullSet P S=extSet S := @packed_category_partition
  have low_bal_nonadj : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S), ¬P.Adj u v := @packed_low_bal_nonadj
  have low1_simplified : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hL:(lows P S).card=1), (balSet P S).card=8 ∧ (highSet P S).card=1 ∧ (fullSet P S).card=0 ∧ Nat.card P.edgeSet=45 ∧
        (∀ u∈lows P S,2≤(supp P S u).card) ∧
        (∀ u∉S,∃! v,v∉S ∧ P.Adj u v) := @packed_low1_simplified
  have low2_simplified : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hL:(lows P S).card=2), (balSet P S).card=6 ∧ (highSet P S).card=2 ∧ (fullSet P S).card=0 ∧ Nat.card P.edgeSet=46 ∧
        (∀ u∈lows P S,∃! v,v∈highSet P S ∧ P.Adj u v) ∧
        (∀ u∈lows P S,∀ v∈lows P S,u≠v→P.Adj u v) := @packed_low2_simplified
  have generalized_matching_index : ∀ (P Q:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hsub:Q≤P)
      (S:Finset (Fin 18)) (hS:S.card=8) (s₀:Fin 18) (hs₀:s₀∈S)
      (hmatch:∀ u∉S,∃! v,v∉S ∧ Q.Adj u v)
      (hc:∀ u v,u∉S→v∉S→Q.Adj u v→S.filter (P.Adj v)=S\S.filter (P.Adj u)), ∃ e:(Fin 5×Bool)↪Fin 18,
        (∀ i,e i∉S) ∧
        (∀ x∉S,∃ i,e i=x) ∧
        (∀ i j,Q.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2) ∧
        (∀ k:Fin 5,¬P.Adj s₀ (e (k,true))) ∧
        (∀ k:Fin 5,∀ x∈S,P.Adj x (e (k,false))↔¬P.Adj x (e (k,true))) := @packed_generalized_matching_index
  have low_actual_pair (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hLpos:1≤(lows P S).card):
      ∃ e:(Fin 5×Bool)↪Fin 18,
        (∀ i,e i∉S) ∧ (∀ x∉S,∃ i,e i=x) ∧
        (∀ i j,P.Adj (e i) (e j)↔
          (i.1=j.1 ∧ i.2≠j.2) ∨ (e i∈lows P S ∧ e j∈lows P S ∧ i≠j)) ∧
        (∃ s₀∈S,∀ k:Fin 5,¬P.Adj s₀ (e (k,true))) ∧
        (∀ k:Fin 5,∀ x∈S,P.Adj x (e (k,false))↔¬P.Adj x (e (k,true))) ∧
        (∀ k:Fin 5,2≤(supp P S (e (k,true))).card ∧ (supp P S (e (k,true))).card≤4) ∧
        (∀ k:Fin 5,e (k,false)∉lows P S):=by
    classical
    let L:=lows P S
    let B:=balSet P S
    let H:=highSet P S
    have hLc:=low_card P hm hn hE S hS hI hα
    have hL2:L.card≤2:=hLc
    have hcases:L.card=1 ∨ L.card=2:=by change (lows P S).card≤2 at hL2;change (lows P S).card=1∨(lows P S).card=2;omega
    have hF:(fullSet P S).card=0:=by
      rcases hcases with h|h
      · exact (low1_simplified P hm hn hE S hS hI hα h).2.2.1
      · exact (low2_simplified P hm hn hE S hS hI hα h).2.2.1
    have hLedge (u v:Fin 18) (hu:u∈L) (hv:v∈L) (hne:u≠v):P.Adj u v:=by
      rcases hcases with h|h
      · obtain ⟨x,hx⟩:=card_eq_one.mp h
        rw [hx] at hu hv
        exact (hne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim
      · exact (low2_simplified P hm hn hE S hS hI hα h).2.2.2.2.2 u hu v hv hne
    have hLlo (u:Fin 18) (hu:u∈L):2≤(supp P S u).card:=by
      rcases hcases with h|h
      · exact (low1_simplified P hm hn hE S hS hI hα h).2.2.2.2.1 u hu
      · have hE2:(L.erase u).card=1:=by rw [card_erase_of_mem hu,h]
        obtain ⟨v,hv⟩:=card_pos.mp (show 0<(L.erase u).card by omega)
        have huS:u∉S:=(mem_sdiff.mp (mem_filter.mp hu).1).2
        have hvL:v∈L:=(mem_erase.mp hv).2
        have hvS:v∉S:=(mem_sdiff.mp (mem_filter.mp hvL).1).2
        have hh:= (low_pair_structure P hm.1 hn S hS hI u v huS hvS (mem_erase.mp hv).1.symm
          ⟨support_positive P S hS hI hα u huS,(mem_filter.mp hu).2⟩
          ⟨support_positive P S hS hI hα v hvS,(mem_filter.mp hvL).2⟩).1
        exact by change 2≤(S.filter (P.Adj u)).card;omega
    let Q:SimpleGraph (Fin 18):={
      Adj:=fun u v=>P.Adj u v ∧ ¬(u∈L ∧ v∈L)
      symm:=⟨fun {u v} h=>⟨h.1.symm,fun h'=>h.2 ⟨h'.2,h'.1⟩⟩⟩
      loopless:=⟨fun u h=>P.irrefl h.1⟩}
    have hsub:Q≤P:=fun _ _ h=>h.1
    have hcat (u:Fin 18) (hu:u∉S):u∈L∨u∈B∨u∈H:=by
      have ht:u∈extSet S:=mem_sdiff.mpr ⟨mem_univ _,hu⟩
      rw [←category_partition P S hS] at ht
      rcases mem_union.mp ht with h|h
      · rcases mem_union.mp h with h|h
        · rcases mem_union.mp h with h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rw [card_eq_zero.mp hF] at h;exact (notMem_empty _ h).elim
    have hmatch (u:Fin 18) (hu:u∉S):∃! v,v∉S ∧ Q.Adj u v:=by
      rcases hcat u hu with huL|huB|huH
      · have hHP:∃! v,v∈H ∧ P.Adj u v:=by
          rcases hcases with h|h
          · have hh:=low1_simplified P hm hn hE S hS hI hα h
            obtain ⟨v,⟨hv,hav⟩,huniq⟩:=hh.2.2.2.2.2 u hu
            refine ⟨v,⟨?_,hav⟩,fun w hw=>huniq w ⟨(mem_sdiff.mp (mem_filter.mp hw.1).1).2,hw.2⟩⟩
            rcases hcat v hv with hvL|hvB|hvH
            · obtain ⟨z,hz⟩:=card_eq_one.mp h
              rw [hz] at huL hvL
              exact (hav.ne ((mem_singleton.mp huL).trans (mem_singleton.mp hvL).symm)).elim
            · exact (low_bal_nonadj P hm hn S hS hI hα u v huL hvB hav).elim
            · exact hvH
          · exact (low2_simplified P hm hn hE S hS hI hα h).2.2.2.2.1 u huL
        obtain ⟨v,⟨hv,hav⟩,huniq⟩:=hHP
        have hvL:v∉L:=by
          intro h
          have h3:(supp P S v).card≤3:=(mem_filter.mp h).2
          have h5:5≤(supp P S v).card:=(mem_filter.mp hv).2.1
          omega
        refine ⟨v,⟨(mem_sdiff.mp (mem_filter.mp hv).1).2,⟨hav,fun h=>hvL h.2⟩⟩,?_⟩
        intro w ⟨hw,ha⟩
        rcases hcat w hw with hwL|hwB|hwH
        · exact (ha.2 ⟨huL,hwL⟩).elim
        · exact (low_bal_nonadj P hm hn S hS hI hα u w huL hwB ha.1).elim
        · exact huniq w ⟨hwH,ha.1⟩
      · obtain ⟨v,⟨hv,hv4,hav⟩,huniq⟩:=balanced_partner P hm hn S hS hI hα u hu (mem_filter.mp huB).2
        have huL:u∉L:=by intro h;have h3:(supp P S u).card≤3:=(mem_filter.mp h).2;have h4:(supp P S u).card=4:=(mem_filter.mp huB).2;omega
        refine ⟨v,⟨hv,⟨hav,fun h=>huL h.1⟩⟩,?_⟩
        intro w ⟨hw,ha⟩
        rcases hcat w hw with hwL|hwB|hwH
        · exact (low_bal_nonadj P hm hn S hS hI hα w u hwL huB ha.1.symm).elim
        · exact huniq w ⟨hw,(mem_filter.mp hwB).2,ha.1⟩
        · have hh:=adjacent_support_sum P hm.1 S hS ha.1
          have h4:(supp P S u).card=4:=(mem_filter.mp huB).2
          have h5:5≤(supp P S w).card:=(mem_filter.mp hwH).2.1
          omega
      · obtain ⟨v,hv,hv3,hav,huniq,_⟩:=high_unique_low P hm hn S hS hI hα u hu (mem_filter.mp huH).2.1 (mem_filter.mp huH).2.2
        have huL:u∉L:=by intro h;have h3:(supp P S u).card≤3:=(mem_filter.mp h).2;have h5:5≤(supp P S u).card:=(mem_filter.mp huH).2.1;omega
        exact ⟨v,⟨hv,⟨hav,fun h=>huL h.1⟩⟩,fun w hw=>huniq w hw.1 hw.2.1⟩
    have hc (u v:Fin 18) (hu:u∉S) (hv:v∉S) (ha:Q.Adj u v):
        S.filter (P.Adj v)=S\S.filter (P.Adj u):=by
      rcases hcat u hu with huL|huB|huH
      · rcases hcat v hv with hvL|hvB|hvH
        · exact (ha.2 ⟨huL,hvL⟩).elim
        · exact (low_bal_nonadj P hm hn S hS hI hα u v huL hvB ha.1).elim
        · obtain ⟨x,hx,hx3,hvx,huniq,hcomp⟩:=high_unique_low P hm hn S hS hI hα v hv (mem_filter.mp hvH).2.1 (mem_filter.mp hvH).2.2
          have he:u=x:=huniq u hu ha.1.symm
          subst x
          change supp P S u=S\supp P S v at hcomp
          change supp P S v=S\supp P S u
          rw [hcomp,Finset.sdiff_sdiff_eq_self (show supp P S v⊆S from filter_subset _ _)]
      · rcases hcat v hv with hvL|hvB|hvH
        · exact (low_bal_nonadj P hm hn S hS hI hα v u hvL huB ha.1.symm).elim
        · exact matching_supports P hm.1 S hS ha.1 (mem_filter.mp huB).2 (mem_filter.mp hvB).2
        · have hh:=adjacent_support_sum P hm.1 S hS ha.1
          have h4:(supp P S u).card=4:=(mem_filter.mp huB).2
          have h5:5≤(supp P S v).card:=(mem_filter.mp hvH).2.1
          omega
      · obtain ⟨x,hx,hx3,hux,huniq,hcomp⟩:=high_unique_low P hm hn S hS hI hα u hu (mem_filter.mp huH).2.1 (mem_filter.mp huH).2.2
        rwa [huniq v hv ha.1]
    have huCard:(L.biUnion (supp P S)).card≤6:=by
      calc
        _≤∑ u∈L,(supp P S u).card:=card_biUnion_le
        _≤∑ _∈L,(3:Nat):=Finset.sum_le_sum fun u hu=>(mem_filter.mp hu).2
        _=L.card*3:=by simp
        _≤6:=by omega
    obtain ⟨s₀,hs₀,hs₀n⟩:=not_subset.mp (show ¬S⊆L.biUnion (supp P S) from fun h=>by have :=card_le_card h;omega)
    have hs₀L (u:Fin 18) (hu:u∈L):¬P.Adj s₀ u:=fun ha=>hs₀n (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hs₀,ha.symm⟩⟩)
    obtain ⟨e,heS,heall,heAdj,hezero,hecomp⟩:=generalized_matching_index P Q hm.1 hsub S hS s₀ hs₀ hmatch hc
    have hf (k:Fin 5):e (k,false)∉L:=fun h=>((hecomp k s₀ hs₀).mpr (hezero k)) |> hs₀L _ h
    refine ⟨e,heS,heall,?_,⟨s₀,hs₀,hezero⟩,hecomp,?_,hf⟩
    · intro i j
      constructor
      · intro h
        by_cases hL:e i∈L∧e j∈L
        · exact Or.inr ⟨hL.1,hL.2,fun he=>h.ne (congrArg e he)⟩
        · exact Or.inl ((heAdj _ _).mp ⟨h,hL⟩)
      · rintro (h|⟨hi,hj,hne⟩)
        · exact hsub ((heAdj _ _).mpr h)
        · exact hLedge _ _ hi hj (fun he=>hne (e.injective he))
    · intro k
      have hnoHigh:e (k,true)∉H:=by
        intro h
        obtain ⟨v,hv,hv3,ha,huniq,_⟩:=high_unique_low P hm hn S hS hI hα (e (k,true)) (heS _) (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
        have he:e (k,false)=v:=huniq _ (heS _) (hsub ((heAdj _ _).mpr (by simp)))
        exact hf k (he.symm ▸ mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,hv3⟩)
      rcases hcat (e (k,true)) (heS _) with h|h|h
      · exact ⟨hLlo _ h,((mem_filter.mp h).2).trans (by decide)⟩
      · have he:(supp P S (e (k,true))).card=4:=(mem_filter.mp h).2
        omega
      · exact (hnoHigh h).elim
  exact @low_actual_pair

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_sort_fin5 :
  ∀ (w:Fin 5→Nat), ∃ e:Fin 5≃Fin 5,∀ i j,i≤j→w (e i)≤w (e j) := by
  have sort_fin5 (w:Fin 5→Nat):∃ e:Fin 5≃Fin 5,∀ i j,i≤j→w (e i)≤w (e j):=by
    classical
    let l:List (Fin 5):=(List.finRange 5).mergeSort (fun a b=>decide (w a≤w b))
    have hp:l.Perm (List.finRange 5):=List.mergeSort_perm _ _
    have hl:l.length=5:=hp.length_eq.trans (by simp)
    have hn:l.Nodup:=hp.nodup_iff.mpr (List.nodup_finRange _)
    have hs:l.Pairwise (fun a b=>w a≤w b):=(List.pairwise_mergeSort
        (le:=fun a b:Fin 5=>decide (w a≤w b))
        (fun a b c hab hbc=>decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b=>by rcases le_total (w a) (w b) with h|h <;> simp [h]) _).imp fun h=>of_decide_eq_true h
    let f:Fin 5→Fin 5:=fun i=>l[i.val]'(by omega)
    have hi:Function.Injective f:=fun i j h=>Fin.ext ((List.getElem_inj hn).mp h)
    refine ⟨Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩,?_⟩
    intro i j hij
    change w (f i)≤w (f j)
    rcases eq_or_lt_of_le hij with rfl|h
    · rfl
    · exact List.pairwise_iff_getElem.mp hs i.val j.val (by omega) (by omega) h
  exact @sort_fin5

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_lowAdj_bridge :
  let rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length
  let colEdge (cols:List Nat) (i j:Fin 18):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<8 then
      if b<8 then false
      else (cols[a]?.getD 0).testBit ((b-8)/2) == decide (b%2=0)
    else decide (a≠b ∧ (a-8)/2=(b-8)/2)
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let lowColEdge (L:List Nat) (i j:Fin 18):Bool:=
    colEdge L i j || decide (i ≠ j ∧ 8 ≤ i.val ∧ 8 ≤ j.val ∧ i.val % 2 = 0 ∧ j.val % 2 = 0 ∧
      (rowCount L ⟨(i.val-8)/2,by omega⟩)≤3 ∧ (rowCount L ⟨(j.val-8)/2,by omega⟩)≤3)
  ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (L:List Nat) (e:(Fin 5×Bool)↪Fin 18) (g:Fin 18→Fin 18)
    (gS:∀ i:Fin 18,i.val<8 → g i∈S)
    (gE:∀ i:Fin 18,¬ (i.val < 8) → g i=e (⟨(i.val-8)/2,by omega⟩,decide (i.val%2=0)))
    (hc:∀ (i:Fin 18),i.val<8→∀ k:Fin 5,(L[i.val]?.getD 0).testBit k.val=decide (P.Adj (g i) (e (k,true))))
    (heAdj:∀ i j,P.Adj (e i) (e j)↔
      (i.1=j.1 ∧ i.2≠j.2) ∨ (e i∈lows P S ∧ e j∈lows P S ∧ i≠j))
    (hecomp:∀ (k:Fin 5) (x:Fin 18),x∈S → (P.Adj x (e (k,false))↔¬P.Adj x (e (k,true))))
    (heNot:∀ k:Fin 5,e (k,false)∉lows P S)
    (hlowI:∀ k:Fin 5,e (k,true)∈lows P S↔rowCount L k≤3)
    (i j:Fin 18), lowColEdge L i j=true↔P.Adj (g i) (g j) := by
  intro rowCount colEdge supp lows lowColEdge
  have lowAdj_bridge (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (L:List Nat) (e:(Fin 5×Bool)↪Fin 18) (g:Fin 18→Fin 18)
      (gS:∀ i:Fin 18,i.val<8 → g i∈S)
      (gE:∀ i:Fin 18,¬ (i.val < 8) → g i=e (⟨(i.val-8)/2,by omega⟩,decide (i.val%2=0)))
      (hc:∀ (i:Fin 18),i.val<8→∀ k:Fin 5,(L[i.val]?.getD 0).testBit k.val=decide (P.Adj (g i) (e (k,true))))
      (heAdj:∀ i j,P.Adj (e i) (e j)↔
        (i.1=j.1 ∧ i.2≠j.2) ∨ (e i∈lows P S ∧ e j∈lows P S ∧ i≠j))
      (hecomp:∀ (k:Fin 5) (x:Fin 18),x∈S → (P.Adj x (e (k,false))↔¬P.Adj x (e (k,true))))
      (heNot:∀ k:Fin 5,e (k,false)∉lows P S)
      (hlowI:∀ k:Fin 5,e (k,true)∈lows P S↔rowCount L k≤3)
      (i j:Fin 18):lowColEdge L i j=true↔P.Adj (g i) (g j):=by
    classical
    have hor (i j:Fin 18) (hij:i.val≤j.val):lowColEdge L i j=true↔P.Adj (g i) (g j):=by
      unfold lowColEdge colEdge
      rw [min_eq_left hij,max_eq_right hij]
      by_cases hi:i.val<8 <;> by_cases hj:j.val<8
      · have h8:¬(8 ≤ i.val):=by omega
        simp only [hi,hj,if_true,h8,false_and,and_false,decide_false,Bool.or_false,Bool.false_eq_true,false_iff]
        intro ha
        exact hI (gS i hi) (gS j hj) ha.ne ha
      · have h8:¬(8 ≤ i.val):=by omega
        simp only [hi,hj,if_true,if_false,h8,false_and,and_false,decide_false,Bool.or_false]
        let k:Fin 5:=⟨(j.val-8)/2,by omega⟩
        change ((L[i.val]?.getD 0).testBit k.val == decide (j.val%2=0))=true↔P.Adj (g i) (g j)
        rw [hc i hi k,gE j hj]
        by_cases hp:j.val%2=0
        · simp [hp,k]
        · simp [hp,k,hecomp k (g i) (gS i hi)]
      · omega
      · simp only [hi,if_false,Bool.or_eq_true,decide_eq_true_eq]
        rw [gE i hi,gE j hj,heAdj]
        let ki:Fin 5:=⟨(i.val-8)/2,by omega⟩
        let kj:Fin 5:=⟨(j.val-8)/2,by omega⟩
        have hki:ki=kj↔(i.val-8)/2=(j.val-8)/2:=Fin.ext_iff
        have hlow (t:Fin 18) (ht:¬ (t.val < 8)):e (⟨(t.val-8)/2,by omega⟩,decide (t.val%2=0))∈lows P S↔
            t.val%2=0∧rowCount L ⟨(t.val-8)/2,by omega⟩≤3:=by
          by_cases hp:t.val%2=0
          · simp [hp,hlowI]
          · simp [hp,heNot]
        rw [hlow i hi,hlow j hj]
        have hgNe:(ki,decide (i.val%2=0))≠(kj,decide (j.val%2=0))↔i≠j:=by
          constructor
          · intro h he;subst j;exact h rfl
          · intro h he
            have hq:=congrArg (fun p:Fin 5×Bool=>p.1.val) he
            have hr:=congrArg Prod.snd he
            change (i.val-8)/2=(j.val-8)/2 at hq
            change decide (i.val%2=0)=decide (j.val%2=0) at hr
            have hrem:i.val%2=j.val%2:=by by_cases h1:i.val%2=0 <;> by_cases h2:j.val%2=0 <;> simp_all <;> omega
            exact h (Fin.ext (by omega))
        change (_∨_)↔((ki=kj∧_)∨(_∧_∧(ki,_)≠(kj,_)))
        rw [hgNe,hki]
        have h8i:8 ≤ i.val:=by omega
        have h8j:8 ≤ j.val:=by omega
        have hvalne:i.val≠j.val↔i≠j:=by exact not_congr Fin.ext_iff.symm
        rw [hvalne]
        have hside: (decide (i.val%2=0):Bool)≠decide (j.val%2=0) ↔ i.val%2≠j.val%2:=by
          by_cases h1:i.val%2=0 <;> by_cases h2:j.val%2=0 <;> simp_all <;> omega
        rw [hside]
        constructor
        · rintro (⟨hne,hq⟩|h)
          · exact Or.inl ⟨hq,fun he=>hne (Fin.ext (by omega))⟩
          · exact Or.inr (by tauto)
        · rintro (⟨hq,hr⟩|h)
          · exact Or.inl ⟨fun he=>hr (congrArg (fun t:Fin 18=>t.val%2) he),hq⟩
          · exact Or.inr (by tauto)
    rcases le_total i.val j.val with h|h
    · exact hor i j h
    · have he:lowColEdge L i j=lowColEdge L j i:=by simp only [lowColEdge,colEdge,min_comm,max_comm,ne_comm,and_comm,and_left_comm,and_assoc]
      rw [he,hor j i h,P.adj_comm]
  exact @lowAdj_bridge

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_encodeSwap_lt :
  let encode5 (p:Fin 5→Bool):Fin 32:=
    Fin.ofNat 32 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))
  ∀ (p:Fin 5→Bool) (i j:Fin 5) (hij:i<j) (hi:p i=false) (hj:p j=true), (encode5 (p ∘ Equiv.swap i j)).val<(encode5 p).val := by
  intro encode5
  have encodeSwap_lt (p:Fin 5→Bool) (i j:Fin 5) (hij:i<j) (hi:p i=false) (hj:p j=true):
      (encode5 (p ∘ Equiv.swap i j)).val<(encode5 p).val:=by decide +revert
  exact @encodeSwap_lt

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_encodeSwap_eq :
  let encode5 (p:Fin 5→Bool):Fin 32:=
    Fin.ofNat 32 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))
  ∀ (p:Fin 5→Bool) (i j:Fin 5) (h:p i=p j), encode5 (p ∘ Equiv.swap i j)=encode5 p := by
  intro encode5
  have encodeSwap_eq (p:Fin 5→Bool) (i j:Fin 5) (h:p i=p j):
      encode5 (p ∘ Equiv.swap i j)=encode5 p:=by decide +revert
  exact @encodeSwap_eq

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_weights_swap :
  ∀ (w:Fin 5→Nat) (i j:Fin 5) (h:w i=w j), w ∘ Equiv.swap i j=w := by
  have weights_swap (w:Fin 5→Nat) (i j:Fin 5) (h:w i=w j):w ∘ Equiv.swap i j=w:=by
    funext k
    by_cases hi:k=i
    · subst k;simp [h]
    · by_cases hj:k=j
      · subst k;simp [h]
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  exact @weights_swap

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_rank_bound :
  ∀ {X:Type} [DecidableEq X] (l:List X) (c:X→Nat)
    (hs:l.Pairwise (fun a b=>c a≤c b)) (k:Nat) (hk:k<l.length)
    (t:Nat) (T:Finset X) (hT:k<T.card) (hm:∀ x∈T,x∈l ∧ c x≤t), c l[k]≤t := by
  have rank_bound {X:Type} [DecidableEq X] (l:List X) (c:X→Nat)
      (hs:l.Pairwise (fun a b=>c a≤c b)) (k:Nat) (hk:k<l.length)
      (t:Nat) (T:Finset X) (hT:k<T.card) (hm:∀ x∈T,x∈l ∧ c x≤t) : c l[k]≤t:=by
    by_contra! h
    have hp (x:X) (hx:x∈T):l.idxOf x<k:=by
      have hmem: x∈l:=(hm x hx).1
      have hi:=List.idxOf_lt_length_iff.mpr hmem
      by_contra! hge
      have hh:c l[k]≤c x:=by
        rcases eq_or_lt_of_le hge with he|he
        · have heq:l[k]=x:=by subst k;exact List.getElem_idxOf hi
          rw [heq]
        · have hh:=List.pairwise_iff_getElem.mp hs k (l.idxOf x) hk hi he
          rwa [List.getElem_idxOf hi] at hh
      exact (not_le_of_gt h) (hh.trans (hm x hx).2)
    have hinj:Set.InjOn (fun x=>l.idxOf x) (T:Set X):=by
      intro x hx y hy he
      have hi:=List.idxOf_lt_length_iff.mpr (hm x hx).1
      have hj:=List.idxOf_lt_length_iff.mpr (hm y hy).1
      rw [←List.getElem_idxOf hi,←List.getElem_idxOf hj]
      congr
    have hc:=Finset.card_le_card_of_injOn (fun x=>l.idxOf x) (t:=Finset.range k) (fun x hx=>Finset.mem_range.mpr (hp x hx)) hinj
    rw [Finset.card_range] at hc
    omega
  exact @rank_bound

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_ordered_symCols :
  let encode5 (p:Fin 5→Bool):Fin 32:=
    Fin.ofNat 32 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))
  let symCode (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5) (s:Fin 18):Nat:=
    (encode5 (p s ∘ σ)).val
  let symList (S:Finset (Fin 18)) (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5):List (Fin 18):=
    S.toList.mergeSort (fun a b=>decide (symCode p σ a≤ symCode p σ b))
  ∀ (S:Finset (Fin 18)) (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5), (symList S p σ).Pairwise (fun a b=>symCode p σ a≤ symCode p σ b) := by
  intro encode5 symCode symList
  have ordered_symCols (S:Finset (Fin 18)) (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5):
      (symList S p σ).Pairwise (fun a b=>symCode p σ a≤ symCode p σ b):=
    (List.pairwise_mergeSort
      (le:=fun a b:Fin 18=>decide (symCode p σ a≤ symCode p σ b))
      (fun a b c hab hbc=>decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b=>by rcases le_total (symCode p σ a) (symCode p σ b) with h|h <;> simp [h]) _).imp
        (fun h=>of_decide_eq_true h)
  exact @ordered_symCols

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_choose_sym :
  let encode5 (p:Fin 5→Bool):Fin 32:=
    Fin.ofNat 32 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))
  let symCode (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5) (s:Fin 18):Nat:=
    (encode5 (p s ∘ σ)).val
  let symList (S:Finset (Fin 18)) (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5):List (Fin 18):=
    S.toList.mergeSort (fun a b=>decide (symCode p σ a≤ symCode p σ b))
  let symCols (S:Finset (Fin 18)) (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5):List Nat:=
    (symList S p σ).map (symCode p σ)
  let symGate (w:Fin 5→Nat) (a b:Nat):Prop:=
    ∀ i j:Fin 5,i<j→w i=w j→
      (a.testBit j.val=true→a.testBit i.val=true) ∧
      (a.testBit i.val=a.testBit j.val→b.testBit j.val=true→b.testBit i.val=true)
  ∀ (S:Finset (Fin 18)) (hS:S.card=8) (s₀:Fin 18) (hs₀:s₀∈S)
    (p:Fin 18→Fin 5→Bool) (hp:∀ i,p s₀ i=false) (w:Fin 5→Nat), ∃ σ:Fin 5≃Fin 5,
      (∀ i j,i≤j→w (σ i)≤w (σ j)) ∧
      symGate (fun i=>w (σ i)) ((symCols S p σ)[1]?.getD 0) ((symCols S p σ)[2]?.getD 0) := by
  intro encode5 symCode symList symCols symGate
  let symScore (S:Finset (Fin 18)) (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5):Nat:=
    32*((symCols S p σ)[1]?.getD 0)+(symCols S p σ)[2]?.getD 0
  have encode5_spec : ∀ (p:Fin 5→Bool) (i:Fin 5), (encode5 p).val.testBit i.val=p i := @packed_encode5_spec
  have encode5_zero : ∀ (p:Fin 5→Bool) (h:∀ i,p i=false), (encode5 p).val=0 := @packed_encode5_zero
  have sort_fin5 : ∀ (w:Fin 5→Nat), ∃ e:Fin 5≃Fin 5,∀ i j,i≤j→w (e i)≤w (e j) := @packed_sort_fin5
  have encodeSwap_lt : ∀ (p:Fin 5→Bool) (i j:Fin 5) (hij:i<j) (hi:p i=false) (hj:p j=true), (encode5 (p ∘ Equiv.swap i j)).val<(encode5 p).val := @packed_encodeSwap_lt
  have encodeSwap_eq : ∀ (p:Fin 5→Bool) (i j:Fin 5) (h:p i=p j), encode5 (p ∘ Equiv.swap i j)=encode5 p := @packed_encodeSwap_eq
  have weights_swap : ∀ (w:Fin 5→Nat) (i j:Fin 5) (h:w i=w j), w ∘ Equiv.swap i j=w := @packed_weights_swap
  have rank_bound : ∀ {X:Type} [DecidableEq X] (l:List X) (c:X→Nat)
      (hs:l.Pairwise (fun a b=>c a≤c b)) (k:Nat) (hk:k<l.length)
      (t:Nat) (T:Finset X) (hT:k<T.card) (hm:∀ x∈T,x∈l ∧ c x≤t), c l[k]≤t := @packed_rank_bound
  have ordered_symCols : ∀ (S:Finset (Fin 18)) (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5), (symList S p σ).Pairwise (fun a b=>symCode p σ a≤ symCode p σ b) := @packed_ordered_symCols
  have choose_sym (S:Finset (Fin 18)) (hS:S.card=8) (s₀:Fin 18) (hs₀:s₀∈S)
      (p:Fin 18→Fin 5→Bool) (hp:∀ i,p s₀ i=false) (w:Fin 5→Nat):
      ∃ σ:Fin 5≃Fin 5,
        (∀ i j,i≤j→w (σ i)≤w (σ j)) ∧
        symGate (fun i=>w (σ i)) ((symCols S p σ)[1]?.getD 0) ((symCols S p σ)[2]?.getD 0):=by
    classical
    let sorted (σ:Fin 5≃Fin 5):Prop:=∀ i j,i≤j→w (σ i)≤w (σ j)
    obtain ⟨σ0,hσ0⟩:=sort_fin5 w
    have hex:∃ n:Nat,∃ σ, sorted σ ∧ symScore S p σ=n:=⟨_,σ0,hσ0,rfl⟩
    obtain ⟨σ,hσ,hmin⟩:=Nat.find_spec hex
    have hmin' (τ:Fin 5≃Fin 5) (hτ:sorted τ):symScore S p σ≤ symScore S p τ:=by
      rw [hmin]
      exact Nat.find_min' hex ⟨τ,hτ,rfl⟩
    let l:=symList S p σ
    have hperm (τ:Fin 5≃Fin 5):(symList S p τ).Perm S.toList:=List.mergeSort_perm _ _
    have hlen (τ:Fin 5≃Fin 5):(symList S p τ).length=8:=(hperm τ).length_eq.trans (by simp [hS])
    have hmem (τ:Fin 5≃Fin 5) (u:Fin 18):u∈symList S p τ↔u∈S:=(hperm τ).mem_iff.trans Finset.mem_toList
    have hnodup:l.Nodup:=(hperm σ).nodup_iff.mpr S.nodup_toList
    have hl:l.length=8:=hlen σ
    let x₀:=l[0]'(by omega)
    let x₁:=l[1]'(by omega)
    let x₂:=l[2]'(by omega)
    have hx₀:x₀∈S:=(hmem σ _).mp (List.getElem_mem _)
    have hx₁:x₁∈S:=(hmem σ _).mp (List.getElem_mem _)
    have hx₂:x₂∈S:=(hmem σ _).mp (List.getElem_mem _)
    have h01:x₀≠x₁:=fun h=>by have hh:=(List.getElem_inj hnodup).mp h;omega
    have h02:x₀≠x₂:=fun h=>by have hh:=(List.getElem_inj hnodup).mp h;omega
    have h12:x₁≠x₂:=fun h=>by have hh:=(List.getElem_inj hnodup).mp h;omega
    have hzero:symCode p σ x₀=0:=by
      have h: symCode p σ s₀=0:=encode5_zero (p s₀ ∘ σ) (fun i=>hp (σ i))
      have hh:=rank_bound l (symCode p σ) (ordered_symCols S p σ) 0 (by omega) 0 {s₀} (by simp) (fun x hx=>by
        rw [mem_singleton.mp hx];exact ⟨(hmem σ _).mpr hs₀,le_of_eq h⟩)
      change symCode p σ x₀≤0 at hh
      omega
    have hbits0 (i:Fin 5):p x₀ (σ i)=false:=by
      have h:=encode5_spec (p x₀ ∘ σ) i
      change (symCode p σ x₀).testBit i.val=p x₀ (σ i) at h
      rw [hzero] at h
      simpa using h.symm
    have hval (τ:Fin 5≃Fin 5) (k:Nat) (hk:k<8):
        ((symCols S p τ)[k]?.getD 0)=symCode p τ ((symList S p τ)[k]'(by rw [hlen];exact hk)):=by
      have hl':(symCols S p τ).length=8:=by simp [symCols,hlen]
      rw [List.getElem?_eq_getElem (by omega: k<(symCols S p τ).length)]
      simp only [symCols,Option.getD_some,List.getElem_map]
    have hscore (τ:Fin 5≃Fin 5):symScore S p τ=
        32*symCode p τ ((symList S p τ)[1]'(by rw [hlen];decide))+
           symCode p τ ((symList S p τ)[2]'(by rw [hlen];decide)):=by
      unfold symScore
      rw [hval τ 1 (by decide),hval τ 2 (by decide)]
    refine ⟨σ,hσ,?_⟩
    unfold symGate
    rw [hval σ 1 (by decide),hval σ 2 (by decide)]
    intro i j hij hw
    change w (σ i)=w (σ j) at hw
    let π:=Equiv.swap i j
    let τ:=π.trans σ
    have hτ:sorted τ:=by
      have hh:=weights_swap (w ∘ σ) i j hw
      intro k m hkm
      have hk:=congrFun hh k
      have hm:=congrFun hh m
      change w (τ k)=w (σ k) at hk
      change w (τ m)=w (σ m) at hm
      rw [hk,hm]
      exact hσ _ _ hkm
    have hτzero:symCode p τ x₀=0:=encode5_zero (p x₀ ∘ τ) (fun k=>hbits0 (π k))
    let l':=symList S p τ
    have hl':l'.length=8:=hlen τ
    let a':=symCode p τ (l'[1]'(by omega))
    let b':=symCode p τ (l'[2]'(by omega))
    let a:=symCode p σ x₁
    let b:=symCode p σ x₂
    have ha'b':a'≤b':=List.pairwise_iff_getElem.mp (ordered_symCols S p τ) 1 2 (by rw [hlen];decide) (by rw [hlen];decide) (by decide)
    have hab:a≤b:=List.pairwise_iff_getElem.mp (ordered_symCols S p σ) 1 2 (by rw [hlen];decide) (by rw [hlen];decide) (by decide)
    have hbr:b<32:=(encode5 (p x₂ ∘ σ)).isLt
    have hb'r:b'<32:=(encode5 (p (l'[2]'(by omega)) ∘ τ)).isLt
    have hscorele:32*a+b≤32*a'+b':=by
      have hh:=hmin' τ hτ
      rw [hscore σ,hscore τ] at hh
      exact hh
    have hmin_a (x:Fin 18) (hx:x∈S) (hne:x₀≠x):a'≤ symCode p τ x:=by
      apply rank_bound l' (symCode p τ) (ordered_symCols S p τ) 1 (by omega) (symCode p τ x) {x₀,x} (by simp [hne])
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact ⟨(hmem τ _).mpr hx₀,by rw [hτzero];omega⟩
      · rw [mem_singleton.mp hy]
        exact ⟨(hmem τ _).mpr hx,le_rfl⟩
    have hmin_b:b' ≤ max (symCode p τ x₁) (symCode p τ x₂):=by
      apply rank_bound l' (symCode p τ) (ordered_symCols S p τ) 2 (by omega) _ {x₀,x₁,x₂} (by simp [h01,h02,h12])
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact ⟨(hmem τ _).mpr hx₀,by rw [hτzero];omega⟩
      · rcases mem_insert.mp hy with rfl|hy
        · exact ⟨(hmem τ _).mpr hx₁,le_max_left _ _⟩
        · rw [mem_singleton.mp hy]
          exact ⟨(hmem τ _).mpr hx₂,le_max_right _ _⟩
    have hspec (x:Fin 18) (k:Fin 5):(symCode p σ x).testBit k.val=p x (σ k):=encode5_spec (p x ∘ σ) k
    change (a.testBit j.val=true→a.testBit i.val=true) ∧
      (a.testBit i.val=a.testBit j.val→b.testBit j.val=true→b.testBit i.val=true)
    refine ⟨?_,?_⟩
    · intro hj
      by_contra! hi
      change (symCode p σ x₁).testBit j.val=true at hj
      have hi':(symCode p σ x₁).testBit i.val=false:=Bool.eq_false_of_not_eq_true hi
      clear hi
      rw [hspec] at hi' hj
      have hlt:symCode p τ x₁<a:=by
        change (encode5 ((p x₁ ∘ σ) ∘ Equiv.swap i j)).val<(encode5 (p x₁ ∘ σ)).val
        exact encodeSwap_lt (p x₁ ∘ σ) i j hij hi' hj
      have ha':=hmin_a x₁ hx₁ h01
      omega
    · intro he hj
      by_contra! hi
      change (symCode p σ x₁).testBit i.val=(symCode p σ x₁).testBit j.val at he
      change (symCode p σ x₂).testBit j.val=true at hj
      have hi':(symCode p σ x₂).testBit i.val=false:=Bool.eq_false_of_not_eq_true hi
      clear hi
      rw [hspec,hspec] at he
      rw [hspec] at hi' hj
      have haEq:symCode p τ x₁=a:=by
        change (encode5 ((p x₁ ∘ σ) ∘ Equiv.swap i j)).val=(encode5 (p x₁ ∘ σ)).val
        exact congrArg Fin.val (encodeSwap_eq (p x₁ ∘ σ) i j he)
      have hbLt:symCode p τ x₂<b:=by
        change (encode5 ((p x₂ ∘ σ) ∘ Equiv.swap i j)).val<(encode5 (p x₂ ∘ σ)).val
        exact encodeSwap_lt (p x₂ ∘ σ) i j hij hi' hj
      have hA:=hmin_a x₁ hx₁ h01
      have hB:=hmin_a x₂ hx₂ h02
      rw [haEq] at hA hmin_b
      omega
  exact @choose_sym

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_actual_balanced_sym_normalized :
  let rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length
  let colValid (L:List Nat):Bool:=decide ((∀ x∈L,31-x∉L) ∧ (∀ i j:Fin 5,i≠j→∃ x∈L,x.testBit i.val≠x.testBit j.val))
  let colEdge (cols:List Nat) (i j:Fin 18):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<8 then
      if b<8 then false
      else (cols[a]?.getD 0).testBit ((b-8)/2) == decide (b%2=0)
    else decide (a≠b ∧ (a-8)/2=(b-8)/2)
  let symGate (w:Fin 5→Nat) (a b:Nat):Prop:=
    ∀ i j:Fin 5,i<j→w i=w j→
      (a.testBit j.val=true→a.testBit i.val=true) ∧
      (a.testBit i.val=a.testBit j.val→b.testBit j.val=true→b.testBit i.val=true)
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (hE:Nat.card P.edgeSet≤46)
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card), ∃ (L:List Nat) (g:Fin 18↪Fin 18),L.length=8 ∧ L.Pairwise (·≤·) ∧ L.head?=some 0 ∧
      (∀ x∈L,x<31) ∧ (∀ i,rowCount L i=4) ∧ colValid L=true ∧
      symGate (fun _=>4) (L[1]?.getD 0) (L[2]?.getD 0) ∧
      (∀ i j,colEdge L i j=true↔P.Adj (g i) (g j)) := by
  intro rowCount colValid colEdge symGate
  let encode5 (p:Fin 5→Bool):Fin 32:=
    Fin.ofNat 32 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))
  let symCode (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5) (s:Fin 18):Nat:=
    (encode5 (p s ∘ σ)).val
  let symList (S:Finset (Fin 18)) (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5):List (Fin 18):=
    S.toList.mergeSort (fun a b=>decide (symCode p σ a≤ symCode p σ b))
  let symCols (S:Finset (Fin 18)) (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5):List Nat:=
    (symList S p σ).map (symCode p σ)
  have pair_embed : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18))) (u v:Fin 18)
      (hu:u∉S) (hv:v∉S) (hne:u≠v) (hnuv:¬P.Adj u v)
      (hlo:(S.filter (fun x=>P.Adj u x∨P.Adj v x)).card≤4), ∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j) := @packed_pair_embed
  have maximal_common : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y), ∃ z,P.Adj x z ∧ P.Adj y z := @packed_maximal_common
  have matching_case : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card), ∀ u∉S,(S.filter (P.Adj u)).card=4 ∧ ∃! v,v∉S ∧ P.Adj u v := @packed_matching_case
  have matching_index : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (S:Finset (Fin 18)) (hS:S.card=8) (s₀:Fin 18) (hs₀:s₀∈S)
      (hmatch:∀ u∉S,(S.filter (P.Adj u)).card=4 ∧ ∃! v,v∉S ∧ P.Adj u v), ∃ e:(Fin 5×Bool)↪Fin 18,
        (∀ i,e i∉S) ∧
        (∀ x∉S,∃ i,e i=x) ∧
        (∀ i j,P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2) ∧
        (∀ k:Fin 5,¬P.Adj s₀ (e (k,true))) ∧
        (∀ k:Fin 5,∀ x∈S,P.Adj x (e (k,false))↔¬P.Adj x (e (k,true))) := @packed_matching_index
  have encode5_spec : ∀ (p:Fin 5→Bool) (i:Fin 5), (encode5 p).val.testBit i.val=p i := @packed_encode5_spec
  have encode5_zero : ∀ (p:Fin 5→Bool) (h:∀ i,p i=false), (encode5 p).val=0 := @packed_encode5_zero
  have bit_complement : ∀ (x:Fin 32) (i:Fin 5), (31-x.val).testBit i.val=(!(x.val.testBit i.val)) := @packed_bit_complement
  have choose_sym : ∀ (S:Finset (Fin 18)) (hS:S.card=8) (s₀:Fin 18) (hs₀:s₀∈S)
      (p:Fin 18→Fin 5→Bool) (hp:∀ i,p s₀ i=false) (w:Fin 5→Nat), ∃ σ:Fin 5≃Fin 5,
        (∀ i j,i≤j→w (σ i)≤w (σ j)) ∧
        symGate (fun i=>w (σ i)) ((symCols S p σ)[1]?.getD 0) ((symCols S p σ)[2]?.getD 0) := @packed_choose_sym
  have actual_balanced_sym_normalized (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card):
      ∃ (L:List Nat) (g:Fin 18↪Fin 18),L.length=8 ∧ L.Pairwise (·≤·) ∧ L.head?=some 0 ∧
        (∀ x∈L,x<31) ∧ (∀ i,rowCount L i=4) ∧ colValid L=true ∧
        symGate (fun _=>4) (L[1]?.getD 0) (L[2]?.getD 0) ∧
        (∀ i j,colEdge L i j=true↔P.Adj (g i) (g j)):=by
    classical
    have hmatch:=matching_case P hm hn hE S hS hI hfour
    obtain ⟨s₀,hs₀⟩:=card_pos.mp (show 0<S.card by omega)
    obtain ⟨e0,heS0,heall0,heAdj0,hezero0,hecomp0⟩:=matching_index P hm.1 S hS s₀ hs₀ hmatch
    let p (x:Fin 18) (k:Fin 5):Bool:=decide (P.Adj x (e0 (k,true)))
    obtain ⟨σ,_,hsym⟩:=choose_sym S hS s₀ hs₀ p (fun i=>decide_eq_false (hezero0 i)) (fun _=>4)
    let e:(Fin 5×Bool)↪Fin 18:=⟨fun i=>e0 (σ i.1,i.2),fun i j hh=>by
      have hh:=e0.injective hh
      apply Prod.ext
      · exact σ.injective (congrArg Prod.fst hh)
      · exact (Prod.mk.inj hh).2⟩
    have heS (i:Fin 5×Bool):e i∉S:=heS0 _
    have heall (x:Fin 18) (hx:x∉S):∃ i,e i=x:=by
      obtain ⟨⟨k,b⟩,h⟩:=heall0 x hx
      refine ⟨(σ.symm k,b),?_⟩
      change e0 (σ (σ.symm k),b)=x
      simpa using h
    have heAdj (i j:Fin 5×Bool):P.Adj (e i) (e j)↔i.1=j.1 ∧ i.2≠j.2:=by
      rw [show e i=e0 (σ i.1,i.2) from rfl,show e j=e0 (σ j.1,j.2) from rfl,heAdj0]
      simp
    have hezero (k:Fin 5):¬P.Adj s₀ (e (k,true)):=hezero0 _
    have hecomp (k:Fin 5) (x:Fin 18) (hx:x∈S):P.Adj x (e (k,false))↔¬P.Adj x (e (k,true)):=hecomp0 _ x hx
    let code (u:Fin 18):Nat:=(encode5 (fun k=>decide (P.Adj u (e (k,true))))).val
    let l:=S.toList.mergeSort (fun a b=>decide (code a≤code b))
    let L:=l.map code
    have hp:l.Perm S.toList:=List.mergeSort_perm _ _
    have hl:l.length=8:=hp.length_eq.trans (by simp [hS])
    have hnL:l.Nodup:=hp.nodup_iff.mpr S.nodup_toList
    have hs (u:Fin 18):u∈l↔u∈S:=hp.mem_iff.trans Finset.mem_toList
    have hlen:L.length=8:=by simp [L,hl]
    have hsort:L.Pairwise (·≤·):=by
      apply List.pairwise_map.mpr
      apply (List.pairwise_mergeSort
        (le:=fun a b:Fin 18=>decide (code a≤code b))
        (fun a b c hab hbc=>decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b=>by rcases le_total (code a) (code b) with h|h <;> simp [h]) _).imp
      exact fun h=>of_decide_eq_true h
    have hbit (u:Fin 18) (k:Fin 5):(code u).testBit k.val=decide (P.Adj u (e (k,true))):=encode5_spec (fun k=>decide (P.Adj u (e (k,true)))) k
    have hrange:∀ x∈L,x<32:=by
      intro x hx;obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
      exact (encode5 (fun k=>decide (P.Adj u (e (k,true))))).isLt
    have hzero:0∈L:=by
      apply List.mem_map.mpr
      refine ⟨s₀,(hs s₀).mpr hs₀,?_⟩
      exact encode5_zero (fun i=>decide (P.Adj s₀ (e (i,true)))) (fun i=>decide_eq_false (hezero i))
    have hhead:L.head?=some 0:=by
      cases hL:L with
      | nil=>simp [hL] at hzero
      | cons a R=>
        rw [hL] at hzero hsort
        rcases List.mem_cons.mp hzero with h|h
        · subst a;rfl
        · have ha: a≤0:=(List.pairwise_cons.mp hsort).1 0 h
          have he:a=0:=by omega
          subst a;rfl
    have hbal (k:Fin 5):rowCount L k=4:=by
      unfold rowCount L
      rw [List.filter_map,List.length_map]
      have he':(fun u=> (code u).testBit k.val)=(fun u=>decide (P.Adj (e (k,true)) u)):=by
        funext u;rw [hbit];by_cases h:P.Adj u (e (k,true));simp [h,h.symm];have h':¬P.Adj (e (k,true)) u:=fun ha=>h ha.symm;simp [h,h']
      change (l.filter (fun u=>(code u).testBit k.val)).length=4
      rw [he',(hp.filter _).length_eq]
      have hL:(S.toList.filter (fun u=>decide (P.Adj (e (k,true)) u))).length=(S.filter (P.Adj (e (k,true)))).card:=by
        have heq:(S.toList.filter (fun u=>decide (P.Adj (e (k,true)) u))).toFinset=S.filter (P.Adj (e (k,true))):=by ext u;simp
        rw [←heq,List.toFinset_card_of_nodup ((S.nodup_toList).filter _)]
      rw [hL]
      exact (hmatch _ (heS _)).1
    have hcompl:∀ x∈L,31-x∉L:=by
      intro x hx hcx
      obtain ⟨u,hu,hux⟩:=List.mem_map.mp hx
      obtain ⟨w,hw,hwx⟩:=List.mem_map.mp hcx
      have huS: u∈S:=(hs u).mp hu
      have hwS: w∈S:=(hs w).mp hw
      have hne:u≠w:=by
        intro h
        subst w
        have H:x=31-x:=hux.symm.trans hwx
        have hx32:=hrange x hx
        omega
      have hna:¬P.Adj u w:=fun h=>hI huS hwS hne h
      obtain ⟨v,huv,hwv⟩:=maximal_common P hm hne hna
      have hvS:v∉S:=fun h=>hI huS h huv.ne huv
      obtain ⟨⟨k,t⟩,heq⟩:=heall v hvS
      subst v
      have hb0:(31-x).testBit k.val=(!x.testBit k.val):=bit_complement ⟨x,hrange x hx⟩ k
      have hb:(code w).testBit k.val=(!(code u).testBit k.val):=by rw [hwx,hux]; exact hb0
      rw [hbit,hbit] at hb
      cases t
      · have hh1:¬P.Adj u (e (k,true)):=(hecomp k u huS).mp huv
        have hh2:¬P.Adj w (e (k,true)):=(hecomp k w hwS).mp hwv
        simp [hh1,hh2] at hb
      · simp [huv,hwv] at hb
    have hhi:∀ x∈L,x<31:=by
      intro x hx
      have h:=hrange x hx
      by_contra! h'
      have he:x=31:=by omega
      subst x
      exact hcompl 31 hx (by simpa using hzero)
    have hdistinct:∀ i j:Fin 5,i≠j→∃ x∈L,x.testBit i.val≠x.testBit j.val:=by
      intro i j hij
      by_contra! h
      have heq:S.filter (P.Adj (e (i,true)))=S.filter (P.Adj (e (j,true))):=by
        ext u
        simp only [mem_filter]
        constructor <;> intro hu
        · refine ⟨hu.1,?_⟩
          have hh:=h (code u) (List.mem_map.mpr ⟨u,(hs u).mpr hu.1,rfl⟩)
          rw [hbit,hbit] at hh
          have hpos:P.Adj u (e (i,true)):=hu.2.symm
          simp [hpos] at hh
          exact hh.symm
        · refine ⟨hu.1,?_⟩
          have hh:=h (code u) (List.mem_map.mpr ⟨u,(hs u).mpr hu.1,rfl⟩)
          rw [hbit,hbit] at hh
          have hpos:P.Adj u (e (j,true)):=hu.2.symm
          simp [hpos] at hh
          exact hh.symm
      have hne:e (i,true)≠e (j,true):=fun h=>hij (congrArg Prod.fst (e.injective h))
      have hna:¬P.Adj (e (i,true)) (e (j,true)):=fun h=>hij ((heAdj _ _).mp h).1
      apply hn
      apply pair_embed P S hS hI _ _ (heS _) (heS _) hne hna
      have hF:S.filter (fun x=>P.Adj (e (i,true)) x∨P.Adj (e (j,true)) x)=
           (S.filter (P.Adj (e (i,true))))∪(S.filter (P.Adj (e (j,true)))):=by ext x;simp [and_or_left]
      rw [hF,heq,union_idempotent,(hmatch _ (heS _)).1]
    have hvalid:colValid L=true:=decide_eq_true ⟨hcompl,hdistinct⟩
    let g (i:Fin 18):Fin 18:=if hi:i.val<8 then l[i.val]'(by omega) else e (⟨(i.val-8)/2,by omega⟩,decide (i.val%2=0))
    have gS (i:Fin 18) (hi:i.val<8):g i∈S:=by
      simp only [g,dif_pos hi]
      exact (hs _).mp (List.getElem_mem _)
    have gNot (i:Fin 18) (hi:¬i.val<8):g i∉S:=by simp only [g,dif_neg hi];exact heS _
    have gi:Function.Injective g:=by
      intro i j he
      by_cases hi:i.val<8 <;> by_cases hj:j.val<8
      · simp only [g,dif_pos hi,dif_pos hj] at he
        apply Fin.ext
        exact (List.getElem_inj hnL).mp he
      · exact (gNot j hj (he ▸ gS i hi)).elim
      · exact (gNot i hi (he.symm ▸ gS j hj)).elim
      · simp only [g,dif_neg hi,dif_neg hj] at he
        have hh:=e.injective he
        have hq:=congrArg (fun p:Fin 5×Bool=>p.1.val) hh
        have hr:=congrArg Prod.snd hh
        change (i.val-8)/2=(j.val-8)/2 at hq
        change decide (i.val%2=0)=decide (j.val%2=0) at hr
        have hrem:i.val%2=j.val%2:=by
          by_cases hi':i.val%2=0 <;> by_cases hj':j.val%2=0 <;> simp_all <;> omega
        apply Fin.ext
        omega
    have hc (i:Fin 18) (hi:i.val<8) (k:Fin 5):
        (L[i.val]?.getD 0).testBit k.val=decide (P.Adj (g i) (e (k,true))) :=by
      rw [List.getElem?_eq_getElem (by omega : i.val<L.length)]
      simp only [Option.getD_some,L,List.getElem_map,g,dif_pos hi]
      exact hbit _ _
    have hAdjOrdered (i j:Fin 18) (hij:i.val≤j.val):colEdge L i j=true↔P.Adj (g i) (g j):=by
      unfold colEdge
      rw [min_eq_left hij,max_eq_right hij]
      by_cases hi:i.val<8 <;> by_cases hj:j.val<8
      · simp only [hi,hj,if_true,Bool.false_eq_true,false_iff]
        intro ha
        exact hI (gS i hi) (gS j hj) ha.ne ha
      · simp only [hi,hj,if_true,if_false]
        let k:Fin 5:=⟨(j.val-8)/2,by omega⟩
        change ((L[i.val]?.getD 0).testBit k.val == decide (j.val%2=0))=true↔P.Adj (g i) (g j)
        rw [hc i hi k]
        by_cases hp:j.val%2=0
        · simp [hp,g,hj,k]
        · simp [hp,g,hj,k,hecomp k (g i) (gS i hi)]
      · omega
      · simp only [hi,if_false,decide_eq_true_eq,g,dif_neg hi,dif_neg hj,heAdj]
        constructor <;> intro h
        · refine ⟨Fin.ext h.2,?_⟩
          intro hb
          have hq:=h.2
          have hrem:i.val%2=j.val%2:=by
            change decide (i.val%2=0)=decide (j.val%2=0) at hb
            by_cases h1:i.val%2=0 <;> by_cases h2:j.val%2=0 <;> simp_all <;> omega
          exact h.1 (by omega)
        · refine ⟨?_,congrArg Fin.val h.1⟩
          intro he
          exact h.2 (by rw [he])
    have hAdj (i j:Fin 18):colEdge L i j=true↔P.Adj (g i) (g j):=by
      rcases le_total i.val j.val with h|h
      · exact hAdjOrdered i j h
      · have he:colEdge L i j=colEdge L j i:=by simp only [colEdge,min_comm,max_comm]
        rw [he,hAdjOrdered j i h,P.adj_comm]
    exact ⟨L,⟨g,gi⟩,hlen,hsort,hhead,hhi,hbal,hvalid,hsym,hAdj⟩
  exact @actual_balanced_sym_normalized

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_actual_low_sym_normalized :
  let rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length
  let colValid (L:List Nat):Bool:=decide ((∀ x∈L,31-x∉L) ∧ (∀ i j:Fin 5,i≠j→∃ x∈L,x.testBit i.val≠x.testBit j.val))
  let colEdge (cols:List Nat) (i j:Fin 18):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<8 then
      if b<8 then false
      else (cols[a]?.getD 0).testBit ((b-8)/2) == decide (b%2=0)
    else decide (a≠b ∧ (a-8)/2=(b-8)/2)
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let lowColEdge (L:List Nat) (i j:Fin 18):Bool:=
    colEdge L i j || decide (i ≠ j ∧ 8 ≤ i.val ∧ 8 ≤ j.val ∧ i.val % 2 = 0 ∧ j.val % 2 = 0 ∧
      (rowCount L ⟨(i.val-8)/2,by omega⟩)≤3 ∧ (rowCount L ⟨(j.val-8)/2,by omega⟩)≤3)
  let lowValid (L:List Nat):Bool:=colValid L && decide (
    (∀ i j:Fin 5,i ≠ j→ rowCount L i≤3→ rowCount L j≤3→∀ x∈L,¬(x.testBit i.val=true ∧ x.testBit j.val=true)) ∧
    (∀ i j:Fin 5,rowCount L i≤3→ rowCount L j=4→
      (∃ x∈L,x.testBit i.val=true∧x.testBit j.val=true) ∧
      (∃ x∈L,x.testBit i.val=true∧x.testBit j.val=false)))
  let symGate (w:Fin 5→Nat) (a b:Nat):Prop:=
    ∀ i j:Fin 5,i<j→w i=w j→
      (a.testBit j.val=true→a.testBit i.val=true) ∧
      (a.testBit i.val=a.testBit j.val→b.testBit j.val=true→b.testBit i.val=true)
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (hE:Nat.card P.edgeSet≤46)
    (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
    (hLpos:1≤(lows P S).card), ∃ (L:List Nat) (g:Fin 18↪Fin 18),L.length=8 ∧ L.Pairwise (·≤·) ∧ L.head?=some 0 ∧
      (∀ x∈L,x<31) ∧
      ((∀ i,rowCount L i=if i=0 then 2 else 4) ∨
       (∀ i,rowCount L i=if i=0 then 3 else 4) ∨
       (∀ i,rowCount L i=if i.val<2 then 3 else 4)) ∧ lowValid L=true ∧
      symGate (rowCount L) (L[1]?.getD 0) (L[2]?.getD 0) ∧
      (∀ i j,lowColEdge L i j=true↔P.Adj (g i) (g j)) := by
  intro rowCount colValid colEdge supp lows lowColEdge lowValid symGate
  let encode5 (p:Fin 5→Bool):Fin 32:=
    Fin.ofNat 32 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))
  let extSet (S:Finset (Fin 18)):Finset (Fin 18):=univ\S
  let balSet (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(extSet S).filter fun u=>(supp P S u).card=4
  let symCode (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5) (s:Fin 18):Nat:=
    (encode5 (p s ∘ σ)).val
  let symList (S:Finset (Fin 18)) (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5):List (Fin 18):=
    S.toList.mergeSort (fun a b=>decide (symCode p σ a≤ symCode p σ b))
  let symCols (S:Finset (Fin 18)) (p:Fin 18→Fin 5→Bool) (σ:Fin 5≃Fin 5):List Nat:=
    (symList S p σ).map (symCode p σ)
  have pair_embed : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
      (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18))) (u v:Fin 18)
      (hu:u∉S) (hv:v∉S) (hne:u≠v) (hnuv:¬P.Adj u v)
      (hlo:(S.filter (fun x=>P.Adj u x∨P.Adj v x)).card≤4), ∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j) := @packed_pair_embed
  have maximal_common : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y), ∃ z,P.Adj x z ∧ P.Adj y z := @packed_maximal_common
  have exterior_disjoint : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3) (S:Finset (Fin 18))
      {u v:Fin 18} (ha:P.Adj u v), Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_exterior_disjoint
  have encode5_spec : ∀ (p:Fin 5→Bool) (i:Fin 5), (encode5 p).val.testBit i.val=p i := @packed_encode5_spec
  have encode5_zero : ∀ (p:Fin 5→Bool) (h:∀ i,p i=false), (encode5 p).val=0 := @packed_encode5_zero
  have bit_complement : ∀ (x:Fin 32) (i:Fin 5), (31-x.val).testBit i.val=(!(x.val.testBit i.val)) := @packed_bit_complement
  have low_pair_structure : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (u v:Fin 18) (hu:u∉S) (hv:v∉S) (hne:u≠v)
      (hlo:1≤(S.filter (P.Adj u)).card ∧ (S.filter (P.Adj u)).card≤3)
      (hlo':1≤(S.filter (P.Adj v)).card ∧ (S.filter (P.Adj v)).card≤3), (S.filter (P.Adj u)).card=3 ∧ (S.filter (P.Adj v)).card=3 ∧
        Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)) := @packed_low_pair_structure
  have low_card : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8), (lows P S).card≤2 := @packed_low_card
  have low_not_contained : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (u v:Fin 18) (hu:u∈lows P S) (hv:v∈balSet P S), ¬supp P S u⊆supp P S v := @packed_low_not_contained
  have low_actual_pair : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hLpos:1≤(lows P S).card), ∃ e:(Fin 5×Bool)↪Fin 18,
        (∀ i,e i∉S) ∧ (∀ x∉S,∃ i,e i=x) ∧
        (∀ i j,P.Adj (e i) (e j)↔
          (i.1=j.1 ∧ i.2≠j.2) ∨ (e i∈lows P S ∧ e j∈lows P S ∧ i≠j)) ∧
        (∃ s₀∈S,∀ k:Fin 5,¬P.Adj s₀ (e (k,true))) ∧
        (∀ k:Fin 5,∀ x∈S,P.Adj x (e (k,false))↔¬P.Adj x (e (k,true))) ∧
        (∀ k:Fin 5,2≤(supp P S (e (k,true))).card ∧ (supp P S (e (k,true))).card≤4) ∧
        (∀ k:Fin 5,e (k,false)∉lows P S) := @packed_low_actual_pair
  have lowAdj_bridge : ∀ (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (L:List Nat) (e:(Fin 5×Bool)↪Fin 18) (g:Fin 18→Fin 18)
      (gS:∀ i:Fin 18,i.val<8 → g i∈S)
      (gE:∀ i:Fin 18,¬ (i.val < 8) → g i=e (⟨(i.val-8)/2,by omega⟩,decide (i.val%2=0)))
      (hc:∀ (i:Fin 18),i.val<8→∀ k:Fin 5,(L[i.val]?.getD 0).testBit k.val=decide (P.Adj (g i) (e (k,true))))
      (heAdj:∀ i j,P.Adj (e i) (e j)↔
        (i.1=j.1 ∧ i.2≠j.2) ∨ (e i∈lows P S ∧ e j∈lows P S ∧ i≠j))
      (hecomp:∀ (k:Fin 5) (x:Fin 18),x∈S → (P.Adj x (e (k,false))↔¬P.Adj x (e (k,true))))
      (heNot:∀ k:Fin 5,e (k,false)∉lows P S)
      (hlowI:∀ k:Fin 5,e (k,true)∈lows P S↔rowCount L k≤3)
      (i j:Fin 18), lowColEdge L i j=true↔P.Adj (g i) (g j) := @packed_lowAdj_bridge
  have choose_sym : ∀ (S:Finset (Fin 18)) (hS:S.card=8) (s₀:Fin 18) (hs₀:s₀∈S)
      (p:Fin 18→Fin 5→Bool) (hp:∀ i,p s₀ i=false) (w:Fin 5→Nat), ∃ σ:Fin 5≃Fin 5,
        (∀ i j,i≤j→w (σ i)≤w (σ j)) ∧
        symGate (fun i=>w (σ i)) ((symCols S p σ)[1]?.getD 0) ((symCols S p σ)[2]?.getD 0) := @packed_choose_sym
  have actual_low_sym_normalized (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hLpos:1≤(lows P S).card):
      ∃ (L:List Nat) (g:Fin 18↪Fin 18),L.length=8 ∧ L.Pairwise (·≤·) ∧ L.head?=some 0 ∧
        (∀ x∈L,x<31) ∧
        ((∀ i,rowCount L i=if i=0 then 2 else 4) ∨
         (∀ i,rowCount L i=if i=0 then 3 else 4) ∨
         (∀ i,rowCount L i=if i.val<2 then 3 else 4)) ∧ lowValid L=true ∧
        symGate (rowCount L) (L[1]?.getD 0) (L[2]?.getD 0) ∧
        (∀ i j,lowColEdge L i j=true↔P.Adj (g i) (g j)):=by
    classical
    obtain ⟨e0,heS0,heall0,heAdj0,⟨s₀,hs₀,hezero0⟩,hecomp0,hecount0,heNot0⟩:=low_actual_pair P hm hn hE S hS hI hα hLpos
    let p (s:Fin 18) (k:Fin 5):Bool:=decide (P.Adj s (e0 (k,true)))
    obtain ⟨σ,hsortσ,hsym⟩:=choose_sym S hS s₀ hs₀ p (fun k=>decide_eq_false (hezero0 k)) (fun k=>(supp P S (e0 (k,true))).card)
    let e:(Fin 5×Bool)↪Fin 18:=⟨fun i=>e0 (σ i.1,i.2),fun i j hh=>by
      have hh:=e0.injective hh
      apply Prod.ext
      · exact σ.injective (congrArg Prod.fst hh)
      · exact (Prod.mk.inj hh).2⟩
    have heS (i:Fin 5×Bool):e i∉S:=heS0 _
    have heall (x:Fin 18) (hx:x∉S):∃ i,e i=x:=by
      obtain ⟨⟨k,b⟩,h⟩:=heall0 x hx
      refine ⟨(σ.symm k,b),?_⟩
      change e0 (σ (σ.symm k),b)=x
      simpa using h
    have heAdj (i j:Fin 5×Bool):P.Adj (e i) (e j)↔
        (i.1=j.1∧i.2≠j.2)∨(e i∈lows P S∧e j∈lows P S∧i≠j):=by
      rw [show e i=e0 (σ i.1,i.2) from rfl,show e j=e0 (σ j.1,j.2) from rfl,heAdj0]
      simp [Prod.ext_iff]
    have hezero (k:Fin 5):¬P.Adj s₀ (e (k,true)):=hezero0 _
    have hecomp (k:Fin 5) (x:Fin 18) (hx:x∈S):P.Adj x (e (k,false))↔¬P.Adj x (e (k,true)):=hecomp0 _ x hx
    have hecount (k:Fin 5):2≤(supp P S (e (k,true))).card ∧ (supp P S (e (k,true))).card≤4:=hecount0 _
    have heNot (k:Fin 5):e (k,false)∉lows P S:=heNot0 _
    have heSorted (i j:Fin 5) (h:i≤j):(supp P S (e (i,true))).card≤(supp P S (e (j,true))).card:=hsortσ _ _ h
    have hlowI (k:Fin 5):e (k,true)∈lows P S↔(supp P S (e (k,true))).card≤3:=by simp [lows,extSet,heS]
    let code (u:Fin 18):Nat:=(encode5 (fun k=>decide (P.Adj u (e (k,true))))).val
    let l:=S.toList.mergeSort (fun a b=>decide (code a≤code b))
    let L:=l.map code
    have hp:l.Perm S.toList:=List.mergeSort_perm _ _
    have hl:l.length=8:=hp.length_eq.trans (by simp [hS])
    have hnL:l.Nodup:=hp.nodup_iff.mpr S.nodup_toList
    have hs (u:Fin 18):u∈l↔u∈S:=hp.mem_iff.trans Finset.mem_toList
    have hlen:L.length=8:=by simp [L,hl]
    have hsort:L.Pairwise (·≤·):=by
      apply List.pairwise_map.mpr
      apply (List.pairwise_mergeSort
        (le:=fun a b:Fin 18=>decide (code a≤code b))
        (fun a b c hab hbc=>decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b=>by rcases le_total (code a) (code b) with h|h <;> simp [h]) _).imp
      exact fun h=>of_decide_eq_true h
    have hbit (u:Fin 18) (k:Fin 5):(code u).testBit k.val=decide (P.Adj u (e (k,true))):=encode5_spec (fun k=>decide (P.Adj u (e (k,true)))) k
    have hrange:∀ x∈L,x<32:=by
      intro x hx;obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
      exact (encode5 (fun k=>decide (P.Adj u (e (k,true))))).isLt
    have hzero:0∈L:=by
      apply List.mem_map.mpr
      refine ⟨s₀,(hs s₀).mpr hs₀,?_⟩
      exact encode5_zero (fun i=>decide (P.Adj s₀ (e (i,true)))) (fun i=>decide_eq_false (hezero i))
    have hhead:L.head?=some 0:=by
      cases hL:L with
      | nil=>simp [hL] at hzero
      | cons a R=>
        rw [hL] at hzero hsort
        rcases List.mem_cons.mp hzero with h|h
        · subst a;rfl
        · have ha: a≤0:=(List.pairwise_cons.mp hsort).1 0 h
          have he:a=0:=by omega
          subst a;rfl
    have hbal (k:Fin 5):rowCount L k=(supp P S (e (k,true))).card:=by
      unfold rowCount L
      rw [List.filter_map,List.length_map]
      have he':(fun u=> (code u).testBit k.val)=(fun u=>decide (P.Adj (e (k,true)) u)):=by
        funext u;rw [hbit];by_cases h:P.Adj u (e (k,true));simp [h,h.symm];have h':¬P.Adj (e (k,true)) u:=fun ha=>h ha.symm;simp [h,h']
      change (l.filter (fun u=>(code u).testBit k.val)).length=(supp P S (e (k,true))).card
      rw [he',(hp.filter _).length_eq]
      have hL:(S.toList.filter (fun u=>decide (P.Adj (e (k,true)) u))).length=(S.filter (P.Adj (e (k,true)))).card:=by
        have heq:(S.toList.filter (fun u=>decide (P.Adj (e (k,true)) u))).toFinset=S.filter (P.Adj (e (k,true))):=by ext u;simp
        rw [←heq,List.toFinset_card_of_nodup ((S.nodup_toList).filter _)]
      rw [hL]
    have hcompl:∀ x∈L,31-x∉L:=by
      intro x hx hcx
      obtain ⟨u,hu,hux⟩:=List.mem_map.mp hx
      obtain ⟨w,hw,hwx⟩:=List.mem_map.mp hcx
      have huS: u∈S:=(hs u).mp hu
      have hwS: w∈S:=(hs w).mp hw
      have hne:u≠w:=by
        intro h
        subst w
        have H:x=31-x:=hux.symm.trans hwx
        have hx32:=hrange x hx
        omega
      have hna:¬P.Adj u w:=fun h=>hI huS hwS hne h
      obtain ⟨v,huv,hwv⟩:=maximal_common P hm hne hna
      have hvS:v∉S:=fun h=>hI huS h huv.ne huv
      obtain ⟨⟨k,t⟩,heq⟩:=heall v hvS
      subst v
      have hb0:(31-x).testBit k.val=(!x.testBit k.val):=bit_complement ⟨x,hrange x hx⟩ k
      have hb:(code w).testBit k.val=(!(code u).testBit k.val):=by rw [hwx,hux]; exact hb0
      rw [hbit,hbit] at hb
      cases t
      · have hh1:¬P.Adj u (e (k,true)):=(hecomp k u huS).mp huv
        have hh2:¬P.Adj w (e (k,true)):=(hecomp k w hwS).mp hwv
        simp [hh1,hh2] at hb
      · simp [huv,hwv] at hb
    have hhi:∀ x∈L,x<31:=by
      intro x hx
      have h:=hrange x hx
      by_contra! h'
      have he:x=31:=by omega
      subst x
      exact hcompl 31 hx (by simpa using hzero)
    have hdistinct:∀ i j:Fin 5,i≠j→∃ x∈L,x.testBit i.val≠x.testBit j.val:=by
      intro i j hij
      by_contra! h
      have heq:S.filter (P.Adj (e (i,true)))=S.filter (P.Adj (e (j,true))):=by
        ext u
        simp only [mem_filter]
        constructor <;> intro hu
        · refine ⟨hu.1,?_⟩
          have hh:=h (code u) (List.mem_map.mpr ⟨u,(hs u).mpr hu.1,rfl⟩)
          rw [hbit,hbit] at hh
          have hpos:P.Adj u (e (i,true)):=hu.2.symm
          simp [hpos] at hh
          exact hh.symm
        · refine ⟨hu.1,?_⟩
          have hh:=h (code u) (List.mem_map.mpr ⟨u,(hs u).mpr hu.1,rfl⟩)
          rw [hbit,hbit] at hh
          have hpos:P.Adj u (e (j,true)):=hu.2.symm
          simp [hpos] at hh
          exact hh.symm
      have hne:e (i,true)≠e (j,true):=fun h=>hij (congrArg Prod.fst (e.injective h))
      have hna:¬P.Adj (e (i,true)) (e (j,true)):=by
        intro h
        have hd:=exterior_disjoint P hm.1 S h
        change Disjoint (S.filter (P.Adj (e (i,true)))) (S.filter (P.Adj (e (j,true)))) at hd
        rw [heq,disjoint_self] at hd
        have hp:=hecount j
        change 2≤(S.filter (P.Adj (e (j,true)))).card ∧ _ at hp
        rw [hd] at hp; simp at hp
      apply hn
      apply pair_embed P S hS hI _ _ (heS _) (heS _) hne hna
      have hF:S.filter (fun x=>P.Adj (e (i,true)) x∨P.Adj (e (j,true)) x)=
           (S.filter (P.Adj (e (i,true))))∪(S.filter (P.Adj (e (j,true)))):=by ext x;simp [and_or_left]
      rw [hF,heq,union_idempotent]
      exact (hecount j).2
    have hvalid:colValid L=true:=decide_eq_true ⟨hcompl,hdistinct⟩
    have hlow_disj (i j:Fin 5) (hij:i≠j) (hi:rowCount L i≤3) (hj:rowCount L j≤3):
        ∀ x∈L,¬(x.testBit i.val=true ∧ x.testBit j.val=true):=by
      intro x hx hh
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
      rw [hbit,hbit,decide_eq_true_eq,decide_eq_true_eq] at hh
      have hne:e (i,true)≠e (j,true):=fun h=>hij (congrArg Prod.fst (e.injective h))
      have h:=low_pair_structure P hm.1 hn S hS hI _ _ (heS _) (heS _) hne
        ⟨(hecount i).1.trans' (by decide),by rwa [hbal] at hi⟩
        ⟨(hecount j).1.trans' (by decide),by rwa [hbal] at hj⟩
      exact disjoint_left.mp h.2.2 (mem_filter.mpr ⟨(hs u).mp hu,hh.1.symm⟩) (mem_filter.mpr ⟨(hs u).mp hu,hh.2.symm⟩)
    have hsplit (i j:Fin 5) (hi:rowCount L i≤3) (hj:rowCount L j=4):
        (∃ x∈L,x.testBit i.val=true∧x.testBit j.val=true) ∧
        (∃ x∈L,x.testBit i.val=true∧x.testBit j.val=false):=by
      have hiL: e (i,true)∈lows P S:=(hlowI i).mpr (by rwa [hbal] at hi)
      have hjB:e (j,true)∈balSet P S:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,heS _⟩,by rwa [hbal] at hj⟩
      have hjB':e (j,false)∈balSet P S:=by
        have ha:P.Adj (e (j,true)) (e (j,false)):=(heAdj _ _).mpr (Or.inl (by simp))
        have hcomp:supp P S (e (j,false))=S\supp P S (e (j,true)):=by
          ext u
          by_cases h:u∈S
          · simp [supp,h,P.adj_comm,hecomp j u h]
          · simp [supp,h]
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,heS _⟩,?_⟩
        rw [hcomp,card_sdiff_of_subset (show supp P S (e (j,true))⊆S from filter_subset _ _),hS,←hbal,hj]
      obtain ⟨u,hu,hnu⟩:=not_subset.mp (low_not_contained P hm.1 hn S hS hI hα _ _ hiL hjB')
      obtain ⟨v,hv,hnv⟩:=not_subset.mp (low_not_contained P hm.1 hn S hS hI hα _ _ hiL hjB)
      have huS: u∈S:=(mem_filter.mp hu).1
      have hvS: v∈S:=(mem_filter.mp hv).1
      have huj:P.Adj u (e (j,true)):=by
        by_contra h
        exact hnu (mem_filter.mpr ⟨huS,((hecomp j u huS).mpr h).symm⟩)
      have hvj:¬P.Adj v (e (j,true)):=fun h=>hnv (mem_filter.mpr ⟨hvS,h.symm⟩)
      refine ⟨⟨code u,List.mem_map.mpr ⟨u,(hs u).mpr huS,rfl⟩,?_⟩,
        ⟨code v,List.mem_map.mpr ⟨v,(hs v).mpr hvS,rfl⟩,?_⟩⟩
      · rw [hbit,hbit];simp [((mem_filter.mp hu).2).symm,huj]
      · rw [hbit,hbit];simp [((mem_filter.mp hv).2).symm,hvj]
    have hvalidLow:lowValid L=true:=Bool.and_eq_true_iff.mpr ⟨hvalid,decide_eq_true ⟨hlow_disj,hsplit⟩⟩
    have hrows (k:Fin 5):2≤rowCount L k ∧ rowCount L k≤4:=by rw [hbal];exact hecount _
    have hrowSort (i j:Fin 5) (h:i≤j):rowCount L i≤rowCount L j:=by rw [hbal,hbal];exact heSorted _ _ h
    have h0low:rowCount L 0≤3:=by
      obtain ⟨u,hu⟩:=card_pos.mp hLpos
      obtain ⟨⟨k,b⟩,he⟩:=heall u (mem_sdiff.mp (mem_filter.mp hu).1).2
      cases b
      · exact (heNot k (he.symm ▸ hu)).elim
      · have h:=hrowSort 0 k (by omega)
        have hk:rowCount L k≤3:=by rw [hbal,he];exact (mem_filter.mp hu).2
        omega
    have h2four:rowCount L 2=4:=by
      by_contra h
      have h02:=hrowSort 0 2 (by decide)
      have h12:=hrowSort 1 2 (by decide)
      have h2:=hrows 2
      have hsub:({e (0,true),e (1,true),e (2,true)}:Finset (Fin 18))⊆lows P S:=by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl
        all_goals apply (hlowI _).mpr;rw [←hbal];omega
      have hne01:e (0,true)≠e (1,true):=fun he=>(show (0:Fin 5)≠1 by decide) (congrArg (fun z:Fin 5×Bool=>z.1) (e.injective he))
      have hne02:e (0,true)≠e (2,true):=fun he=>(show (0:Fin 5)≠2 by decide) (congrArg (fun z:Fin 5×Bool=>z.1) (e.injective he))
      have hne12:e (1,true)≠e (2,true):=fun he=>(show (1:Fin 5)≠2 by decide) (congrArg (fun z:Fin 5×Bool=>z.1) (e.injective he))
      have hc:=card_le_card hsub
      rw [card_insert_of_notMem (by simp [hne01,hne02]),card_insert_of_notMem (by simp [hne12]),card_singleton] at hc
      have hbound:=low_card P hm hn hE S hS hI hα
      omega
    have h3four:rowCount L 3=4:=by have h:=hrowSort 2 3 (by decide);have hh:=hrows 3;omega
    have h4four:rowCount L 4=4:=by have h:=hrowSort 2 4 (by decide);have hh:=hrows 4;omega
    have hpattern:(∀ i,rowCount L i=if i=0 then 2 else 4) ∨
         (∀ i,rowCount L i=if i=0 then 3 else 4) ∨
         (∀ i,rowCount L i=if i.val<2 then 3 else 4):=by
      by_cases h1:rowCount L 1=4
      · by_cases h0:rowCount L 0=2
        · exact Or.inl (fun i=>by fin_cases i <;> first | exact h0 | exact h0' | exact h1 | exact h1'' | exact h2four | exact h3four | exact h4four)
        · have h0':rowCount L 0=3:=by have h:=hrows 0;omega
          exact Or.inr (Or.inl (fun i=>by fin_cases i <;> first | exact h0 | exact h0' | exact h1 | exact h1'' | exact h2four | exact h3four | exact h4four))
      · have h1':rowCount L 1≤3:=by have h:=hrows 1;omega
        have hne:e (0,true)≠e (1,true):=fun he=>(show (0:Fin 5)≠1 by decide) (congrArg (fun z:Fin 5×Bool=>z.1) (e.injective he))
        have hh:=low_pair_structure P hm.1 hn S hS hI _ _ (heS _) (heS _) hne
          ⟨(hecount 0).1.trans' (by decide),by rwa [hbal] at h0low⟩
          ⟨(hecount 1).1.trans' (by decide),by rwa [hbal] at h1'⟩
        have h0':rowCount L 0=3:=by rw [hbal];exact hh.1
        have h1'':rowCount L 1=3:=by rw [hbal];exact hh.2.1
        exact Or.inr (Or.inr (fun i=>by fin_cases i <;> first | exact h0 | exact h0' | exact h1 | exact h1'' | exact h2four | exact h3four | exact h4four))
    let g (i:Fin 18):Fin 18:=if hi:i.val<8 then l[i.val]'(by omega) else e (⟨(i.val-8)/2,by omega⟩,decide (i.val%2=0))
    have gS (i:Fin 18) (hi:i.val<8):g i∈S:=by
      simp only [g,dif_pos hi]
      exact (hs _).mp (List.getElem_mem _)
    have gNot (i:Fin 18) (hi:¬i.val<8):g i∉S:=by simp only [g,dif_neg hi];exact heS _
    have gi:Function.Injective g:=by
      intro i j he
      by_cases hi:i.val<8 <;> by_cases hj:j.val<8
      · simp only [g,dif_pos hi,dif_pos hj] at he
        apply Fin.ext
        exact (List.getElem_inj hnL).mp he
      · exact (gNot j hj (he ▸ gS i hi)).elim
      · exact (gNot i hi (he.symm ▸ gS j hj)).elim
      · simp only [g,dif_neg hi,dif_neg hj] at he
        have hh:=e.injective he
        have hq:=congrArg (fun p:Fin 5×Bool=>p.1.val) hh
        have hr:=congrArg Prod.snd hh
        change (i.val-8)/2=(j.val-8)/2 at hq
        change decide (i.val%2=0)=decide (j.val%2=0) at hr
        have hrem:i.val%2=j.val%2:=by
          by_cases hi':i.val%2=0 <;> by_cases hj':j.val%2=0 <;> simp_all <;> omega
        apply Fin.ext
        omega
    have hc (i:Fin 18) (hi:i.val<8) (k:Fin 5):
        (L[i.val]?.getD 0).testBit k.val=decide (P.Adj (g i) (e (k,true))) :=by
      rw [List.getElem?_eq_getElem (by omega : i.val<L.length)]
      simp only [Option.getD_some,L,List.getElem_map,g,dif_pos hi]
      exact hbit _ _
    have hAdj (i j:Fin 18):lowColEdge L i j=true↔P.Adj (g i) (g j):=
      lowAdj_bridge P S hI L e g gS (fun i hi=>by simp [g,hi]) hc heAdj hecomp heNot (fun k=>by rw [hbal];exact hlowI k)
      i j
    have hsym':symGate (rowCount L) (L[1]?.getD 0) (L[2]?.getD 0):=by
      have he:(fun k=>(supp P S (e0 (σ k,true))).card)=rowCount L:=funext fun k=>(hbal k).symm
      rw [he] at hsym
      exact hsym
    exact ⟨L,⟨g,gi⟩,hlen,hsort,hhead,hhi,hpattern,hvalidLow,hsym',hAdj⟩
  exact @actual_low_sym_normalized
def H1 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  Nat.card P.edgeSet ≤ 46 →
  ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧
    (0x102780187c2148488a90d11556a2002080105a8 : ℕ).testBit (c (e i).val (e j).val)=true

-- Balanced five-cut models, with the two leading nonfixed columns lexicographically minimized.
def H2 : Prop :=
  ∀ L : List Nat,
  let a := L[1]?.getD 0
  let b := L[2]?.getD 0
  let edge := fun i j : Fin 18 =>
    let x := min i.val j.val
    let y := max i.val j.val
    if x<8 then if y<8 then false else
      (L[x]?.getD 0).testBit ((y-8)/2) == decide (y%2=0)
    else decide (x≠y ∧ (x-8)/2=(y-8)/2)
  L.length=8 → L.Pairwise (·≤·) → L.head?=some 0 →
  (∀ x∈L,x<31) →
  (∀ k:Fin 5,(L.filter fun r=>r.testBit k.val).length=4) →
  (∀ x∈L,31-x∉L) →
  (∀ i j:Fin 5,i≠j→∃ x∈L,x.testBit i.val≠x.testBit j.val) →
  (∀ i j:Fin 5,i<j→(a.testBit j.val=true→a.testBit i.val=true) ∧
    (a.testBit i.val=a.testBit j.val→b.testBit j.val=true→b.testBit i.val=true)) →
  ∃ f:Fin 10↪Fin 18,∀ i j,i<j→
    (72057645653176374:Nat).testBit (i.val*10+j.val)=false→edge (f i) (f j)=false

-- One or two small sides; all other cuts balanced, and the two small sides joined.
def H3 : Prop :=
  ∀ L:List Nat,
  let w := fun i:Fin 5=>(L.filter fun r=>r.testBit i.val).length
  let a := L[1]?.getD 0
  let b := L[2]?.getD 0
  let edge := fun i j:Fin 18 =>
    let x := min i.val j.val
    let y := max i.val j.val
    (if x<8 then if y<8 then false else
      (L[x]?.getD 0).testBit ((y-8)/2) == decide (y%2=0)
      else decide (x≠y ∧ (x-8)/2=(y-8)/2)) ||
    decide (i≠j ∧ 8 ≤ i.val ∧ 8 ≤ j.val ∧ i.val%2=0 ∧ j.val%2=0 ∧
      (L.filter fun r=>r.testBit ((i.val-8)/2)).length≤3 ∧
      (L.filter fun r=>r.testBit ((j.val-8)/2)).length≤3)
  L.length=8 → L.Pairwise (·≤·) → L.head?=some 0 →
  (∀ x∈L,x<31) →
  ((∀ i,w i=if i=0 then 2 else 4) ∨ (∀ i,w i=if i=0 then 3 else 4) ∨
   (∀ i,w i=if i.val<2 then 3 else 4)) →
  (∀ x∈L,31-x∉L) →
  (∀ i j:Fin 5,i≠j→∃ x∈L,x.testBit i.val≠x.testBit j.val) →
  (∀ i j:Fin 5,i≠j→ w i≤3→ w j≤3→∀ x∈L,¬(x.testBit i.val=true ∧ x.testBit j.val=true)) →
  (∀ i j:Fin 5,w i≤3→ w j=4→
    (∃ x∈L,x.testBit i.val=true ∧ x.testBit j.val=true) ∧
    (∃ x∈L,x.testBit i.val=true ∧ x.testBit j.val=false)) →
  (∀ i j:Fin 5,i<j→w i=w j→
    (a.testBit j.val=true→a.testBit i.val=true) ∧
    (a.testBit i.val=a.testBit j.val→b.testBit j.val=true→b.testBit i.val=true)) →
  ∃ f:Fin 10↪Fin 18,∀ i j,i<j→
    (72057645653176374:Nat).testBit (i.val*10+j.val)=false→edge (f i) (f j)=false

theorem transport (P:SimpleGraph (Fin 18)) (edge:Fin 18→Fin 18→Bool)
    (g:Fin 18↪Fin 18) (hg:∀ i j,edge i j=true↔P.Adj (g i) (g j))
    (f:Fin 10↪Fin 18) (hf:∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→edge (f i) (f j)=false):
    ∃ h:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (h i) (h j):=by
  refine ⟨f.trans g,?_⟩
  intro i j hij hm had
  have hh:edge (f i) (f j)=true:=(hg _ _).mpr had
  rw [hf i j hij hm] at hh
  contradiction

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1.H1 := by
  classical
  let rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length
  let colValid (L:List Nat):Bool:=decide ((∀ x∈L,31-x∉L) ∧ (∀ i j:Fin 5,i≠j→∃ x∈L,x.testBit i.val≠x.testBit j.val))
  let colEdge (cols:List Nat) (i j:Fin 18):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<8 then
      if b<8 then false
      else (cols[a]?.getD 0).testBit ((b-8)/2) == decide (b%2=0)
    else decide (a≠b ∧ (a-8)/2=(b-8)/2)
  let supp (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (u:Fin 18):Finset (Fin 18):=S.filter (P.Adj u)
  let lows (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)):Finset (Fin 18):=(univ\S).filter fun u=>(supp P S u).card≤3
  let lowColEdge (L:List Nat) (i j:Fin 18):Bool:=
    colEdge L i j || decide (i ≠ j ∧ 8 ≤ i.val ∧ 8 ≤ j.val ∧ i.val % 2 = 0 ∧ j.val % 2 = 0 ∧
      (rowCount L ⟨(i.val-8)/2,by omega⟩)≤3 ∧ (rowCount L ⟨(j.val-8)/2,by omega⟩)≤3)
  let lowValid (L:List Nat):Bool:=colValid L && decide (
    (∀ i j:Fin 5,i ≠ j→ rowCount L i≤3→ rowCount L j≤3→∀ x∈L,¬(x.testBit i.val=true ∧ x.testBit j.val=true)) ∧
    (∀ i j:Fin 5,rowCount L i≤3→ rowCount L j=4→
      (∃ x∈L,x.testBit i.val=true∧x.testBit j.val=true) ∧
      (∃ x∈L,x.testBit i.val=true∧x.testBit j.val=false)))
  let symGate (w:Fin 5→Nat) (a b:Nat):Prop:=
    ∀ i j:Fin 5,i<j→w i=w j→
      (a.testBit j.val=true→a.testBit i.val=true) ∧
      (a.testBit i.val=a.testBit j.val→b.testBit j.val=true→b.testBit i.val=true)
  have actual_balanced_sym_normalized : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card), ∃ (L:List Nat) (g:Fin 18↪Fin 18),L.length=8 ∧ L.Pairwise (·≤·) ∧ L.head?=some 0 ∧
        (∀ x∈L,x<31) ∧ (∀ i,rowCount L i=4) ∧ colValid L=true ∧
        symGate (fun _=>4) (L[1]?.getD 0) (L[2]?.getD 0) ∧
        (∀ i j,colEdge L i j=true↔P.Adj (g i) (g j)) := @packed_actual_balanced_sym_normalized
  have actual_low_sym_normalized : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
      (hE:Nat.card P.edgeSet≤46)
      (S:Finset (Fin 18)) (hS:S.card=8) (hI:P.IsIndepSet (S:Set (Fin 18)))
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤8)
      (hLpos:1≤(lows P S).card), ∃ (L:List Nat) (g:Fin 18↪Fin 18),L.length=8 ∧ L.Pairwise (·≤·) ∧ L.head?=some 0 ∧
        (∀ x∈L,x<31) ∧
        ((∀ i,rowCount L i=if i=0 then 2 else 4) ∨
         (∀ i,rowCount L i=if i=0 then 3 else 4) ∨
         (∀ i,rowCount L i=if i.val<2 then 3 else 4)) ∧ lowValid L=true ∧
        symGate (rowCount L) (L[1]?.getD 0) (L[2]?.getD 0) ∧
        (∀ i j,lowColEdge L i j=true↔P.Adj (g i) (g j)) := @packed_actual_low_sym_normalized
  intro h1 h2 h3 P hm hn ha8 hE
  have ha7:∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7:=by
    intro S hI
    by_contra! hh
    have hS:S.card=8:=by have hh:=ha8 S hI;omega
    by_cases hfour:∀ u∉S,4≤(S.filter (P.Adj u)).card
    · obtain ⟨L,g,hlen,hs,hhead,hhi,hbal,hvalid,hgate,hAdj⟩:=
        actual_balanced_sym_normalized P hm hn hE S hS hI hfour
      obtain ⟨hc,hd⟩:=of_decide_eq_true hvalid
      obtain ⟨f,hf⟩:=h2 L hlen hs hhead hhi hbal hc hd (fun i j hij=>hgate i j hij rfl)
      exact hn (transport P (colEdge L) g hAdj f hf)
    · push_neg at hfour
      obtain ⟨u,hu,hu3⟩:=hfour
      have hLpos:1≤(lows P S).card:=card_pos.mpr
        ⟨u,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hu⟩,by change (S.filter (P.Adj u)).card≤3;omega⟩⟩
      obtain ⟨L,g,hlen,hs,hhead,hhi,hpattern,hvalid,hgate,hAdj⟩:=
        actual_low_sym_normalized P hm hn hE S hS hI ha8 hLpos
      obtain ⟨hc,hl⟩:=Bool.and_eq_true_iff.mp hvalid
      obtain ⟨hc,hd⟩:=of_decide_eq_true hc
      obtain ⟨hdis,hcross⟩:=of_decide_eq_true hl
      obtain ⟨f,hf⟩:=h3 L hlen hs hhead hhi hpattern hc hd hdis hcross hgate
      exact hn (transport P (lowColEdge L) g hAdj f hf)
  exact h1 P hm hn ha7 hE
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1
