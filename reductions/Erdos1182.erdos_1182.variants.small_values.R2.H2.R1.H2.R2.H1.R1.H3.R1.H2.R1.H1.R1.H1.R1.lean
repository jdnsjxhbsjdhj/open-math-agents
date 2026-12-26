import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Separate the common-five case. Twin-freeness and the degree bound
force the two neighborhoods to have exactly one exclusive vertex
each. They are adjacent and leave nine other vertices. Those nine
are anticomplete to the near twins and have independence number at
most four. The third finite hypothesis excludes a degree-zero or
degree-one vertex in that induced nine-vertex graph, using the
dense mask with two isolated vertices. The remaining near-twin
branch therefore has minimum induced degree at least two. -/
open Finset SimpleGraph
open scoped Classical BigOperators
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →
  47 ≤ Nat.card P.edgeSet →
  (∀ v, 4 ≤ P.degree v ∧ P.degree v ≤ 6) →
  4 ≤ ((univ:Finset (Fin 18)).filter fun v=>P.degree v=6).card →
  (∀ v,P.degree v=6→
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    (X.filter fun x=>(S.filter (P.Adj x)).card=1).card≤3) →
  (∀ u v,(∀ x,P.Adj u x↔P.Adj v x)→u=v) →
  (∀ u v:Fin 18,u≠v→(P.neighborFinset u∩P.neighborFinset v).card≠5) →
  ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ (0xc229c119110c223403fc003412254a2900d080 : ℕ).testBit (c (e i).val (e j).val)=true

def H2 : Prop :=
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →
  47 ≤ Nat.card P.edgeSet →
  (∀ v, 4 ≤ P.degree v ∧ P.degree v ≤ 6) →
  4 ≤ ((univ:Finset (Fin 18)).filter fun v=>P.degree v=6).card →
  (∀ v,P.degree v=6→
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    (X.filter fun x=>(S.filter (P.Adj x)).card=1).card≤3) →
  (∀ u v,(∀ x,P.Adj u x↔P.Adj v x)→u=v) →
  (∃ u v:Fin 18,u≠v ∧
    let C:=P.neighborFinset u∩P.neighborFinset v
    C.card=5 ∧ ∃ a b:Fin 18,a∉C ∧ b∉C ∧ a≠b ∧
      P.neighborFinset u=insert a C ∧ P.neighborFinset v=insert b C ∧ P.Adj a b ∧
      let Y:=univ\insert u (insert v (insert a (insert b C)))
      Y.card=9 ∧ ∀ y∈Y,2≤(Y.filter (P.Adj y)).card) → False

def H3 : Prop:=
 ∀ Q:SimpleGraph (Fin 9),Q.CliqueFree 3→
 (∀ A:Finset (Fin 9),Q.IsIndepSet (A:Set (Fin 9))→A.card≤4)→
 ∀ y:Fin 9,Q.degree y≤1→
 ∃ f:Fin 8↪Fin 9,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬Q.Adj (f i) (f j)


theorem maximalNeighborSubsetEq (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (u v:Fin 18) (hs:P.neighborFinset u⊆P.neighborFinset v):
    P.neighborFinset u=P.neighborFinset v:=by
  apply Finset.Subset.antisymm hs
  intro w hw
  by_contra hn
  have huw:u≠w:=by
    intro he
    subst w
    have h: P.Adj v u:=(P.mem_neighborFinset _ _).mp hw
    exact P.loopless.irrefl v ((P.mem_neighborFinset _ _).mp (hs ((P.mem_neighborFinset _ _).mpr h.symm)))
  obtain ⟨z,huz,hwz⟩:=packed_maximal_common P hm huw (fun h=>hn ((P.mem_neighborFinset _ _).mpr h))
  have hvz: P.Adj v z:=(P.mem_neighborFinset _ _).mp (hs ((P.mem_neighborFinset _ _).mpr huz))
  exact P.isIndepSet_neighborSet_of_triangleFree hm.1 v ((P.mem_neighborFinset _ _).mp hw) hvz hwz.ne hwz

theorem independentFiveCannotAddPair (P:SimpleGraph (Fin 18))
    (hα:∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6)
    (C:Finset (Fin 18)) (hc:C.card=5) (hi:P.IsIndepSet (C:Set (Fin 18)))
    (a b:Fin 18) (ha:a∉C) (hb:b∉C) (hab:a≠b)
    (hna:∀ x∈C,¬P.Adj a x) (hnb:∀ x∈C,¬P.Adj b x):P.Adj a b:=by
  by_contra hn
  have hh:P.IsIndepSet (↑(insert a (insert b C)) : Set (Fin 18)):=by
    intro x hx y hy hne hxy
    simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hx hy
    rcases hx with rfl|rfl|hx <;> rcases hy with rfl|rfl|hy
    · exact hne rfl
    · exact hn hxy
    · exact hna _ hy hxy
    · exact hn hxy.symm
    · exact hne rfl
    · exact hnb _ hy hxy
    · exact hna _ hx hxy.symm
    · exact hnb _ hx hxy.symm
    · exact hi hx hy hne hxy
  have h:=hα _ hh
  rw [card_insert_of_notMem (by simp [hab,ha]),card_insert_of_notMem hb,hc] at h
  omega

theorem fiveCommonNearTwins (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hα:∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6)
    (hd:∀ u,P.degree u≤6)
    (htwin:∀ u v,(∀ x,P.Adj u x↔P.Adj v x)→u=v)
    (u v:Fin 18) (huv:u≠v)
    (hc:(P.neighborFinset u∩P.neighborFinset v).card=5):
    let C:=P.neighborFinset u∩P.neighborFinset v
    ∃ a b:Fin 18,
      a∉C ∧ b∉C ∧ a≠b ∧ P.neighborFinset u=insert a C ∧
      P.neighborFinset v=insert b C ∧ P.Adj a b ∧
      (∀ z,z∉insert a (insert b C)→∃ x∈C,P.Adj z x) :=by
  classical
  let C:=P.neighborFinset u∩P.neighborFinset v
  have hsubu:C⊆P.neighborFinset u:=inter_subset_left
  have hsubv:C⊆P.neighborFinset v:=inter_subset_right
  have hne:P.neighborFinset u≠P.neighborFinset v:=by
    intro h
    apply huv
    apply htwin
    intro x
    simpa only [P.mem_neighborFinset] using (show x∈P.neighborFinset u↔x∈P.neighborFinset v by rw [h])
  have heq (x y:Fin 18) (h:C=P.neighborFinset x∩P.neighborFinset y)
      (hne:P.neighborFinset x≠P.neighborFinset y):
      ∃ a,a∉C ∧ P.neighborFinset x=insert a C:=by
    have hnot:¬P.neighborFinset x⊆P.neighborFinset y:=fun hs=>hne (maximalNeighborSubsetEq P hm x y hs)
    obtain ⟨a,ha,hn⟩:=not_subset.mp hnot
    have hac:a∉C:=fun hmem=>hn (mem_inter.mp (h ▸ hmem)).2
    have hsub:insert a C⊆P.neighborFinset x:=by
      rw [h];exact insert_subset_iff.mpr ⟨ha,inter_subset_left⟩
    have hcard:(insert a C).card=6:=by rw [card_insert_of_notMem hac];exact congrArg (·+1) hc
    have hle:(P.neighborFinset x).card≤(insert a C).card:=by rw [hcard,card_neighborFinset_eq_degree];exact hd x
    exact ⟨a,hac,(eq_of_subset_of_card_le hsub hle).symm⟩
  obtain ⟨a,ha,hua⟩:=heq u v rfl hne
  obtain ⟨b,hb,hvb⟩:=heq v u (inter_comm _ _) hne.symm
  have hab:a≠b:=by intro h;apply hne;rw [hua,hvb,h]
  have hi:P.IsIndepSet (C:Set (Fin 18)):=by
    intro x hx y hy hxy
    exact P.isIndepSet_neighborSet_of_triangleFree hm.1 u ((P.mem_neighborFinset _ _).mp (hsubu hx)) ((P.mem_neighborFinset _ _).mp (hsubu hy)) hxy
  have hna:∀ x∈C,¬P.Adj a x:=by
    intro x hx
    exact P.isIndepSet_neighborSet_of_triangleFree hm.1 u ((P.mem_neighborFinset _ _).mp (by rw [hua];simp)) ((P.mem_neighborFinset _ _).mp (hsubu hx)) (fun h=>ha (h ▸ hx))
  have hnb:∀ x∈C,¬P.Adj b x:=by
    intro x hx
    exact P.isIndepSet_neighborSet_of_triangleFree hm.1 v ((P.mem_neighborFinset _ _).mp (by rw [hvb];simp)) ((P.mem_neighborFinset _ _).mp (hsubv hx)) (fun h=>hb (h ▸ hx))
  have had:=independentFiveCannotAddPair P hα C hc hi a b ha hb hab hna hnb
  refine ⟨a,b,ha,hb,hab,hua,hvb,had,?_⟩
  intro z hz
  by_contra h
  push_neg at h
  have hz' : z≠a ∧ z≠b ∧ z∉C:=by simpa only [mem_insert,not_or] using hz
  have hza:=independentFiveCannotAddPair P hα C hc hi z a hz'.2.2 ha hz'.1 h hna
  have hzb:=independentFiveCannotAddPair P hα C hc hi z b hz'.2.2 hb hz'.2.1 h hnb
  exact P.isIndepSet_neighborSet_of_triangleFree hm.1 z hza hzb hab had


set_option maxHeartbeats 1000000 in
theorem denseNineAntiLow (hcert:H3) (P:SimpleGraph (Fin 18))
 (ht:P.CliqueFree 3)
 (hα:∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6)
 (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
 (u v:Fin 18)(huv:u≠v)(hNA:¬P.Adj u v)(Y:Finset (Fin 18))(hY:Y.card=9)
 (huY:u∉Y)(hvY:v∉Y)(huYadj:∀ x∈Y,¬P.Adj u x)(hvYadj:∀ x∈Y,¬P.Adj v x):
 ∀ y∈Y,2≤(Y.filter (P.Adj y)).card:=by
 classical
 intro y hy
 by_contra! hlow
 let E:Fin 9≃Y:=Fintype.equivOfCardEq (by simp [hY])
 let r:Fin 9↪Fin 18:=E.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
 have hR (i:Fin 9):r i∈Y:=(E i).property
 have hRu (i:Fin 9):r i≠u:=fun h=>huY (h ▸ hR i)
 have hRv (i:Fin 9):r i≠v:=fun h=>hvY (h ▸ hR i)
 have huR (i:Fin 9):¬P.Adj u (r i):=huYadj _ (hR i)
 have hvR (i:Fin 9):¬P.Adj v (r i):=hvYadj _ (hR i)
 let Q:=P.comap r
 have hQt:Q.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=P) r).isContained ht
 have hQa (S:Finset (Fin 9))(hS:Q.IsIndepSet (S:Set (Fin 9))):S.card≤4:=by
   have hi:P.IsIndepSet (↑(insert u (insert v (S.map r))):Set (Fin 18)):=by
     intro x hx z hz hne had'
     simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hx hz
     rcases hx with rfl|rfl|hx <;> rcases hz with rfl|rfl|hz
     · exact hne rfl
     · exact hNA had'
     · obtain ⟨i,_,rfl⟩:=mem_map.mp hz;exact huR i had'
     · exact hNA had'.symm
     · exact hne rfl
     · obtain ⟨i,_,rfl⟩:=mem_map.mp hz;exact hvR i had'
     · obtain ⟨i,_,rfl⟩:=mem_map.mp hx;exact huR i had'.symm
     · obtain ⟨i,_,rfl⟩:=mem_map.mp hx;exact hvR i had'.symm
     · obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
       obtain ⟨j,hj,rfl⟩:=mem_map.mp hz
       exact hS hi hj (fun h=>hne (congrArg r h)) had'
   have hu' : u∉S.map r:=by intro h;obtain ⟨i,_,he⟩:=mem_map.mp h;exact hRu i he
   have hv' : v∉S.map r:=by intro h;obtain ⟨i,_,he⟩:=mem_map.mp h;exact hRv i he
   have H:=hα _ hi
   rw [card_insert_of_notMem (by simp [huv,hu']),card_insert_of_notMem hv',card_map] at H
   omega
 let k:=E.symm ⟨y,hy⟩
 have hk:r k=y:=by exact congrArg Subtype.val (E.apply_symm_apply _)
 have hN:(Q.neighborFinset k).map r=Y.filter (P.Adj y):=by
   ext x
   simp only [mem_map,mem_neighborFinset,mem_filter]
   constructor
   · rintro ⟨i,hi,rfl⟩
     exact ⟨hR i,by change P.Adj (r k) (r i) at hi;simpa [hk] using hi⟩
   · rintro ⟨hx,ha⟩
     let i:=E.symm ⟨x,hx⟩
     have hi:r i=x:=by exact congrArg Subtype.val (E.apply_symm_apply _)
     refine ⟨i,?_,hi⟩
     change P.Adj (r k) (r i)
     simpa [hk,hi] using ha
 have hh:=congrArg Finset.card hN
 rw [card_map,card_neighborFinset_eq_degree] at hh
 have hQd:Q.degree k≤1:=by omega
 obtain ⟨f,hf⟩:=hcert Q hQt hQa k hQd
 let A:Fin 8↪Fin 18:=f.trans r
 let B (i:Fin 2):Fin 18:=if i=0 then u else v
 have hBi:Function.Injective B:=by
   intro i j h
   fin_cases i <;> fin_cases j <;> simp [B,huv,huv.symm] at h ⊢
 have hAB (i:Fin 8)(j:Fin 2):A i≠B j:=by
   unfold B
   split
   · exact hRu _
   · exact hRv _
 let F:Fin 10↪Fin 18:=⟨Fin.append A B,Fin.append_injective_iff.mpr ⟨A.injective,hBi,hAB⟩⟩
 apply hn
 refine ⟨F,?_⟩
 intro i j
 refine Fin.addCases (m:=8) (n:=2) (fun x=>?_) (fun x=>?_) i <;>
   refine Fin.addCases (m:=8) (n:=2) (fun z=>?_) (fun z=>?_) j
 all_goals intro hij hb h
 · change P.Adj (Fin.append A B (Fin.castAdd 2 x)) (Fin.append A B (Fin.castAdd 2 z)) at h
   rw [Fin.append_left,Fin.append_left] at h
   exact hf x z (show x.val<z.val from hij) hb h
 · change P.Adj (Fin.append A B (Fin.castAdd 2 x)) (Fin.append A B (Fin.natAdd 8 z)) at h
   rw [Fin.append_left,Fin.append_right] at h
   unfold B at h
   split at h
   · exact huR _ h.symm
   · exact hvR _ h.symm
 · change P.Adj (Fin.append A B (Fin.natAdd 8 x)) (Fin.append A B (Fin.castAdd 2 z)) at h
   rw [Fin.append_right,Fin.append_left] at h
   unfold B at h
   split at h
   · exact huR _ h
   · exact hvR _ h
 · change P.Adj (Fin.append A B (Fin.natAdd 8 x)) (Fin.append A B (Fin.natAdd 8 z)) at h
   rw [Fin.append_right,Fin.append_right] at h
   unfold B at h
   split at h <;> split at h
   · exact P.irrefl h
   · exact hNA h
   · exact hNA h.symm
   · exact P.irrefl h

set_option maxHeartbeats 1000000 in
theorem denseNearTwinYMinimum (hcert:H3) (P:SimpleGraph (Fin 18))
 (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
 (hα:∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6)
 (hd:∀ u,P.degree u≤6)
 (htwin:∀ u v,(∀ x,P.Adj u x↔P.Adj v x)→u=v)
 (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
 (u v:Fin 18)(huv:u≠v)
 (hc:(P.neighborFinset u∩P.neighborFinset v).card=5):
 let C:=P.neighborFinset u∩P.neighborFinset v
 ∃ a b:Fin 18,
   a∉C ∧ b∉C ∧ a≠b ∧ P.neighborFinset u=insert a C ∧ P.neighborFinset v=insert b C ∧ P.Adj a b ∧
   let Y:=univ\insert u (insert v (insert a (insert b C)))
   Y.card=9 ∧ ∀ y∈Y,2≤(Y.filter (P.Adj y)).card:=by
 classical
 let C:=P.neighborFinset u∩P.neighborFinset v
 change C.card=5 at hc
 obtain ⟨a,b,ha,hb,hab,hua,hvb,had,_⟩:=fiveCommonNearTwins P hm hα hd htwin u v huv hc
 change a∉C at ha
 change b∉C at hb
 change P.neighborFinset u=insert a C at hua
 change P.neighborFinset v=insert b C at hvb
 have hUC:u∉C:=by simp [C]
 have hVC:v∉C:=by simp [C]
 have hNA:¬P.Adj u v:=by
   intro h
   obtain ⟨c,hc'⟩:=card_pos.mp (show 0<C.card by omega)
   have hu:P.Adj c u:=((P.mem_neighborFinset _ _).mp (mem_inter.mp hc').1).symm
   have hv:P.Adj c v:=((P.mem_neighborFinset _ _).mp (mem_inter.mp hc').2).symm
   exact P.isIndepSet_neighborSet_of_triangleFree hm.1 c hu hv huv h
 have hua':P.Adj u a:=(P.mem_neighborFinset _ _).mp (by rw [hua];simp)
 have hvb':P.Adj v b:=(P.mem_neighborFinset _ _).mp (by rw [hvb];simp)
 have huaN:u≠a:=hua'.ne
 have hvbN:v≠b:=hvb'.ne
 have hvaN:v≠a:=fun h=>hNA (h ▸ hua')
 have hubN:u≠b:=fun h=>hNA (h ▸ hvb').symm
 let Y:=univ\insert u (insert v (insert a (insert b C)))
 have hY:Y.card=9:=by
   unfold Y
   rw [card_sdiff_of_subset (subset_univ _),card_insert_of_notMem (by simp [huv,huaN,hubN,hUC]),
     card_insert_of_notMem (by simp [hvaN,hvbN,hVC]),card_insert_of_notMem (by simp [hab,ha]),
     card_insert_of_notMem hb,card_univ]
   change 18-(C.card+1+1+1+1)=9
   omega
 refine ⟨a,b,ha,hb,hab,hua,hvb,had,hY,?_⟩
 apply denseNineAntiLow hcert P hm.1 hα hn u v huv hNA Y hY
 · intro h;exact (mem_sdiff.mp h).2 (by simp)
 · intro h;exact (mem_sdiff.mp h).2 (by simp)
 · intro x hx had
   have H:x∈P.neighborFinset u:=(P.mem_neighborFinset _ _).mpr had
   rw [hua] at H
   exact (mem_sdiff.mp hx).2 (by simp only [mem_insert] at H ⊢;tauto)
 · intro x hx had
   have H:x∈P.neighborFinset v:=(P.mem_neighborFinset _ _).mpr had
   rw [hvb] at H
   exact (mem_sdiff.mp hx).2 (by simp only [mem_insert] at H ⊢;tauto)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
 classical
 intro h1 h2 h3 P hm hn hα hE hd h6 hgate htf
 by_cases h:∀ u v:Fin 18,u≠v→(P.neighborFinset u∩P.neighborFinset v).card≠5
 · exact h1 P hm hn hα hE hd h6 hgate htf h
 · push_neg at h
   obtain ⟨u,v,huv,hc⟩:=h
   exact (h2 P hm hn hα hE hd h6 hgate htf ⟨u,v,huv,hc,
     denseNearTwinYMinimum h3 P hm hα (fun i=>(hd i).2) htf hn u v huv hc⟩).elim
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
