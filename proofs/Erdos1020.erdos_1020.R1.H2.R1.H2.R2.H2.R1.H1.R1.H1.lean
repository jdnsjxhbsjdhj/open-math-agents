import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H1_R1

-- Credit: @kumagi

/-! For each pair, use the parent's uniform partition bound to count missing
triples disjoint from that pair. In the reverse direction, deleting a missing
triple gives a smaller shifted pair family; the parent's matching-cap bound
applies to this ordered subset. Double counting these incidences closes the
whole first-side cap-three branch with an exact integer inequality.

The partition bound and shifted graph matching bound are those credited to
@pRizz and @aptimass in the existing ancestors. The selected-pair proof below
strengthens the existing selectedPairMissingTriples lemma to count only
triples disjoint from that pair.
-/

open Finset UV FinsetFamily
namespace E1020Cap3

theorem capThree (k:ℕ)(hk:4≤k):
 (3*k-1).choose 2-((3*k-1)-3).choose 2=9*k-9:=by
 have H1:=Nat.choose_succ_succ' (3*k-2) 1
 have H2:=Nat.choose_succ_succ' (3*k-3) 1
 have H3:=Nat.choose_succ_succ' (3*k-4) 1
 rw [show 3*k-2+1=3*k-1 by omega,Nat.choose_one_right] at H1
 rw [show 3*k-3+1=3*k-2 by omega,Nat.choose_one_right] at H2
 rw [show 3*k-4+1=3*k-3 by omega,Nat.choose_one_right] at H3
 rw [show 3*k-1-3=3*k-4 by omega]
 norm_num at H1 H2 H3
 omega

end E1020Cap3

open Finset UV FinsetFamily
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1
namespace E1020Cap3
theorem selectedPairDisjointMissing {N k:ℕ}(hk:2≤k)
 (B:Finset (Fin N))(hB:B.card=3*k-1)(G:Finset (Finset (Fin N)))
 (hsub:∀ t∈G,t⊆B)(hno:¬G.HasHypergraphMatching k)
 (e:Finset (Fin N))(he:e∈G)(he2:e.card=2):
 (3*k-4).choose 2≤((B.powersetCard 3\G).filter fun t=>t⊆B\e).card:=by
 classical
 let C:=B\e
 have heB:=hsub e he
 have hC:C.card=3*(k-1):=by
   unfold C
   rw [card_sdiff_of_subset heB,hB,he2]
   omega
 let f:Fin (3*(k-1))↪Fin N:=(C.orderEmbOfFin hC).toEmbedding
 have hfC(i:Fin (3*(k-1))):f i∈C:=C.orderEmbOfFin_mem hC i
 let U:Finset (Finset (Fin (3*(k-1)))):=(univ:Finset (Fin (3*(k-1)))).powersetCard 3
 let F:=U.filter fun t=>t.map f∈G
 have hFU:F⊆U:=filter_subset _ _
 have hFno:¬F.HasHypergraphMatching (k-1):=by
   rintro ⟨M,hM,hMcard,hMdis⟩
   let M':Finset (Finset (Fin N)):=M.map (Finset.mapEmbedding f).toEmbedding
   have hM'e:e∉M':=by
     intro heM
     obtain ⟨t,ht,heq⟩:=mem_map.mp heM
     have h3: t.card=3:=(mem_powersetCard.mp (hFU (hM ht))).2
     have H:=congrArg Finset.card heq
     change (t.map f).card=e.card at H
     rw [card_map,he2,h3] at H
     omega
   apply hno
   refine ⟨insert e M',?_,?_,?_⟩
   · intro t ht
     rcases mem_insert.mp ht with rfl|ht
     · exact he
     · obtain ⟨a,ha,rfl⟩:=mem_map.mp ht
       exact (mem_filter.mp (hM ha)).2
   · rw [card_insert_of_notMem hM'e,card_map,hMcard]
     omega
   · intro t ht s hs hts
     rcases mem_insert.mp ht with rfl|ht <;> rcases mem_insert.mp hs with rfl|hs
     · exact (hts rfl).elim
     · obtain ⟨a,ha,rfl⟩:=mem_map.mp hs
       rw [disjoint_left]
       intro z hz hza
       obtain ⟨i,_,rfl⟩:=mem_map.mp hza
       exact (mem_sdiff.mp (hfC i)).2 hz
     · obtain ⟨a,ha,rfl⟩:=mem_map.mp ht
       rw [disjoint_left]
       intro z hza hz
       obtain ⟨i,_,rfl⟩:=mem_map.mp hza
       exact (mem_sdiff.mp (hfC i)).2 hz
     · obtain ⟨a,ha,rfl⟩:=mem_map.mp ht
       obtain ⟨b,hb,rfl⟩:=mem_map.mp hs
       exact (Finset.disjoint_map f).mpr (hMdis ha hb fun h=>hts (congrArg (fun z=>z.map f) h))
 have hF:=PartitionSupport.matching_boundary_family_bound (r:=3) (k:=k-1) (by decide) (by omega) F hFU hFno
 let D:=U\F
 let D':=D.map (Finset.mapEmbedding f).toEmbedding
 let T:=G.filter fun t=>t.card=3
 have hDcard:D.card+F.card=(3*(k-1)).choose 3:=by
   have H:=card_sdiff_add_card_eq_card hFU
   simpa [U,D] using H
 have hpascal:(3*(k-1)).choose 3=(3*k-4).choose 2+(3*(k-1)-1).choose 3:=by
   have H:=Nat.choose_succ_succ' (3*(k-1)-1) 2
   rw [show 3*(k-1)-1+1=3*(k-1) by omega] at H
   rw [show 3*k-4=3*(k-1)-1 by omega]
   exact H
 have hD:(3*k-4).choose 2≤D.card:=by omega
 have hsubD:D'⊆(B.powersetCard 3\G).filter (fun t=>t⊆B\e):=by
   intro t ht
   obtain ⟨a,ha,rfl⟩:=mem_map.mp ht
   have h3:a.card=3:=(mem_powersetCard.mp (mem_sdiff.mp ha).1).2
   have hsubset:a.map f⊆C:=by
     intro x hx
     obtain ⟨i,_,rfl⟩:=mem_map.mp hx
     exact hfC i
   refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨fun x hx=>(mem_sdiff.mp (hsubset hx)).1,by change (a.map f).card=3; rw [card_map,h3]⟩,?_⟩,hsubset⟩
   intro hG
   exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hG⟩)
 have HC:=card_le_card hsubD
 change (D.map (Finset.mapEmbedding f).toEmbedding).card≤_ at HC
 rw [card_map] at HC
 exact hD.trans HC

theorem deficitDoubleCount {ι X:Type*}[DecidableEq ι][DecidableEq X]
 (Q:Finset ι)(A:ι→Finset X)(M:Finset X)(deficit:ι→Nat)(cap:Nat)
 (hLo:∀ i∈Q,deficit i≤(M∩A i).card)
 (hUp:∀ x∈M,(Q.filter fun i=>x∈A i).card≤cap):
 (∑ i∈Q,deficit i)≤cap*M.card:=by
 classical
 calc
   _≤∑ i∈Q,(M∩A i).card:=sum_le_sum hLo
   _=∑ i∈Q,∑ x∈M,if x∈A i then (1:Nat) else 0:=by
     apply sum_congr rfl
     intro i hi
     have he:M∩A i=M.filter (fun x=>x∈A i):=by ext x;simp
     rw [he]
     simp [he]
   _=∑ x∈M,∑ i∈Q,if x∈A i then (1:Nat) else 0:=Finset.sum_comm
   _=∑ x∈M,(Q.filter fun i=>x∈A i).card:=by simp [Finset.sum_boole]
   _≤∑ x∈M,cap:=sum_le_sum hUp
   _=cap*M.card:=by simp [Nat.mul_comm]


end E1020Cap3

open Finset UV FinsetFamily
open E1020SmallPairDraft
namespace E1020Cap3

theorem restrictedPairUpper {N k:ℕ}(hk:5≤k)
 (B:Finset (Fin N))(G:Finset (Finset (Fin N)))(hB:B.card=3*k-1)
 (hsub:∀ e∈G,e⊆B)
 (hshift:∀ e∈G,∀ i j:Fin N,i∈B→i<j→j∈e→i∉e→insert i (e.erase j)∈G)
 (hno:¬ (G.filter fun e=>e.card=2).HasHypergraphMatching 4)
 (d:Finset (Fin N))(hdB:d⊆B)(hd:d.card=3):
 ((G.filter fun e=>e.card=2).filter fun e=>d⊆B\e).card≤9*k-18:=by
 classical
 let C:=B\d
 let F:=G.filter (fun e=>e⊆C)
 have hC:C.card=3*(k-1)-1:=by
    unfold C
    rw [card_sdiff_of_subset hdB,hB,hd]
    omega
 have hFsub:∀ e∈F,e⊆C:=fun e he=>(mem_filter.mp he).2
 have hFshift:∀ e∈F,∀ i j:Fin N,i∈C→i<j→j∈e→i∉e→insert i (e.erase j)∈F:=by
   intro e he i j hi hij hj hin
   refine mem_filter.mpr ⟨hshift _ (mem_filter.mp he).1 i j (mem_sdiff.mp hi).1 hij hj hin,?_⟩
   intro x hx
   rcases mem_insert.mp hx with rfl|hx
   · exact hi
   · exact hFsub e he (mem_erase.mp hx).2
 have hFno:¬ (F.filter fun e=>e.card=2).HasHypergraphMatching 4:=by
   rintro ⟨M,hM,hcard,hdis⟩
   exact hno ⟨M,fun e he=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (hM he)).1).1,(mem_filter.mp (hM he)).2⟩,hcard,hdis⟩
 have H:=pairBoundMatching (k:=k-1) (s:=3) (by omega) C hC F hFsub hFshift hFno
 have Heq:((3*(k-1)-1).choose 2-((3*(k-1)-1)-3).choose 2)=9*k-18:=by
   rw [capThree (k-1) (by omega)]
   omega
 rw [Heq] at H
 have HF:((G.filter fun e=>e.card=2).filter fun e=>d⊆B\e)=F.filter (fun e=>e.card=2):=by
   ext e
   simp only [F,C,mem_filter]
   constructor
   · rintro ⟨⟨he,h2⟩,h⟩
     refine ⟨⟨he,?_⟩,h2⟩
     intro x hx
     refine mem_sdiff.mpr ⟨hsub _ he hx,?_⟩
     intro hxd
     exact (mem_sdiff.mp (h hxd)).2 hx
   · rintro ⟨⟨he,h⟩,h2⟩
     refine ⟨⟨he,h2⟩,?_⟩
     intro x hx
     refine mem_sdiff.mpr ⟨hdB hx,?_⟩
     intro hxe
     exact (mem_sdiff.mp (h hxe)).2 hx
 rwa [HF]

theorem weightCapRestricted (k h:ℕ)(hk:5≤k)(hh:2*h≤k-1):
 h*(9*k-18)≤(3*k-4).choose 2:=by
 have HP:(k-1)*(9*k-18)≤(3*k-4)*(3*k-5):=by
   let j:=k-5
   rw [show k-1=j+4 by omega,show 9*k-18=9*j+27 by omega,
       show 3*k-4=3*j+11 by omega,show 3*k-5=3*j+10 by omega]
   nlinarith [Nat.zero_le j]
 have HC:=Nat.choose_succ_right_eq (3*k-4) 1
 change (3*k-4).choose 2*2=(3*k-4).choose 1*(3*k-4-1) at HC
 rw [Nat.choose_one_right,show 3*k-4-1=3*k-5 by omega] at HC
 have H: h*(9*k-18)*2≤(3*k-4).choose 2*2:=by
   calc
     _=(2*h)*(9*k-18):=by ring
     _≤(k-1)*(9*k-18):=Nat.mul_le_mul_right _ hh
     _≤(3*k-4)*(3*k-5):=HP
     _=_:=HC.symm
 exact Nat.le_of_mul_le_mul_right H (by decide)

end E1020Cap3

open Finset UV FinsetFamily
open E1020SmallPairDraft
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1
namespace E1020Cap3

theorem cap3Closure {N k n:ℕ}(hk:5≤k)
 (B:Finset (Fin N))(G:Finset (Finset (Fin N)))(hB:B.card=3*k-1)
 (hsize:∀ e∈G,e⊆B∧2≤e.card∧e.card≤3)
 (hshift:∀ e∈G,∀ i j:Fin N,i∈B→i<j→j∈e→i∉e→insert i (e.erase j)∈G)
 (hno:¬G.HasHypergraphMatching k)
 (hpair:¬(G.filter fun e=>e.card=2).HasHypergraphMatching 4)
 (hh:2*(n-B.card)≤k-1):
 (∑ e∈G,(n-B.card).choose (3-e.card))≤(3*k-1).choose 3:=by
 classical
 let P:=G.filter (fun e=>e.card=2)
 let D:=B.powersetCard 3\G
 let A:=fun e:Finset (Fin N)=>(B\e).powersetCard 3
 have hLo:∀ e∈P,(3*k-4).choose 2≤(D∩A e).card:=by
   intro e he
   have H:=selectedPairDisjointMissing (by omega) B hB G (fun e he=>(hsize e he).1) hno e (mem_filter.mp he).1 (mem_filter.mp he).2
   have E:D∩A e=D.filter (fun t=>t⊆B\e):=by
     ext t
     simp only [D,A,mem_inter,mem_sdiff,mem_powersetCard,mem_filter]
     tauto
   rwa [E]
 have hUp:∀ d∈D,(P.filter fun e=>d∈A e).card≤9*k-18:=by
   intro d hd
   have hdp:=mem_powersetCard.mp (mem_sdiff.mp hd).1
   have H:=restrictedPairUpper hk B G hB (fun e he=>(hsize e he).1) hshift hpair d hdp.1 hdp.2
   simpa only [A,mem_powersetCard,hdp.2,and_true,P] using H
 have H:=deficitDoubleCount P A D (fun _=>(3*k-4).choose 2) (9*k-18) hLo hUp
 simp only [sum_const,smul_eq_mul] at H
 have W:=weightCapRestricted k (n-B.card) hk hh
 have hw:(n-B.card)*P.card≤D.card:=by
   have Hmul:((n-B.card)*P.card)*(9*k-18)≤D.card*(9*k-18):=by
     calc
       _=P.card*((n-B.card)*(9*k-18)):=by ring
       _≤P.card*(3*k-4).choose 2:=Nat.mul_le_mul_left _ W
       _≤(9*k-18)*D.card:=H
       _=_:=Nat.mul_comm _ _
   exact Nat.le_of_mul_le_mul_right Hmul (by omega)
 rw [TraceRankThree.weight_affine G (fun e he=>(hsize e he).2) B.card n]
 let T:=G.filter (fun e=>e.card=3)
 have hT:T⊆B.powersetCard 3:=by
    intro e he
    exact mem_powersetCard.mpr ⟨(hsize e (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
 have hDT:D=B.powersetCard 3\T:=by
   ext e
   simp only [D,T,mem_sdiff,mem_powersetCard,mem_filter]
   tauto
 have HC:=card_sdiff_add_card_eq_card hT
 rw [←hDT,card_powersetCard,hB] at HC
 change T.card+(n-B.card)*P.card≤_
 omega

theorem exactCap3 : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1:=by
 intro N k t hk htlo htup hcross hfirst hlo B G hB hsize hshift hup hno h3 h4 hmass
 exact cap3Closure (by omega) B G hB hsize hshift hno h4 (by rw [hB];omega)

end E1020Cap3

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := E1020Cap3.exactCap3
