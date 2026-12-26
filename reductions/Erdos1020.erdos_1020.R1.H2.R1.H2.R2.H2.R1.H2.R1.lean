import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1

-- Credit: @kumagi

/-! Exclude low pair mass and pair matching number at most two for k ≥ 5.
Uses the actual parent partition bound and shifted pair bound credited there to
@pRizz and @aptimass, and the present sibling reduction proof.
The exact first star-dominated point has additional slack. -/

open Finset UV FinsetFamily
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1
namespace E1020SmallPairDraft

-- A selected pair consumes exactly two of the 3k-1 base vertices.
-- The remaining uniform triple family on 3(k-1) vertices has no
-- perfect (k-1)-matching. Apply the parent's partition-averaging lemma.
theorem selectedPairMissingTriples {N k:ℕ}(hk:2≤k)
 (B:Finset (Fin N))(hB:B.card=3*k-1)(G:Finset (Finset (Fin N)))
 (hsub:∀ t∈G,t⊆B)(hno:¬G.HasHypergraphMatching k)
 (e:Finset (Fin N))(he:e∈G)(he2:e.card=2):
 (G.filter fun t=>t.card=3).card+(3*k-4).choose 2≤(3*k-1).choose 3:=by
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
 have hTsub:T⊆B.powersetCard 3:=by
   intro t ht
   exact mem_powersetCard.mpr ⟨hsub t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
 have hDsub:D'⊆B.powersetCard 3:=by
   intro t ht
   obtain ⟨a,ha,rfl⟩:=mem_map.mp ht
   refine mem_powersetCard.mpr ⟨?_,?_⟩
   · intro z hz
     obtain ⟨i,_,rfl⟩:=mem_map.mp hz
     exact (mem_sdiff.mp (hfC i)).1
   · change (a.map f).card = 3
     rw [card_map]
     exact (mem_powersetCard.mp (mem_sdiff.mp ha).1).2
 have hdis:Disjoint T D':=by
   rw [disjoint_left]
   intro t ht hD'
   obtain ⟨a,ha,rfl⟩:=mem_map.mp hD'
   exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,(mem_filter.mp ht).1⟩)
 have H:=card_le_card (union_subset hTsub hDsub)
 rw [card_union_of_disjoint hdis,card_powersetCard,hB] at H
 change T.card+(D.map (Finset.mapEmbedding f).toEmbedding).card≤_ at H
 rw [card_map] at H
 change T.card + (3*k-4).choose 2 ≤ (3*k-1).choose 3
 omega
end E1020SmallPairDraft

open Finset UV FinsetFamily
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1
namespace E1020SmallPairDraft
-- Adapt the parent's TraceRankThree.pair_bound using an independent matching
-- cap s for the pair subfamily. All order-embedding argument is the same.
theorem pairBoundMatching {N k s : ℕ} (hs : 3*s+2≤3*k-1) (B : Finset (Fin N))
    (hB : B.card = 3*k-1) (G : Finset (Finset (Fin N)))
    (hsub : ∀ t ∈ G, t ⊆ B)
    (hshift : ∀ t ∈ G, ∀ i j : Fin N, i ∈ B → i < j → j ∈ t → i ∉ t →
        insert i (t.erase j) ∈ G)
    (hno : ¬ (G.filter fun t=>t.card=2).HasHypergraphMatching (s+1)) :
    (G.filter fun t => t.card = 2).card ≤ ((3*k-1).choose 2 - ((3*k-1)-s).choose 2) := by
  classical
  let b := 3*k-1
  let o := B.orderEmbOfFin hB
  let f : Fin b ↪ Fin N := o.toEmbedding
  let pairs := G.filter fun t => t.card = 2
  let F := pairs.preimage (Finset.map f) (Finset.map_injective f).injOn
  have hCard : F.card = pairs.card := by
    dsimp only [F]
    rw [card_preimage, filter_eq_self.mpr]
    intro t ht
    refine ⟨t.preimage f f.injective.injOn, ?_⟩
    rw [map_eq_image, image_preimage]
    apply filter_eq_self.mpr
    intro x hx
    change x ∈ Set.range (B.orderEmbOfFin hB)
    rw [range_orderEmbOfFin]
    exact hsub t (mem_filter.mp ht).1 hx
  have hF (t : Finset (Fin b)) (ht : t ∈ F) :
      t.map f ∈ G ∧ t.card = 2 := by
    have h := mem_filter.mp (mem_preimage.mp ht)
    simpa only [card_map] using h
  have hFshift (t : Finset (Fin b)) (ht : t ∈ F) (i j : Fin b)
      (hij : i < j) (hi : i ∉ t) (hj : j ∈ t) : (t ∪ {i}) \ {j} ∈ F := by
    have hi' : f i ∉ t.map f := by simpa
    have hj' : f j ∈ t.map f := mem_map.mpr ⟨j, hj, rfl⟩
    have hnew := hshift (t.map f) (hF t ht).1 (f i) (f j)
      (B.orderEmbOfFin_mem hB i) (o.strictMono hij) hj' hi'
    apply mem_preimage.mpr
    rw [Finset.map_sdiff, Finset.map_union, map_singleton, map_singleton]
    have heq : (t.map f ∪ {f i}) \ {f j} = insert (f i) ((t.map f).erase (f j)) := by
      ext x
      simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
      by_cases hx : x = f i
      · subst x
        simp [f.injective.ne hij.ne]
      · simp [hx, and_comm]
    rw [heq]
    exact mem_filter.mpr ⟨hnew, by
      rw [card_insert_of_notMem (fun h => hi' (mem_erase.mp h).2),
        card_erase_of_mem hj', card_map, (hF t ht).2]⟩
  have hFno : ¬ F.HasHypergraphMatching (s+1) := by
    rintro ⟨M,hM,hm,hdis⟩
    apply hno
    refine ⟨M.map (Finset.mapEmbedding f).toEmbedding, ?_, by simpa using hm, ?_⟩
    · intro t ht
      obtain ⟨a,ha,rfl⟩ := mem_map.mp ht
      refine mem_filter.mpr ⟨(hF a (hM ha)).1, ?_⟩
      change (a.map f).card = 2
      rw [card_map]
      exact (hF a (hM ha)).2
    · intro a ha c hc hac
      obtain ⟨a',ha',rfl⟩ := mem_map.mp ha
      obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
      exact (Finset.disjoint_map f).mpr (hdis ha' hc' fun h => hac (congrArg _ h))
  have h := GraphSupport.eg_shifted b s
    (by exact hs) le_rfl F
    (fun t ht => ⟨(hF t ht).2, fun i _ => i.isLt⟩) hFshift hFno
  rw [hCard] at h
  exact Nat.le_sub_of_add_le h

end E1020SmallPairDraft

open Finset UV FinsetFamily
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1
namespace E1020SmallPairDraft

theorem pairCapTwoArithmetic (k:ℕ)(hk:5≤k):
 (3*k-1).choose 2-((3*k-1)-2).choose 2=6*k-5:=by
 have H1:=Nat.choose_succ_succ' (3*k-2) 1
 have H2:=Nat.choose_succ_succ' (3*k-3) 1
 rw [show 3*k-2+1=3*k-1 by omega,Nat.choose_one_right] at H1
 rw [show 3*k-3+1=3*k-2 by omega,Nat.choose_one_right] at H2
 rw [show 3*k-1-2=3*k-3 by omega]
 norm_num at H1 H2
 omega

end E1020SmallPairDraft

open Finset UV FinsetFamily
open E1020SmallPairDraft
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1
namespace E1020StarPairDraft

-- The extra unit in the outside-vertex weight is handled universally for
-- k≥9; the exact crossover and its slack handle k=5,6,7,8.
theorem starWeightTimesPairCapTwo (k h:ℕ)(hk:9≤k)(hh:2*h≤k+1):
 h*(6*k-5)≤(3*k-4).choose 2:=by
 have HP:(k+1)*(6*k-5)≤(3*k-4)*(3*k-5):=by
   let j:=k-9
   rw [show k+1=j+10 by omega,show 6*k-5=6*j+49 by omega,
       show 3*k-4=3*j+23 by omega,show 3*k-5=3*j+22 by omega]
   nlinarith [Nat.zero_le j]
 have HC:=Nat.choose_succ_right_eq (3*k-4) 1
 change (3*k-4).choose 2*2=(3*k-4).choose 1*(3*k-4-1) at HC
 rw [Nat.choose_one_right,show 3*k-4-1=3*k-5 by omega] at HC
 have H: h*(6*k-5)*2≤(3*k-4).choose 2*2:=by
   calc
     _=(2*h)*(6*k-5):=by ring
     _≤(k+1)*(6*k-5):=Nat.mul_le_mul_right _ hh
     _≤(3*k-4)*(3*k-5):=HP
     _=_:=HC.symm
 exact Nat.le_of_mul_le_mul_right H (by decide)

theorem starPairCapTwoWithSlack (k t:ℕ)(hk:5≤k)(htlo:3*k≤t)
 (htup:t≤3*k+(k-1)/2)
 (hcross:(3*k-1).choose 3≤t.choose 3-(t-(k-1)).choose 3):
 (t-(3*k-1))*(6*k-5)+(3*k-1).choose 3≤
    (t.choose 3-(t-(k-1)).choose 3)+(3*k-4).choose 2:=by
 by_cases h9:9≤k
 · have H:=starWeightTimesPairCapTwo k (t-(3*k-1)) h9 (by omega)
   omega
 · have h8:k≤8:=by omega
   interval_cases k <;> norm_num at htlo htup <;> interval_cases t <;> norm_num [Nat.choose] at *
   
-- Strictly weaker than requiring the pair mass to be below the missing
-- bound alone: the star-dominated point has nonnegative slack.
theorem starLowPairMass (N k t:ℕ)(hk:2≤k)
 (hcross:(3*k-1).choose 3≤t.choose 3-(t-(k-1)).choose 3)
 (B:Finset (Fin N))(hB:B.card=3*k-1)(G:Finset (Finset (Fin N)))
 (hsize:∀ e∈G,e⊆B∧2≤e.card∧e.card≤3)(hno:¬G.HasHypergraphMatching k)
 (hmass:(t-B.card)*(G.filter fun e=>e.card=2).card+(3*k-1).choose 3≤
    (t.choose 3-(t-(k-1)).choose 3)+(3*k-4).choose 2):
 (∑ edge∈G,(t-B.card).choose (3-edge.card))≤t.choose 3-(t-(k-1)).choose 3:=by
 classical
 rw [TraceRankThree.weight_affine G (fun e he=>(hsize e he).2) B.card t]
 by_cases he:(G.filter fun e=>e.card=2).Nonempty
 · obtain ⟨e,he⟩:=he
   have H:=selectedPairMissingTriples hk B hB G (fun e he=>(hsize e he).1) hno e
       (mem_filter.mp he).1 (mem_filter.mp he).2
   omega
 · have hc:(G.filter fun e=>e.card=2).card=0:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
   rw [hc,Nat.mul_zero,add_zero]
   have hsub:(G.filter fun e=>e.card=3)⊆B.powersetCard 3:=by
     intro e he
     exact mem_powersetCard.mpr ⟨(hsize e (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
   have H:=card_le_card hsub
   rw [card_powersetCard,hB] at H
   exact H.trans hcross

theorem starSidePairMatchingTwo (N k t:ℕ)(hk:5≤k)
 (htlo:3*k≤t)(htup:t≤3*k+(k-1)/2)
 (hcross:(3*k-1).choose 3≤t.choose 3-(t-(k-1)).choose 3)
 (B:Finset (Fin N))(hB:B.card=3*k-1)(G:Finset (Finset (Fin N)))
 (hsize:∀ e∈G,e⊆B∧2≤e.card∧e.card≤3)
 (hshift:∀ e∈G,∀ i j:Fin N,i∈B→i<j→j∈e→i∉e→insert i (e.erase j)∈G)
 (hno:¬G.HasHypergraphMatching k)
 (hpair:¬(G.filter fun e=>e.card=2).HasHypergraphMatching 3):
 (∑ edge∈G,(t-B.card).choose (3-edge.card))≤t.choose 3-(t-(k-1)).choose 3:=by
 have hp:=pairBoundMatching (s:=2) (by omega : 3*2+2≤3*k-1) B hB G
       (fun e he=>(hsize e he).1) hshift hpair
 rw [pairCapTwoArithmetic k hk] at hp
 have H:=starPairCapTwoWithSlack k t hk htlo htup hcross
 apply starLowPairMass N k t (by omega) hcross B hB G hsize hno
 rw [hB]
 exact (Nat.add_le_add_right (Nat.mul_le_mul_left (t-(3*k-1)) hp) _).trans H

end E1020StarPairDraft

open Finset UV FinsetFamily
open E1020StarPairDraft
namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1

/- Draft: reuse selected-pair triple deficiency and shifted pair bound
   from the sibling work, with slack of the first star-dominated point.
   Cover small weighted pair mass uniformly and matching-cap-two for k≥5.
   Split exact remaining domain into small k=3/4 and large k>=5.
-/

def H1 : Prop :=
  ∀ N k t : ℕ, 3 ≤ k → 3*k ≤ t → t ≤ 3*k + (k-1)/2 →
    (3*k-1).choose 3 ≤ t.choose 3 - (t-(k-1)).choose 3 →
    (∀ m, 3*k ≤ m → m < t → m.choose 3 - (m-(k-1)).choose 3 < (3*k-1).choose 3) →
    ∀ (B : Finset (Fin N)) (G : Finset (Finset (Fin N))),
    B.card = 3*k-1 →
    (∀ e ∈ G, e ⊆ B ∧ 2 ≤ e.card ∧ e.card ≤ 3) →
    (∀ e ∈ G, ∀ i j : Fin N, i ∈ B → i < j → j ∈ e → i ∉ e →
      insert i (e.erase j) ∈ G) →
    (∀ e ∈ G, e.card < 3 → ∀ i ∈ B, i ∉ e → insert i e ∈ G) →
    ¬ G.HasHypergraphMatching k →
    k ≤ 4 →
    (t.choose 3-(t-(k-1)).choose 3)+(3*k-4).choose 2 <
      (t-B.card)*(G.filter fun e=>e.card=2).card+(3*k-1).choose 3 →
    (∑ edge ∈ G, (t-B.card).choose (3-edge.card)) ≤ (t.choose 3 - (t-(k-1)).choose 3)


def H2 : Prop :=
  ∀ N k t : ℕ, 3 ≤ k → 3*k ≤ t → t ≤ 3*k + (k-1)/2 →
    (3*k-1).choose 3 ≤ t.choose 3 - (t-(k-1)).choose 3 →
    (∀ m, 3*k ≤ m → m < t → m.choose 3 - (m-(k-1)).choose 3 < (3*k-1).choose 3) →
    ∀ (B : Finset (Fin N)) (G : Finset (Finset (Fin N))),
    B.card = 3*k-1 →
    (∀ e ∈ G, e ⊆ B ∧ 2 ≤ e.card ∧ e.card ≤ 3) →
    (∀ e ∈ G, ∀ i j : Fin N, i ∈ B → i < j → j ∈ e → i ∉ e →
      insert i (e.erase j) ∈ G) →
    (∀ e ∈ G, e.card < 3 → ∀ i ∈ B, i ∉ e → insert i e ∈ G) →
    ¬ G.HasHypergraphMatching k →
    5 ≤ k →
    (G.filter fun e=>e.card=2).HasHypergraphMatching 3 →
    (t.choose 3-(t-(k-1)).choose 3)+(3*k-4).choose 2 <
      (t-B.card)*(G.filter fun e=>e.card=2).card+(3*k-1).choose 3 →
    (∑ edge ∈ G, (t-B.card).choose (3-edge.card)) ≤ (t.choose 3 - (t-(k-1)).choose 3)


theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1.H2 := by
 classical
 intro h1 h2 N k t hk htlo htup hcross hfirst B G hB hsize hshift hup hno
 by_cases hs:(t-B.card)*(G.filter fun e=>e.card=2).card+(3*k-1).choose 3≤
      (t.choose 3-(t-(k-1)).choose 3)+(3*k-4).choose 2
 · exact starLowPairMass N k t (by omega) hcross B hB G hsize hno hs
 by_cases hsmall:k≤4
 · exact h1 N k t hk htlo htup hcross hfirst B G hB hsize hshift hup hno hsmall (by omega)
 by_cases h3:(G.filter fun e=>e.card=2).HasHypergraphMatching 3
 · exact h2 N k t hk htlo htup hcross hfirst B G hB hsize hshift hup hno (by omega) h3 (by omega)
 · exact starSidePairMatchingTwo N k t (by omega) htlo htup hcross B hB G hsize hshift hno h3
end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1
