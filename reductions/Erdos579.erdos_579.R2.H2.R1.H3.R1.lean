import OMAReductions.R_Erdos579_erdos_579_R2_H2_R1
import Mathlib
-- Credit: @kumagi
/- Reduction by a finite core peeling lemma and a high-relative-density gate.
Any 4-core peeling loses at most 4*alpha vertices per side. For nearly
complete cuts the mixed-link condition alone yields a linear independent
set, by finding two 3-vertex paths with all cross edges. -/
namespace OMA.R_Erdos579_erdos_579_R2_H2_R1_H3_R1
open Filter SimpleGraph Finset
open scoped Classical BigOperators
theorem indepHalf {V:Type*}[DecidableEq V][Fintype V](G:SimpleGraph V)(A:Finset V)
 (h:∀ x∈A,∀ y∈A,∀ z∈A,G.Adj x y→G.Adj x z→y=z):
 ∃ I:Finset V,I⊆A ∧ G.IsIndepSet I ∧ A.card≤2*I.card:=by
 classical
 induction A using Finset.strongInductionOn with
 | _ A ih =>
   by_cases he:A=∅
   · subst A
     exact ⟨∅,by simp,by simp,by simp⟩
   obtain ⟨x,hx⟩:=Finset.nonempty_iff_ne_empty.mpr he
   let N:=A.filter (G.Adj x)
   have hN:N.card≤1:=by
     rw [card_le_one]
     intro y hy z hz
     exact h x hx y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 (mem_filter.mp hy).2 (mem_filter.mp hz).2
   let B:=A \ (insert x N)
   have hxB:x∉B:=by simp [B]
   have hbA:B⊆A:=sdiff_subset
   have hBA:B⊂A:=Finset.ssubset_iff_subset_ne.mpr ⟨hbA,fun H=>hxB (H.symm ▸ hx)⟩
   obtain ⟨I,hIB,hI,hcard⟩:=ih B hBA (fun a ha b hb c hc=>h a (hbA ha) b (hbA hb) c (hbA hc))
   have hxI:x∉I:=fun hi=>hxB (hIB hi)
   refine ⟨insert x I,insert_subset hx (hIB.trans hbA),?_,?_⟩
   · rw [isIndepSet_iff]
     intro u hu v hv huv ha
     simp only [mem_coe,mem_insert] at hu hv
     rcases hu with rfl|hu <;> rcases hv with rfl|hv
     · exact huv rfl
     · exact (mem_sdiff.mp (hIB hv)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hbA (hIB hv),ha⟩))
     · exact (mem_sdiff.mp (hIB hu)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hbA (hIB hu),ha.symm⟩))
     · exact hI hu hv huv ha
   · have hBAunion:B∪insert x N=A:=by
       ext y
       simp [B,N]
       grind
     have hsum:=card_union_le B (insert x N)
     rw [hBAunion] at hsum
     have hh:=card_insert_le x N
     rw [card_insert_of_notMem hxI]
     omega

theorem p3Exists {V:Type*}[DecidableEq V][Fintype V](G:SimpleGraph V)(A:Finset V)
 (hA:2*G.indepNum<A.card):
 ∃ x∈A,∃ y∈A,∃ z∈A,y≠z ∧ G.Adj x y ∧ G.Adj x z:=by
 classical
 by_contra! H
 obtain ⟨I,_,hi,hc⟩:=indepHalf G A (by
   intro x hx y hy z hz hxy hxz
   by_contra hne
   exact H x hx y hy z hz hne hxy hxz)
 have hn:=hi.card_le_indepNum
 omega


theorem missingCount {V:Type*}[DecidableEq V](G:SimpleGraph V)(A B:Finset V):
 ((A×ˢB).filter (fun p=>¬G.Adj p.1 p.2)).card =
 ∑ a∈A,(B.filter (fun b=>¬G.Adj a b)).card := by
 classical
 simp only [card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]

theorem relativeDenseGate {V:Type*}[DecidableEq V][Fintype V](G:SimpleGraph V)(A B:Finset V)
 (hab:Disjoint A B)
 (hmix:∀ x∈A,∀ y∈B,∀ S:Set V,S⊆↑(A∪B)→S⊆G.commonNeighbors x y→
   ∀ u∈S,∀ v∈S,u≠v→(S∩G.commonNeighbors u v).Subsingleton)
 (hden:16*((A×ˢB).filter (fun p=>¬G.Adj p.1 p.2)).card≤A.card*B.card):
 min A.card B.card≤4*G.indepNum:=by
 classical
 by_contra! H
 have hA:A.card>4*G.indepNum:=lt_of_lt_of_le H (min_le_left _ _)
 have hB:B.card>4*G.indepNum:=lt_of_lt_of_le H (min_le_right _ _)
 let miss (a:V):=B.filter (fun b=>¬G.Adj a b)
 let W:=A.filter fun a=>8*(miss a).card≤B.card
 let D:=A.filter fun a=>¬(8*(miss a).card≤B.card)
 have hD:D.card*B.card≤8*∑ a∈A,(miss a).card:=by
   calc
     _ = ∑ _a∈D,B.card:=by simp
     _ ≤ ∑ a∈D,8*(miss a).card:=by
       apply sum_le_sum
       intro a ha
       exact le_of_lt (lt_of_not_ge (mem_filter.mp ha).2)
     _ ≤ ∑ a∈A,8*(miss a).card:=sum_le_sum_of_subset (filter_subset _ _)
     _ = _:=by rw [mul_sum]
 have hds:D.card+W.card=A.card:=by
   simpa [D,W,add_comm] using (card_filter_add_card_filter_not (s:=A) (fun a=>8*(miss a).card≤B.card))
 have hsum:=missingCount G A B
 change _ = ∑ a∈A,(miss a).card at hsum
 rw [hsum] at hden
 have h2D: (2*D.card)*B.card≤A.card*B.card:=by
   have h2:=Nat.mul_le_mul_left 2 hD
   rw [←mul_assoc] at h2
   exact h2.trans (by simpa [←mul_assoc] using hden)
 have hdhalf:2*D.card≤A.card:=le_of_not_gt (fun h=>not_le.mpr (Nat.mul_lt_mul_of_pos_right h (by omega : 0 < B.card)) h2D)
 have hW:2*G.indepNum<W.card:=by omega
 obtain ⟨x,hx,a,ha,c,hc,hac,hxa,hxc⟩:=p3Exists G W hW
 have hxA: x∈A:=(mem_filter.mp hx).1
 have haA: a∈A:=(mem_filter.mp ha).1
 have hcA: c∈A:=(mem_filter.mp hc).1
 let C:=B \ (miss x ∪ miss a ∪ miss c)
 have hCsub:C⊆B:=sdiff_subset
 have hCcard:C.card=B.card-(miss x ∪ miss a ∪ miss c).card:=by
   apply card_sdiff_of_subset
   exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
 have hu:=card_union_le (miss x ∪ miss a) (miss c)
 have hu2:=card_union_le (miss x) (miss a)
 have hxmiss:8*(miss x).card≤B.card:=(mem_filter.mp hx).2
 have hamiss:8*(miss a).card≤B.card:=(mem_filter.mp ha).2
 have hcmiss:8*(miss c).card≤B.card:=(mem_filter.mp hc).2
 have hlarge:2*G.indepNum<C.card:=by omega
 obtain ⟨y,hy,b,hb,d,hd,hbd,hyb,hyd⟩:=p3Exists G C hlarge
 have hyB:=hCsub hy
 have hbB:=hCsub hb
 have hdB:=hCsub hd
 have cross (u:V)(hu:u∈miss x ∪ miss a ∪ miss c) : u∉C:=fun hh=>(mem_sdiff.mp hh).2 hu
 have gx (u:V)(hu:u∈C):G.Adj x u:=by
   by_contra hn
   exact cross u (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hCsub hu,hn⟩))) hu
 have ga (u:V)(hu:u∈C):G.Adj a u:=by
   by_contra hn
   exact cross u (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hCsub hu,hn⟩))) hu
 have gc (u:V)(hu:u∈C):G.Adj c u:=by
   by_contra hn
   exact cross u (mem_union_right _ (mem_filter.mpr ⟨hCsub hu,hn⟩)) hu
 let S:Set V:={a,c,b,d}
 have hS:S⊆↑(A∪B):=by
   intro u hu
   simp [S] at hu
   rcases hu with rfl|rfl|rfl|rfl
   · exact mem_union_left _ haA
   · exact mem_union_left _ hcA
   · exact mem_union_right _ hbB
   · exact mem_union_right _ hdB
 have hlink:S⊆G.commonNeighbors x y:=by
   intro u hu
   simp [S] at hu
   apply G.mem_commonNeighbors.mpr
   rcases hu with rfl|rfl|rfl|rfl
   · exact ⟨hxa,(ga y hy).symm⟩
   · exact ⟨hxc,(gc y hy).symm⟩
   · exact ⟨gx _ hb,hyb⟩
   · exact ⟨gx _ hd,hyd⟩
 have hs:=hmix x hxA y hyB S hS hlink a (by simp [S]) c (by simp [S]) hac
 exact hbd (hs (show b∈S∩G.commonNeighbors a c from ⟨by simp [S],G.mem_commonNeighbors.mpr ⟨ga b hb,gc b hb⟩⟩)
   (show d∈S∩G.commonNeighbors a c from ⟨by simp [S],G.mem_commonNeighbors.mpr ⟨ga d hd,gc d hd⟩⟩))


theorem crossLoss {V:Type*}[DecidableEq V][Fintype V](G:SimpleGraph V)(A B A' B':Finset V)
 (ha:A'⊆A)(hb:B'⊆B):
 ((A×ˢB).filter fun p=>G.Adj p.1 p.2).card≤
 ((A'×ˢB').filter fun p=>G.Adj p.1 p.2).card+
 (Fintype.card V)*((A\A').card+(B\B').card):=by
 classical
 let E:=(A×ˢB).filter fun p=>G.Adj p.1 p.2
 let F:=(A'×ˢB').filter fun p=>G.Adj p.1 p.2
 let LA:=(A\A')×ˢ(univ:Finset V)
 let LB:=(univ:Finset V)×ˢ(B\B')
 have hs:E⊆F∪LA∪LB:=by
   intro p hp
   obtain ⟨hpa,hpb⟩:= mem_product.mp (mem_filter.mp hp).1
   have he: G.Adj p.1 p.2 := (mem_filter.mp hp).2
   by_cases h1:p.1∈A'
   · by_cases h2:p.2∈B'
     · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h1,h2⟩,he⟩))
     · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨hpb,h2⟩⟩)
   · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hpa,h1⟩,mem_univ _⟩))
 have hh:=card_le_card hs
 have h1:=card_union_le (F∪LA) LB
 have h2:=card_union_le F LA
 have haC:LA.card=(A\A').card*Fintype.card V:=by simp [LA]
 have hbC:LB.card=Fintype.card V*(B\B').card:=by simp [LB]
 change E.card≤F.card+Fintype.card V*((A\A').card+(B\B').card)
 rw [haC] at h2
 rw [hbC] at h1
 rw [mul_add,mul_comm (Fintype.card V) (A\A').card]
 omega

theorem densePeelTransfer (n r i e e' lost : Nat)
 (hr:0<r)(hn:n>0)(hd:n^2≤r*e)(hl:e≤e'+n*lost)(hlo:lost≤8*i)
 (hsmall:16*r*i<n):n^2≤(2*r)*e':=by
 have hL:16*r*i*n<n*n:=Nat.mul_lt_mul_of_pos_right hsmall hn
 have hR:r*e≤r*(e'+n*(8*i)):=by
   apply Nat.mul_le_mul_left
   exact hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlo) _)
 nlinarith only [hL,hR,hd]

theorem highCutBound (n r a b e i:Nat)(hn:0<n)(hd:n^2≤r*e)
 (he:e≤a*b)(ha:a≤n)(hb:b≤n)(h:min a b≤4*i):n≤(4*r)*i:=by
 have hAB:a*b≤ min a b*n:=by
   by_cases hh:a≤b
   · rw [min_eq_left hh]
     exact Nat.mul_le_mul_left _ hb
   · rw [min_eq_right (by omega)]
     rw [mul_comm a b]
     exact Nat.mul_le_mul_left _ ha
 have h1:n^2≤r*(min a b*n):=hd.trans (Nat.mul_le_mul_left r (he.trans hAB))
 have h2:r*(min a b*n)≤r*((4*i)*n):=Nat.mul_le_mul_left r (Nat.mul_le_mul_right n h)
 have hs:n*n≤((4*r)*i)*n:=by
   simpa [pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h1.trans h2
 exact le_of_not_gt (fun hh=>not_le.mpr (Nat.mul_lt_mul_of_pos_right hh hn) hs)


/-- Core peeling with a bound on the discarded vertices from the usual
degeneracy coloring of the peeled set. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
    ∃ A' : Finset (Fin n), A' ⊆ A ∧ (A \ A').card ≤ 4 * G.indepNum ∧
      ∀ x ∈ A', 4 ≤ (A'.filter (fun a => G.Adj x a)).card

/-- The dense cut residual after peeling and the relative density gate. -/
def H2 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)), Disjoint A B →
      n ^ 2 ≤ r * ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card →
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ((A : Set (Fin n)) ∩ G.commonNeighbors u v).Subsingleton) →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v → ((B : Set (Fin n)) ∩ G.commonNeighbors u v).Subsingleton) →
      (∀ x ∈ A, ∀ y ∈ B, ∀ S : Set (Fin n), S ⊆ ↑(A ∪ B) →
        S ⊆ G.commonNeighbors x y →
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (S ∩ G.commonNeighbors u v).Subsingleton) →
      (∀ x ∈ A, 4 ≤ (A.filter (fun a => G.Adj x a)).card) →
      (∀ y ∈ B, 4 ≤ (B.filter (fun b => G.Adj y b)).card) →
      A.card * B.card < 16 * ((A ×ˢ B).filter (fun p => ¬G.Adj p.1 p.2)).card →
      n ≤ k * G.indepNum


theorem main : H1 → H2 → OMA.R_Erdos579_erdos_579_R2_H2_R1.H3 := by
  intro peel residual r hr
  obtain ⟨k,hk,hcut⟩:=residual (2*r) (by omega)
  refine ⟨max (16*r) k,by omega,?_⟩
  filter_upwards [hcut] with n hn
  intro G A B hab hd hA hB hm
  by_cases hbig:n≤(16*r)*G.indepNum
  · exact hbig.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hsmall:16*r*G.indepNum<n:=lt_of_not_ge hbig
  have hn0:0<n:=by omega
  obtain ⟨A',ha,hla,hda⟩:=peel n G A
  obtain ⟨B',hb,hlb,hdb⟩:=peel n G B
  have hLoss:=crossLoss G A B A' B' ha hb
  rw [Fintype.card_fin] at hLoss
  have hLost : (A\A').card+(B\B').card≤8*G.indepNum:=by omega
  have hden':n^2≤(2*r)*((A'×ˢB').filter fun p=>G.Adj p.1 p.2).card:=
    densePeelTransfer n r G.indepNum _ _ _ hr hn0 hd hLoss hLost hsmall
  have hab':Disjoint A' B':=Finset.disjoint_left.mpr (fun _ hx hy=>Finset.disjoint_left.mp hab (ha hx) (hb hy))
  have hA':∀ u∈A',∀ v∈A',u≠v→((A':Set (Fin n))∩G.commonNeighbors u v).Subsingleton:=by
    intro u hu v hv huv z hz w hw
    exact hA u (ha hu) v (ha hv) huv ⟨ha hz.1,hz.2⟩ ⟨ha hw.1,hw.2⟩
  have hB':∀ u∈B',∀ v∈B',u≠v→((B':Set (Fin n))∩G.commonNeighbors u v).Subsingleton:=by
    intro u hu v hv huv z hz w hw
    exact hB u (hb hu) v (hb hv) huv ⟨hb hz.1,hz.2⟩ ⟨hb hw.1,hw.2⟩
  have hm':∀ x∈A',∀ y∈B',∀ S:Set (Fin n),S⊆↑(A'∪B')→S⊆G.commonNeighbors x y→
      ∀ u∈S,∀ v∈S,u≠v→(S∩G.commonNeighbors u v).Subsingleton:=by
    intro x hx y hy S hs hl
    exact hm x (ha hx) y (hb hy) S (fun z hz=>union_subset_union ha hb (hs hz)) hl
  by_cases hrel:16*((A'×ˢB').filter (fun p=>¬G.Adj p.1 p.2)).card≤A'.card*B'.card
  · have hi:=relativeDenseGate G A' B' hab' hm' hrel
    have hE:((A'×ˢB').filter fun p=>G.Adj p.1 p.2).card≤A'.card*B'.card:=by
      rw [←card_product]
      exact card_filter_le _ _
    have hAc:A'.card≤n:=by simpa using card_le_univ A'
    have hBc:B'.card≤n:=by simpa using card_le_univ B'
    have H:=highCutBound n (2*r) A'.card B'.card _ G.indepNum hn0 hden' hE hAc hBc hi
    exact False.elim (not_le.mpr hsmall (H.trans (Nat.mul_le_mul_right _ (by omega))))
  · have H:=hn G A' B' hab' hden' hA' hB' hm' hda hdb (lt_of_not_ge hrel)
    exact H.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
end OMA.R_Erdos579_erdos_579_R2_H2_R1_H3_R1
