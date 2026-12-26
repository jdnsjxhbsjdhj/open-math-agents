import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/- Reduction by minimum-edge Ramsey subgraphs, their forced minimum
nonzero degree, and localization across edge blocks meeting in at most
one vertex. -/
open SimpleGraph Finset
open scoped Classical
namespace OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1_H2_R1
theorem containsEndpoint {V:Type*} {n:Nat}(A B:SimpleGraph V)(u v:V)
 (hinter:A.edgeSet∩B.edgeSet={s(u,v)})
 (hcopy:(completeBipartiteGraph (Fin n) (Fin n)).IsContained A)
 (hnot:¬(completeBipartiteGraph (Fin n) (Fin n)).IsContained (A\B)):
 ∃ f:(completeBipartiteGraph (Fin n) (Fin n)).Copy A,∃ t,f t=u :=by
 classical
 obtain ⟨f⟩:=hcopy
 refine ⟨f,?_⟩
 by_contra! H
 apply hnot
 refine ⟨⟨⟨f,?_⟩,f.injective'⟩⟩
 intro a b hab
 have ha:=f.toHom.map_adj hab
 change A.Adj (f a) (f b) ∧ ¬ B.Adj (f a) (f b)
 refine ⟨ha,fun hb=>?_⟩
 have he:s(f a,f b)∈A.edgeSet∩B.edgeSet:=⟨ha,hb⟩
 rw [hinter,Set.mem_singleton_iff,Sym2.eq_iff] at he
 rcases he with he|he
 · exact H a he.1
 · exact H b he.2

theorem bicliqueDegree {V:Type*}[Fintype V] {n:Nat}(A:SimpleGraph V)
 (f:(completeBipartiteGraph (Fin n) (Fin n)).Copy A)(t:Fin n ⊕ Fin n):
 n≤A.degree (f t):=by
 classical
 rcases t with i|j
 · let S:Finset V:=univ.image (fun j:Fin n=>f (Sum.inr j))
   have hS:S⊆A.neighborFinset (f (Sum.inl i)):=by
     intro x hx
     obtain ⟨a,_,rfl⟩:=mem_image.mp hx
     exact (A.mem_neighborFinset _ _).mpr (f.toHom.map_adj (by simp [completeBipartiteGraph_adj]))
   have hs:S.card=n:=by
     rw [show S=univ.image (fun j:Fin n=>f (Sum.inr j)) from rfl,card_image_of_injective]
     · simp
     · intro a b h
       exact Sum.inr.inj (f.injective' h)
   rw [←card_neighborFinset_eq_degree]
   conv_lhs => rw [←hs]
   exact card_le_card hS
 · let S:Finset V:=univ.image (fun i:Fin n=>f (Sum.inl i))
   have hS:S⊆A.neighborFinset (f (Sum.inr j)):=by
     intro x hx
     obtain ⟨a,_,rfl⟩:=mem_image.mp hx
     exact (A.mem_neighborFinset _ _).mpr (f.toHom.map_adj (by simp [completeBipartiteGraph_adj]))
   have hs:S.card=n:=by
     rw [show S=univ.image (fun i:Fin n=>f (Sum.inl i)) from rfl,card_image_of_injective]
     · simp
     · intro a b h
       exact Sum.inl.inj (f.injective' h)
   rw [←card_neighborFinset_eq_degree]
   conv_lhs => rw [←hs]
   exact card_le_card hS

theorem criticalDegree {V:Type*}[Fintype V] {n:Nat}(F:SimpleGraph V)
 (h:∀ e∈F.edgeSet,∃ A B:SimpleGraph V,A.edgeSet∪B.edgeSet=F.edgeSet ∧ A.edgeSet∩B.edgeSet={e} ∧
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained A ∧
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained B ∧
    ¬(completeBipartiteGraph (Fin n) (Fin n)).IsContained (A\B) ∧
    ¬(completeBipartiteGraph (Fin n) (Fin n)).IsContained (B\A))
 (u v:V)(huv:F.Adj u v):2*n-1≤F.degree u:=by
 classical
 obtain ⟨A,B,hunion,hinter,hA,hB,hnA,hnB⟩:=h s(u,v) huv
 obtain ⟨f,t,ht⟩:=containsEndpoint A B u v hinter hA hnA
 obtain ⟨g,s,hs⟩:=containsEndpoint B A u v (by rw [Set.inter_comm,hinter]) hB hnB
 have hda:=bicliqueDegree A f t
 have hdb:=bicliqueDegree B g s
 rw [ht] at hda
 rw [hs] at hdb
 have hF:A.neighborFinset u∪B.neighborFinset u=F.neighborFinset u:=by
   ext x
   simp only [mem_union,mem_neighborFinset]
   have H:s(u,x)∈A.edgeSet∪B.edgeSet↔s(u,x)∈F.edgeSet:=by rw [hunion]
   exact H
 have hI:(A.neighborFinset u∩B.neighborFinset u).card≤1:=by
   rw [card_le_one]
   intro x hx y hy
   have hx':s(u,x)∈A.edgeSet∩B.edgeSet:=⟨(A.mem_neighborFinset _ _).mp (mem_inter.mp hx).1,(B.mem_neighborFinset _ _).mp (mem_inter.mp hx).2⟩
   have hy':s(u,y)∈A.edgeSet∩B.edgeSet:=⟨(A.mem_neighborFinset _ _).mp (mem_inter.mp hy).1,(B.mem_neighborFinset _ _).mp (mem_inter.mp hy).2⟩
   rw [hinter,Set.mem_singleton_iff] at hx' hy'
   have H:=hx'.trans hy'.symm
   rw [Sym2.eq_iff] at H
   rcases H with h|h
   · exact h.2
   · exact h.2.trans h.1
 have hcard:=card_union_add_card_inter (A.neighborFinset u) (B.neighborFinset u)
 rw [hF,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at hcard
 omega


set_option maxHeartbeats 600000 in
theorem criticalOfMinimal (n m:Nat)(G:SimpleGraph (Fin m))
  (hG:∀ R:SimpleGraph (Fin m), R≤G→
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∨
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained (G \ R))
  (minG:∀ A:SimpleGraph (Fin m), A≤G→ A.edgeSet⊂G.edgeSet→
    ¬(∀ R:SimpleGraph (Fin m), R≤A→
      (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∨
      (completeBipartiteGraph (Fin n) (Fin n)).IsContained (A \ R))):
(∀ e ∈ G.edgeSet, ∃ A B : SimpleGraph (Fin m),
    A.edgeSet ∪ B.edgeSet = G.edgeSet ∧ A.edgeSet ∩ B.edgeSet = {e} ∧
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained A ∧
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained B ∧
    ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (A \ B) ∧
    ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (B \ A)) := by
  classical
  intro e he
  let E : SimpleGraph (Fin m) := fromEdgeSet {e}
  have ee : E.edgeSet = {e} := by
    rw [show E = fromEdgeSet {e} from rfl, edgeSet_fromEdgeSet]
    have hnd : e ∉ Sym2.diagSet := G.not_isDiag_of_mem_edgeSet he
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  have el : E ≤ G := edgeSet_subset_edgeSet.mp (by rw [ee]; exact Set.singleton_subset_iff.mpr he)
  have hd : ¬ (∀ R : SimpleGraph (Fin m), R ≤ G \ E →
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∨
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained ((G \ E) \ R)) := by
    apply minG _ sdiff_le
    rw [edgeSet_sdiff, ee]
    exact ⟨Set.sdiff_subset, fun hsub => (hsub he).2 rfl⟩
  simp only [not_forall, not_or] at hd
  obtain ⟨R, hr, ha, hb⟩ := hd
  have rl : R ≤ G := hr.trans sdiff_le
  have ra := (hG R rl).resolve_left ha
  have rb := (hG (R ⊔ E) (sup_le rl el)).resolve_right (by
    intro h
    apply hb
    apply h.mono_right
    rw [← edgeSet_subset_edgeSet, edgeSet_sdiff, edgeSet_sup, edgeSet_sdiff, edgeSet_sdiff]
    tauto_set)
  have hr' := edgeSet_mono hr
  have hel := edgeSet_mono el
  rw [edgeSet_sdiff] at hr'
  refine ⟨R ⊔ E, G \ R, ?_, ?_, rb, ra, ?_, ?_⟩
  · rw [edgeSet_sup, edgeSet_sdiff]
    tauto_set
  · rw [edgeSet_sup, edgeSet_sdiff, ← ee]
    tauto_set
  · intro h
    apply ha
    apply h.mono_right
    rw [← edgeSet_subset_edgeSet, edgeSet_sdiff, edgeSet_sup, edgeSet_sdiff]
    tauto_set
  · intro h
    apply hb
    apply h.mono_right
    simp only [← edgeSet_subset_edgeSet, edgeSet_sdiff, edgeSet_sup]
    tauto_set

/-- A graph containing a copy of a biclique with both parts of size at least two in an edge union
meeting in at most one vertex contains a copy in one side.
Consequently two avoidant colorings can be glued across such an edge
partition. This child replaces the asymptotic bound by a finite
block-localization lemma. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ m (A B : SimpleGraph (Fin m)),
    Disjoint A.edgeSet B.edgeSet →
    ({v | ∃ w, A.Adj v w} ∩ {v | ∃ w, B.Adj v w} : Set (Fin m)).Subsingleton →
    (∃ R : SimpleGraph (Fin m), R ≤ A ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (A \ R)) →
    (∃ R : SimpleGraph (Fin m), R ≤ B ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (B \ R)) →
    ∃ R : SimpleGraph (Fin m), R ≤ A ⊔ B ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained ((A ⊔ B) \ R)

/-- The original coloring problem restricted to the high-degree
edge-block core. -/
def H2 : Prop :=
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n → ∀ m : ℕ, ∀ F : SimpleGraph (Fin m),
    (∀ e ∈ F.edgeSet, ∃ A B : SimpleGraph (Fin m),
    A.edgeSet ∪ B.edgeSet = F.edgeSet ∧ A.edgeSet ∩ B.edgeSet = {e} ∧
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained A ∧ (completeBipartiteGraph (Fin n) (Fin n)).IsContained B ∧
    ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (A \ B) ∧ ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (B \ A)) → (∀ u v, F.Adj u v → 2*n-1 ≤ F.degree u) →
    (∀ A B : SimpleGraph (Fin m), A ⊔ B = F → A.edgeSet.Nonempty → B.edgeSet.Nonempty →
      Disjoint A.edgeSet B.edgeSet → ¬ ({v | ∃ w, A.Adj v w} ∩ {v | ∃ w, B.Adj v w} : Set (Fin m)).Subsingleton) →
    C * F.edgeSet.ncard < n ^ 3 * 2 ^ n →
    ∃ R : SimpleGraph (Fin m), R ≤ F ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∧ ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (F \ R)


set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro hglue ⟨C,N,hC,hcol⟩
  refine ⟨C,max N 2,hC,?_⟩
  intro n hn m F _ hbudget
  have hn2:2≤n:=le_trans (le_max_right _ _) hn
  have hnN:N≤n:=le_trans (le_max_left _ _) hn
  let Forces (G : SimpleGraph (Fin m)) : Prop :=
    ∀ R : SimpleGraph (Fin m), R ≤ G →
      (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∨
      (completeBipartiteGraph (Fin n) (Fin n)).IsContained (G \ R)
  by_contra! hncol
  have hF:Forces F:=by
    intro R hR
    by_contra! HH
    obtain ⟨f⟩:=hncol R hR HH.1
    exact HH.2.false f
  let S : Set ℕ := {k | ∃ G : SimpleGraph (Fin m), G ≤ F ∧
    G.edgeSet.ncard = k ∧ Forces G}
  obtain ⟨G,hGF,hmin,hG⟩:=Nat.sInf_mem (s:=S) ⟨_,F,le_rfl,rfl,hF⟩
  have minG (A:SimpleGraph (Fin m))(hA:A≤G)(hproper:A.edgeSet⊂G.edgeSet):¬Forces A:=by
    intro hh
    have H:=Nat.sInf_le (s:=S) ⟨A,hA.trans hGF,rfl,hh⟩
    rw [←hmin] at H
    exact (Set.ncard_lt_ncard hproper).not_ge H
  have hp:=criticalOfMinimal n m G hG minG
  have hdeg:∀ u v,G.Adj u v→2*n-1≤G.degree u:=criticalDegree G hp
  have hsep:∀ A B : SimpleGraph (Fin m), A ⊔ B = G → A.edgeSet.Nonempty → B.edgeSet.Nonempty →
      Disjoint A.edgeSet B.edgeSet → ¬ ({v | ∃ w, A.Adj v w} ∩ {v | ∃ w, B.Adj v w} : Set (Fin m)).Subsingleton := by
    intro A B hAB ha hb hab hint
    have haG:A≤G:=hAB ▸ le_sup_left
    have hbG:B≤G:=hAB ▸ le_sup_right
    obtain ⟨a,hae⟩:=ha
    obtain ⟨b,hbe⟩:=hb
    have hpa:A.edgeSet⊂G.edgeSet:=⟨edgeSet_mono haG,fun H=>Set.disjoint_left.mp hab (H (edgeSet_mono hbG hbe)) hbe⟩
    have hpb:B.edgeSet⊂G.edgeSet:=⟨edgeSet_mono hbG,fun H=>Set.disjoint_left.mp hab hae (H (edgeSet_mono haG hae))⟩
    have hcA:=minG A haG hpa
    have hcB:=minG B hbG hpb
    have hA:∃ R : SimpleGraph (Fin m), R ≤ A ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (A \ R):=by
      unfold Forces at hcA
      simp only [not_forall,not_or] at hcA
      obtain ⟨R,hR,hnR,hnb⟩:=hcA
      exact ⟨R,hR,hnR,hnb⟩
    have hB:∃ R : SimpleGraph (Fin m), R ≤ B ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (B \ R):=by
      unfold Forces at hcB
      simp only [not_forall,not_or] at hcB
      obtain ⟨R,hR,hnR,hnb⟩:=hcB
      exact ⟨R,hR,hnR,hnb⟩
    obtain ⟨R,hR,hnoA,hnoB⟩:=hglue n hn2 m A B hab hint hA hB
    rw [hAB] at hR hnoB
    exact (hG R hR).elim hnoA hnoB
  have hbudgetG:C*G.edgeSet.ncard<n^3*2^n:=
    (Nat.mul_le_mul_left C (Set.ncard_le_ncard (edgeSet_mono hGF))).trans_lt hbudget
  obtain ⟨R,hR,hra,hrb⟩:=hcol n hnN m G hp hdeg hsep hbudgetG
  exact (hG R hR).elim hra hrb
end OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1_H2_R1
