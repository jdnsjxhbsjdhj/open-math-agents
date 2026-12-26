import OMAReductions.R_Erdos628_erdos_628_R2_H2_R1

-- Credit: @kumagi

/-! In the edge-partition branch, obstruction implies double-criticality.
The classical common-color and local degree bounds of Kawarabayashi, Pedersen
and Toft, Double-critical graphs and complete minors, EJC 17 (2010), R87
(arXiv:0810.3133, Corollary 1 and Propositions 1,7–9,11–12), give stricter
requirements. Adaptation uses the registered parent natural-number rank interface. -/

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
namespace E628DoubleCriticalDraft

-- The finite rank interface is exactly the one in the registered parent.
theorem edgeRankTwo {V : Type} [DecidableEq V] (G : SimpleGraph V) (r : Finset V → ℕ)
 (minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ,
   (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧ (S.image c).card=n} (r S))
 {u v:V}(had:G.Adj u v):r {u,v}=2:=by
 obtain ⟨c,hc,he⟩:=(minimum {u,v}).1
 have hne:=hc u (by simp) v (by simp) had
 simpa [hne] using he.symm

theorem doubleCriticalRank {V : Type} [Fintype V] [DecidableEq V]
 (G : SimpleGraph V) (W:Finset V) (r : Finset V→ℕ)
 (minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ,
   (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧ (S.image c).card=n} (r S))
 (k:ℕ)(hk:3≤k)(hW:r W=k)
 (ns:∀ S⊆W,2≤r S→ r (W\S)<k-1)
 {u v:V}(hu:u∈W)(hv:v∈W)(had:G.Adj u v):
 r (W\{u,v})=k-2:=by
 have hpair:({u,v}:Finset V)⊆W:=insert_subset hu (singleton_subset_iff.mpr hv)
 have h2:=edgeRankTwo G r minimum had
 have hlow:=ns {u,v} hpair h2.ge
 obtain ⟨_,un,_,_⟩:=join_facts G r minimum
 have hup:=un (W\{u,v}) {u,v}
 rw [sdiff_union_of_subset hpair,hW,h2] at hup
 omega

-- Standard common-color property of double-critical graphs, with a proof
-- by recoloring the neighbors of u in one missing common-neighbor color.
-- The proof works directly with the parent natural-number color rank.
theorem commonColorInEveryColoring {V : Type} [DecidableEq V]
 (G : SimpleGraph V) (W:Finset V) (r : Finset V→ℕ)
 (minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ,
   (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧ (S.image c).card=n} (r S))
 (k:ℕ)(hk:3≤k)(hW:r W=k)
 {u v:V}(hu:u∈W)(hv:v∈W)(had:G.Adj u v)
 (c:V→ℕ)
 (hc:∀ p∈W\{u,v},∀ q∈W\{u,v},G.Adj p q→c p≠c q)
 (hcard:((W\{u,v}).image c).card=k-2)
 (a:ℕ)(ha:a∈(W\{u,v}).image c):
 ∃ z∈W\{u,v},G.Adj u z∧G.Adj v z∧c z=a:=by
 classical
 let T:=W\{u,v}
 change ∀ p∈T,∀ q∈T,G.Adj p q→c p≠c q at hc
 change (T.image c).card=k-2 at hcard
 change a∈T.image c at ha
 change ∃ z∈T,G.Adj u z∧G.Adj v z∧c z=a
 by_contra! hno
 let fresh:ℕ:=(T.image c).sup id+1
 have hfresh:fresh∉T.image c:=by
   intro hh
   have H: id fresh≤(T.image c).sup id:=Finset.le_sup hh
   change (T.image c).sup id+1≤_ at H
   omega
 have hfa:fresh≠a:=fun h=>hfresh (h.symm ▸ ha)
 let R:=T.filter fun x=>c x=a∧G.Adj u x
 let d (x:V):ℕ:=if x=u then a else if x=v ∨ x∈R then fresh else c x
 have du:d u=a:=by simp [d]
 have dv:d v=fresh:=by simp [d,had.ne.symm]
 have memT (x:V)(hx:x∈W)(hxu:x≠u)(hxv:x≠v):x∈T:=by
   simp [T,hx,hxu,hxv]
 have neither (x:V)(hx:x∈T):x≠u∧x≠v:=by
   simpa [T] using (mem_sdiff.mp hx).2
 have dt (x:V)(hx:x∈T):d x=if x∈R then fresh else c x:=by
   obtain ⟨hxu,hxv⟩:=neither x hx
   simp [d,hxu,hxv]
 have fresh_ne (x:V)(hx:x∈T):fresh≠c x:=fun h=>hfresh (h.symm ▸ mem_image_of_mem c hx)
 have huProper (x:V)(hx:x∈W)(e:G.Adj u x):d u≠d x:=by
   rw [du]
   by_cases he:x=v
   · subst x;rw [dv];exact hfa.symm
   have hxT:=memT x hx e.ne.symm he
   rw [dt x hxT]
   by_cases hr:x∈R
   · rw [if_pos hr];exact hfa.symm
   · rw [if_neg hr]
     intro h
     exact hr (mem_filter.mpr ⟨hxT,h.symm,e⟩)
 have hvProper (x:V)(hx:x∈W)(e:G.Adj v x):d v≠d x:=by
   rw [dv]
   by_cases he:x=u
   · subst x;rw [du];exact hfa
   have hxT:=memT x hx he e.ne.symm
   rw [dt x hxT]
   have hr:x∉R:=by
     intro H
     have HH:=(mem_filter.mp H).2
     exact hno x hxT HH.2 e HH.1
   rw [if_neg hr]
   exact fresh_ne x hxT
 have hproper:∀ p∈W,∀ q∈W,G.Adj p q→d p≠d q:=by
   intro p hp q hq e
   by_cases hpu:p=u
   · subst p;exact huProper q hq e
   by_cases hpv:p=v
   · subst p;exact hvProper q hq e
   by_cases hqu:q=u
   · subst q;exact (huProper p hp e.symm).symm
   by_cases hqv:q=v
   · subst q;exact (hvProper p hp e.symm).symm
   have hpT:=memT p hp hpu hpv
   have hqT:=memT q hq hqu hqv
   rw [dt p hpT,dt q hqT]
   by_cases hpR:p∈R <;> by_cases hqR:q∈R
   · exfalso
     exact hc p hpT q hqT e ((mem_filter.mp hpR).2.1.trans (mem_filter.mp hqR).2.1.symm)
   · rw [if_pos hpR,if_neg hqR];exact fresh_ne q hqT
   · rw [if_neg hpR,if_pos hqR];exact (fresh_ne p hpT).symm
   · rw [if_neg hpR,if_neg hqR];exact hc p hpT q hqT e
 have himg:W.image d⊆insert fresh (T.image c):=by
   intro z hz
   obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
   by_cases hxu:x=u
   · subst x;rw [du];exact mem_insert_of_mem ha
   by_cases hxv:x=v
   · subst x;rw [dv];exact mem_insert_self _ _
   have hxT:=memT x hx hxu hxv
   rw [dt x hxT]
   split
   · exact mem_insert_self _ _
   · exact mem_insert_of_mem (mem_image_of_mem c hxT)
 have hnew:=(minimum W).2 ⟨d,hproper,rfl⟩
 have H:=card_le_card himg
 rw [card_insert_of_notMem hfresh,hcard] at H
 omega

theorem commonNeighborColorCover {V : Type} [DecidableEq V] (G : SimpleGraph V)
 (W:Finset V) (u v:V) (c:V→ℕ)
 (h:∀ a∈(W\{u,v}).image c,∃ z∈W\{u,v},G.Adj u z∧G.Adj v z∧c z=a):
 ((W\{u,v}).image c).card≤(W.filter fun z=>G.Adj u z∧G.Adj v z).card:=by
 classical
 let C:=W.filter fun z=>G.Adj u z∧G.Adj v z
 have H:(W\{u,v}).image c⊆C.image c:=by
   intro a ha
   obtain ⟨z,hz,huz,hvz,hc⟩:=h a ha
   exact mem_image.mpr ⟨z,mem_filter.mpr ⟨(mem_sdiff.mp hz).1,huz,hvz⟩,hc⟩
 exact (card_le_card H).trans card_image_le
end E628DoubleCriticalDraft

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
namespace E628DoubleCriticalDraft

section
variable {V:Type} [instFT : Fintype V] [DecidableEq V] (G:SimpleGraph V) (W:Finset V) (r:Finset V→ℕ)
variable (minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ,
   (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧ (S.image c).card=n} (r S))
variable (k:ℕ)(hk:3≤k)(hW:r W=k)
variable (ns:∀ S⊆W,2≤r S→ r (W\S)<k-1)
include instFT r minimum k hk hW ns

-- For each edge, all k-2 colors occur on common neighbors, with the same
-- actual proper coloring of the complement of the edge.
theorem edgeColorSpec {u x:V}(hu:u∈W)(hx:x∈W)(had:G.Adj u x):
 ∃ c:V→ℕ,
   (∀ p∈W\{u,x},∀ q∈W\{u,x},G.Adj p q→c p≠c q)∧
   ((W\{u,x}).image c).card=k-2∧
   (∀ a∈(W\{u,x}).image c,∃ z∈W\{u,x},G.Adj u z∧G.Adj x z∧c z=a):=by
 obtain ⟨c,hc,hcard⟩:=(minimum (W\{u,x})).1
 rw [doubleCriticalRank G W r minimum k hk hW ns hu hx had] at hcard
 exact ⟨c,hc,hcard,commonColorInEveryColoring G W r minimum k hk hW hu hx had c hc hcard⟩

theorem edgeCommonLower {u x:V}(hu:u∈W)(hx:x∈W)(had:G.Adj u x):
 k-2≤(W.filter fun z=>G.Adj u z∧G.Adj x z).card:=by
 obtain ⟨c,_,hc,h⟩:=edgeColorSpec G W r minimum k hk hW ns hu hx had
 simpa only [hc] using commonNeighborColorCover G W u x c h

-- Oriented path in the complement of N(u): if x,y share u but are
-- nonadjacent, y must have a second nonneighbor z that is adjacent to x.
-- In particular the local complement has no vertex of degree one.
theorem localMissingAnother {u x y:V}(hu:u∈W)(hx:x∈W)(hy:y∈W)
 (hux:G.Adj u x)(huy:G.Adj u y)(hxy:x≠y)(hn:¬G.Adj x y):
 ∃ z∈W,G.Adj u z∧G.Adj x z∧z≠y∧¬G.Adj y z:=by
 obtain ⟨c,hc,_,hcover⟩:=edgeColorSpec G W r minimum k hk hW ns hu hx hux
 have hyT:y∈W\{u,x}:=by simp [hy,huy.ne.symm,hxy.symm]
 obtain ⟨z,hz,huz,hxz,hcz⟩:=hcover (c y) (mem_image_of_mem c hyT)
 have hne:z≠y:=fun he=>hn (he ▸ hxz)
 exact ⟨z,(mem_sdiff.mp hz).1,huz,hxz,hne,fun had=>hc y hyT z hz had hcz.symm⟩

theorem minDegreeAtLeastKPlusOne
 (crit:∀ v∈W,r (W.erase v)<k)
 (gap:∀ Q⊆W,G.IsClique (Q:Set V)→Q.card<k)
 (u:V)(hu:u∈W):
 k+1≤(W.filter (G.Adj u)).card:=by
 classical
 let N:=W.filter (G.Adj u)
 have huN:u∉N:=by simp [N]
 have hNW:N⊆W:=filter_subset _ _
 have hNnon:N.Nonempty:=by
   by_contra! h
   have he:N=∅:=h
   have hn:∀ y∈W.erase u,¬G.Adj u y:=by
     intro y hy had
     have H:y∈N:=mem_filter.mpr ⟨(mem_erase.mp hy).2,had⟩
     rw [he] at H
     exact notMem_empty _ H
   have H:=isolateLow G r minimum (show 2≤k by omega) u (W.erase u) hn (crit u hu)
   rw [insert_erase hu,hW] at H
   omega
 obtain ⟨x,hx⟩:=hNnon
 have hCommon (y:V)(hy:y∈N):k-2≤(N.filter (G.Adj y)).card:=by
   have H:=edgeCommonLower G W r minimum k hk hW ns hu (hNW hy) (mem_filter.mp hy).2
   have he:N.filter (G.Adj y)=W.filter fun z=>G.Adj u z∧G.Adj y z:=by
     ext z;simp [N,and_assoc]
   rwa [he]
 have hNk:k-1≤N.card:=by
   have H:=hCommon x hx
   have hn:x∉N.filter (G.Adj x):=by simp
   have hsub:insert x (N.filter (G.Adj x))⊆N:=insert_subset hx (filter_subset _ _)
   have hh:=card_le_card hsub
   rw [card_insert_of_notMem hn] at hh
   omega
 by_contra! hsmall
 change N.card < k+1 at hsmall
 have hcl:G.IsClique (N:Set V):=by
   intro a ha b hb hne
   by_contra hn
   have haN:a∈N:=ha
   have hbN:b∈N:=hb
   obtain ⟨z,hz,huz,hbz,hza,hnaz⟩:=localMissingAnother G W r minimum k hk hW ns hu
       (hNW hbN) (hNW haN) (mem_filter.mp hbN).2 (mem_filter.mp haN).2 hne.symm (fun h=>hn h.symm)
   have hzN:z∈N:=mem_filter.mpr ⟨hz,huz⟩
   let C:=N.filter (G.Adj a)
   have H:=hCommon a haN
   change k-2≤C.card at H
   have hzB:z≠b:=hbz.ne.symm
   have hCdis:Disjoint C {a,b,z}:=by
     apply Finset.disjoint_left.mpr
     intro p hp hq
     have haP: G.Adj a p:=(mem_filter.mp hp).2
     simp only [mem_insert,mem_singleton] at hq
     rcases hq with rfl|rfl|rfl
     · exact haP.ne rfl
     · exact hn haP
     · exact hnaz haP
   have hT:({a,b,z}:Finset V).card=3:=by simp [hne,hza.symm,hzB.symm]
   have hsub:C∪{a,b,z}⊆N:=by
     apply union_subset (filter_subset _ _)
     exact insert_subset haN (insert_subset hbN (singleton_subset_iff.mpr hzN))
   have hC:=card_le_card hsub
   rw [card_union_of_disjoint hCdis,hT] at hC
   omega
 have hcl':G.IsClique ((insert u N:Finset V):Set V):=by
   intro a ha b hb hne
   simp only [mem_coe,mem_insert] at ha hb
   rcases ha with rfl|ha <;> rcases hb with rfl|hb
   · contradiction
   · exact (mem_filter.mp hb).2
   · exact ((mem_filter.mp ha).2).symm
   · exact hcl ha hb hne
 have K:=gap (insert u N) (insert_subset hu hNW) hcl'
 rw [card_insert_of_notMem huN] at K
 omega
end
end E628DoubleCriticalDraft

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
namespace E628DoubleCriticalDraft
section
variable {V:Type} [instFT : Fintype V] [DecidableEq V] (G:SimpleGraph V) (W:Finset V) (r:Finset V→ℕ)
variable (minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ,
   (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧ (S.image c).card=n} (r S))
variable (k:ℕ)(hk:3≤k)(hW:r W=k)
variable (ns:∀ S⊆W,2≤r S→ r (W\S)<k-1)
variable (crit:∀ v∈W,r (W.erase v)<k)
include instFT r minimum k hk hW ns crit

-- The existing registered antiRank lemma already guarantees an edge
-- outside every closed neighborhood. With an edge deletion rank k-2,
-- the apex can therefore cost one color and the neighborhood at most k-3.
theorem neighborhoodRankUpper
 (nj:∀ D⊆W,D.Nonempty→(W\D).Nonempty→
    ¬(∀ p∈W\D,∀ q∈D,G.Adj p q))
 (u:V)(hu:u∈W):
 r (W.filter (G.Adj u))+3≤k:=by
 classical
 let N:=W.filter (G.Adj u)
 let B:=insert u N
 have hNW:N⊆W:=filter_subset _ _
 have hBW:B⊆W:=insert_subset hu hNW
 have hsize:2≤W.card:=by have H:=rankSmall G r minimum W;omega
 have crit':∀ v∈W,r (W.erase v)<r W:=by simpa only [hW] using crit
 have hub:∀ x∈B,u≠x→G.Adj u x:=by
   intro x hx hne
   rcases mem_insert.mp hx with h|h
   · exact (hne h.symm).elim
   · exact (mem_filter.mp h).2
 have hAnti:2≤r (W\B):=antiRank G r minimum crit' nj hsize u hu hBW hub
 have hEdge:∃ x∈W\B,∃ y∈W\B,G.Adj x y:=by
   by_contra! h
   have H:r (W\B)≤((W\B).image (fun _=>0)).card:=
     (minimum _).2 ⟨fun _=>0,fun x hx y hy had=>(h x hx y hy had).elim,rfl⟩
   have hsub:(W\B).image (fun _=>(0:ℕ))⊆{0}:=by
     intro z hz
     obtain ⟨x,_,rfl⟩:=mem_image.mp hz
     exact mem_singleton_self _
   have H':=((card_le_card hsub):((W\B).image (fun _=>(0:ℕ))).card≤({0}:Finset ℕ).card)
   rw [card_singleton] at H'
   omega
 obtain ⟨x,hx,y,hy,e⟩:=hEdge
 have hxy:=doubleCriticalRank G W r minimum k hk hW ns (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 e
 have hBsub:B⊆W\{x,y}:=by
   intro z hz
   refine mem_sdiff.mpr ⟨hBW hz,?_⟩
   intro hh
   rcases mem_insert.mp hh with he|he
   · exact (mem_sdiff.mp hx).2 (he ▸ hz)
   · have he':z=y:=mem_singleton.mp he
     exact (mem_sdiff.mp hy).2 (he' ▸ hz)
 obtain ⟨mono,_,_,_⟩:=join_facts G r minimum
 have hB:=mono hBsub
 have H:=apexLower G r minimum u N fun z hz=>(mem_filter.mp hz).2
 change r N+1≤r B at H
 change r N+3≤k
 omega

-- The local chromatic condition also gives a strict clique gap: a clique
-- of size k-1 would leave rank at most one outside. Any outside vertex
-- would then have degree at most k-1, contradicting the proven lower bound.
theorem noCliqueKMinusOne
 (gap:∀ Q⊆W,G.IsClique (Q:Set V)→Q.card<k)
 (Q:Finset V)(hQ:Q⊆W)(hcl:G.IsClique (Q:Set V)):
 Q.card+1<k:=by
 classical
 by_contra! hb
 have hq:=gap Q hQ hcl
 have hcard:Q.card=k-1:=by omega
 obtain ⟨c,hc,he⟩:=(minimum Q).1
 have hinj:Set.InjOn c (Q:Set V):=by
   intro x hx y hy h
   by_contra hn
   exact hc x hx y hy (hcl hx hy hn) h
 have hcCard:(Q.image c).card=Q.card:=card_image_of_injOn hinj
 have hr:r Q=k-1:=by omega
 have low:=flipSide ns Q hQ (show k-1≤r Q by omega)
 have hWcard:=rankSmall G r minimum W
 have hexists:(W\Q).Nonempty:=by
   have H:=card_sdiff_add_card_eq_card hQ
   exact card_pos.mp (by omega)
 obtain ⟨x,hx⟩:=hexists
 have hxx:x∈W:=(mem_sdiff.mp hx).1
 have hNsub:W.filter (G.Adj x)⊆Q:=by
   intro y hy
   by_contra hyn
   have hyD:y∈W\Q:=mem_sdiff.mpr ⟨(mem_filter.mp hy).1,hyn⟩
   have hsub:({x,y}:Finset V)⊆W\Q:=insert_subset hx (singleton_subset_iff.mpr hyD)
   obtain ⟨mono,_,_,_⟩:=join_facts G r minimum
   have H:=mono hsub
   rw [edgeRankTwo G r minimum (mem_filter.mp hy).2] at H
   omega
 have hmin:=minDegreeAtLeastKPlusOne G W r minimum k hk hW ns crit gap x hxx
 have H:=card_le_card hNsub
 omega

-- Every neighborhood contains an edge when k≥3, by the common-color
-- property. Combined with the upper rank bound this excludes k≤4.
theorem fiveOrMore
 (nj:∀ D⊆W,D.Nonempty→(W\D).Nonempty→
    ¬(∀ p∈W\D,∀ q∈D,G.Adj p q))
 (gap:∀ Q⊆W,G.IsClique (Q:Set V)→Q.card<k)
 (u:V)(hu:u∈W):5≤k:=by
 classical
 let N:=W.filter (G.Adj u)
 have hN:=minDegreeAtLeastKPlusOne G W r minimum k hk hW ns crit gap u hu
 change k+1≤N.card at hN
 obtain ⟨x,hx⟩:=card_pos.mp (show 0<N.card by omega)
 have hxc:=edgeCommonLower G W r minimum k hk hW ns hu (mem_filter.mp hx).1 (mem_filter.mp hx).2
 obtain ⟨z,hz⟩:=card_pos.mp (show 0<(W.filter fun z=>G.Adj u z∧G.Adj x z).card by omega)
 have hsub:({x,z}:Finset V)⊆N:=by
   have hzN:z∈N:=mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
   exact insert_subset hx (singleton_subset_iff.mpr hzN)
 obtain ⟨mono,_,_,_⟩:=join_facts G r minimum
 have hlo:=mono hsub
 rw [edgeRankTwo G r minimum (mem_filter.mp hz).2.2] at hlo
 have hhi:=neighborhoodRankUpper G W r minimum k hk hW ns crit nj u hu
 change r N+3≤k at hhi
 omega

end
end E628DoubleCriticalDraft

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1 E628DoubleCriticalDraft
namespace OMA.R_Erdos628_erdos_628_R2_H2_R1_H2_R1

/- Source-only reduction draft. The a=2 and b=2 cases are double-critical.
   Structural conditions follow the classical results in Kawarabayashi,
   Pedersen and Toft, Double-critical graphs and complete minors,
   Electron. J. Combin. 17 (2010), R87; arXiv:0810.3133,
   Corollary 1 and Propositions 1, 7--9, 11--12.
   Do not claim mathematical novelty for these standard facts. -/

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : Finset V),
    let r := fun S : Finset V => (G.induce (S : Set V)).chromaticNumber.toNat
    (∀ v ∈ W, r (W.erase v) < r W) →
    (∀ D ⊆ W, D.Nonempty → (W \ D).Nonempty →
      ¬ (∀ p ∈ W \ D, ∀ q ∈ D, G.Adj p q)) →
    2 * r W ≤ W.card + 1 →
    (∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < r W) →
    ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b = r W + 1 →
    (∀ i j : ℕ, ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) →
      ∃ X ⊆ W, let B := W \ X
        r X + 1 = i ∧ (∀ T ⊆ W, r T < i → T.card ≤ X.card) ∧
        r B = j ∧ (∀ T ⊆ W, j ≤ r T → B.card ≤ T.card) ∧
        (∀ t ∈ B, r (B.erase t) < j) ∧
        (∀ t ∈ B, ∃ D ⊆ W, r D = i ∧ (∀ u ∈ D, r (D.erase u) < i) ∧ D ∩ B = {t}) ∧
        (∃ U ⊆ B, (∀ u ∈ U, ∀ w ∈ B, u ≠ w → G.Adj u w) ∧
          5 * j ≤ 3 * B.card + 2 * U.card ∧ (i = 2 → U = ∅)) ∧
        ∃ z ∈ X, ∃ v ∈ B, ¬ G.Adj z v ∧
          r (X.erase z) + 1 = i ∧ r (insert v (X.erase z)) = i ∧
          r (insert z (B.erase v)) + 1 = j ∧
          ∃ C ⊆ W, r C = i ∧ (∀ u ∈ C, r (C.erase u) < i) ∧
            C ∩ B = {v} ∧ z ∉ C ∧ r (W \ C) + 1 = j) →
    (a = 2 ∨ b = 2) →
    5 ≤ r W →
    (∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card + 1 < r W) →
    (∀ u ∈ W, r W + 1 ≤ (W.filter (G.Adj u)).card ∧
      r (W.filter (G.Adj u)) + 3 ≤ r W) →
      ∃ S ⊆ W, a ≤ r S ∧ b ≤ r (W \ S)


def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : Finset V),
    let r := fun S : Finset V => (G.induce (S : Set V)).chromaticNumber.toNat
    (∀ v ∈ W, r (W.erase v) < r W) →
    (∀ D ⊆ W, D.Nonempty → (W \ D).Nonempty →
      ¬ (∀ p ∈ W \ D, ∀ q ∈ D, G.Adj p q)) →
    2 * r W ≤ W.card + 1 →
    (∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < r W) →
    ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → a + b = r W + 1 →
    (∀ i j : ℕ, ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) →
      ∃ X ⊆ W, let B := W \ X
        r X + 1 = i ∧ (∀ T ⊆ W, r T < i → T.card ≤ X.card) ∧
        r B = j ∧ (∀ T ⊆ W, j ≤ r T → B.card ≤ T.card) ∧
        (∀ t ∈ B, r (B.erase t) < j) ∧
        (∀ t ∈ B, ∃ D ⊆ W, r D = i ∧ (∀ u ∈ D, r (D.erase u) < i) ∧ D ∩ B = {t}) ∧
        (∃ U ⊆ B, (∀ u ∈ U, ∀ w ∈ B, u ≠ w → G.Adj u w) ∧
          5 * j ≤ 3 * B.card + 2 * U.card ∧ (i = 2 → U = ∅)) ∧
        ∃ z ∈ X, ∃ v ∈ B, ¬ G.Adj z v ∧
          r (X.erase z) + 1 = i ∧ r (insert v (X.erase z)) = i ∧
          r (insert z (B.erase v)) + 1 = j ∧
          ∃ C ⊆ W, r C = i ∧ (∀ u ∈ C, r (C.erase u) < i) ∧
            C ∩ B = {v} ∧ z ∉ C ∧ r (W \ C) + 1 = j) →
      ∃ S ⊆ W, a ≤ r S ∧ b ≤ r (W \ S)


theorem main : H1 → H2 → OMA.R_Erdos628_erdos_628_R2_H2_R1.H2 := by
 classical
 intro h1 h2 V _ _ G W r crit nj hs gap a b ha hb bal hwit
 by_cases hsmall:a=2∨b=2
 · by_contra hbad
   have ns0:∀ S⊆W,a≤r S→ r (W\S)<b:=by
     intro S hS hge
     exact lt_of_not_ge (fun h=>hbad ⟨S,hS,hge,h⟩)
   have ns:∀ S⊆W,2≤r S→ r (W\S)<r W-1:=by
     intro S hS hge
     rcases hsmall with hA|hB
     · have hb':b=r W-1:=by omega
       rw [←hb']
       exact ns0 S hS (hA.symm ▸ hge)
     · have ha':a=r W-1:=by omega
       rw [←ha']
       exact flipSide ns0 S hS (hB.symm ▸ hge)
   have minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ,
     (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧ (S.image c).card=n} (r S):=
     color_minimum G
   have hk:3≤r W:=by omega
   have hcard:=rankSmall G r minimum W
   obtain ⟨u,hu⟩:=card_pos.mp (show 0<W.card by omega)
   have h5:=fiveOrMore G W r minimum (r W) hk rfl ns crit nj gap u hu
   have hg:∀ Q⊆W,G.IsClique (Q:Set V)→Q.card+1<r W:=
     noCliqueKMinusOne G W r minimum (r W) hk rfl ns crit gap
   have hdeg:∀ u∈W,r W+1≤(W.filter (G.Adj u)).card∧
       r (W.filter (G.Adj u))+3≤r W:=by
     intro u hu
     exact ⟨minDegreeAtLeastKPlusOne G W r minimum (r W) hk rfl ns crit gap u hu,
       neighborhoodRankUpper G W r minimum (r W) hk rfl ns crit nj u hu⟩
   exact hbad (h1 V G W crit nj hs gap a b ha hb bal hwit hsmall h5 hg hdeg)
 · exact h2 V G W crit nj hs gap a b (by omega) (by omega) bal hwit
end OMA.R_Erdos628_erdos_628_R2_H2_R1_H2_R1
