import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Three independent doubled classes consume all six units of the
independence budget. Every remaining vertex has a nonempty support
on those three classes. A singleton support has at most two
vertices; each larger support determines all exterior neighbors
and occurs at most once in a twin-free maximal graph. Thus only
ten other classes could occur, contradicting at least fourteen
classes. Two nonadjacent doubled classes also leave at most five
single classes avoiding both, giving the stated degree budget.
Separate the cores with and without an edge between doubled
classes, with only the respective three possible target templates. -/
open Finset SimpleGraph
open scoped Classical BigOperators
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ n : ℕ, 14 ≤ n → n ≤ 16 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2) →
  let P := Q.comap f
  let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →
  (∀ v, 4 ≤ P.degree v ∧ P.degree v ≤ 6) →
  (∀ i,1≤w i ∧ w i≤2) → (∑ i:Fin n,w i)=18 →
  (∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6) →
  (∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6) →
  (∀ v,P.degree v=4→
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    6≤(X.filter fun x=>(S.filter (P.Adj x)).card=1).card) →
  (∃ x y:Fin n,w x=2∧w y=2∧Q.Adj x y)→
  (∀ A⊆univ.filter (fun i=>w i=2),Q.IsIndepSet (A:Set (Fin n))→A.card≤2)→
  (∀ x y:Fin n,x≠y→w x=2→w y=2→¬Q.Adj x y→
    (univ.filter fun i=>w i=1).card+2*(((univ.filter fun i=>w i=2).filter (Q.Adj x)).card+
      ((univ.filter fun i=>w i=2).filter (Q.Adj y)).card)≤17)→
  ∃ q∈([0x6660a6524b512c8698694cd33380408006121,0x25d01ad04bc0d730eb0e922b0ba050a100001,0x3099309660d38332401803482130660c084033] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true

def H2 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ n : ℕ, 16 ≤ n → n ≤ 17 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2) →
  let P := Q.comap f
  let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →
  (∀ v, 4 ≤ P.degree v ∧ P.degree v ≤ 6) →
  (∀ i,1≤w i ∧ w i≤2) → (∑ i:Fin n,w i)=18 →
  (∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6) →
  (∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6) →
  (∀ v,P.degree v=4→
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    6≤(X.filter fun x=>(S.filter (P.Adj x)).card=1).card) →
  (∀ x y:Fin n,w x=2→w y=2→¬Q.Adj x y)→
  ∃ q∈([0x1613219570c23d09828633c808844428445a08,0xc0f2319864a06d0398f31f07a00202020e100,0x1f80005c20d822c319258e29a001060971a0cf2] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true

theorem d12degrees {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(hw:∀ i,1≤w i∧w i≤2)
 (hdeg:∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6):
 let D:Finset (Fin n):=univ.filter fun i=>w i=2
 let C:Finset (Fin n):=univ.filter fun i=>w i=1
 ∀ v,4≤2*(D.filter (Q.Adj v)).card+(C.filter (Q.Adj v)).card ∧
 2*(D.filter (Q.Adj v)).card+(C.filter (Q.Adj v)).card≤6:=by
 classical
 dsimp only
 intro v
 let D:Finset (Fin n):=univ.filter fun i=>w i=2
 let C:Finset (Fin n):=univ.filter fun i=>w i=1
 let A:=D.filter (Q.Adj v)
 let B:=C.filter (Q.Adj v)
 have hdis:Disjoint A B:=by
   apply Finset.disjoint_left.mpr
   intro i hi hj
   have hD:w i=2:=(mem_filter.mp (mem_filter.mp hi).1).2
   have hC:w i=1:=(mem_filter.mp (mem_filter.mp hj).1).2
   omega
 have hU:A∪B=Q.neighborFinset v:=by
   ext i
   simp only [A,B,D,C,mem_union,mem_filter,mem_univ,true_and,mem_neighborFinset]
   have h:=hw i
   constructor
   · rintro (h|h) <;> exact h.2
   · intro h'
     rcases show w i=1∨w i=2 by omega with h1|h2
     · exact Or.inr ⟨h1,h'⟩
     · exact Or.inl ⟨h2,h'⟩
 have hA:∑ i∈A,w i=2*A.card:=by
   rw [show (∑ i∈A,w i)=∑ _i∈A,(2:Nat) from sum_congr rfl fun i hi=>(mem_filter.mp (mem_filter.mp hi).1).2]
   simp [Nat.mul_comm]
 have hB:∑ i∈B,w i=B.card:=by
   rw [show (∑ i∈B,w i)=∑ _i∈B,(1:Nat) from sum_congr rfl fun i hi=>(mem_filter.mp (mem_filter.mp hi).1).2]
   simp
 have H:=hdeg v
 rw [←hU,sum_union hdis,hA,hB] at H
 exact H

theorem d12nonedge_common {n:Nat}(Q:SimpleGraph (Fin n))
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 {x y:Fin n}(hne:x≠y)(hn:¬Q.Adj x y):∃ z,Q.Adj x z∧Q.Adj y z:=by
 classical
 obtain ⟨s,hx,hy,hX,hY⟩:=Q.exists_of_maximal_cliqueFree_not_adj (n:=2) hm hne hn
 have hs:s.card=1:=by
   have h:=hX.card_eq
   rw [card_insert_of_notMem hx] at h
   omega
 obtain ⟨z,hz⟩:=card_pos.mp (show 0<s.card by omega)
 exact ⟨z,hX.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (fun he=>hx (he.symm ▸ hz)),hY.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (fun he=>hy (he.symm ▸ hz))⟩



theorem coreTripleOutsideMeet {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)
 (hlo:∀ i,1≤w i)
 (ha:∀ S:Finset (Fin n),Q.IsIndepSet (S:Set (Fin n))→(∑ i∈S,w i)≤6)
 (T:Finset (Fin n))(hT:T.card=3)(hi:Q.IsIndepSet (T:Set (Fin n)))
 (hw:∀ i∈T,w i=2)(x:Fin n)(hx:x∉T):∃ z∈T,Q.Adj x z:=by
 classical
 by_contra! h
 have hI:Q.IsIndepSet (↑(insert x T):Set (Fin n)):=by
   intro a ha b hb hne had
   simp only [coe_insert,Set.mem_insert_iff,mem_coe] at ha hb
   rcases ha with rfl|ha <;> rcases hb with rfl|hb
   · exact hne rfl
   · exact h _ hb had
   · exact h _ ha had.symm
   · exact hi ha hb hne had
 have H:=ha _ hI
 have hsum:(∑ i∈T,w i)=6:=by
   rw [show (∑ i∈T,w i)=∑ _i∈T,(2:Nat) from sum_congr rfl hw]
   simp [hT]
 rw [sum_insert hx,hsum] at H
 have :=hlo x
 omega

theorem coreTripleComplementAdj {n:Nat}(Q:SimpleGraph (Fin n))
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (T:Finset (Fin n))(hT:T.card=3)
 (hpos:∀ x∉T,∃ z∈T,Q.Adj x z)
 (x y:Fin n)(hx:x∉T)(hy:y∉T)
 (hs:2≤(T.filter (Q.Adj x)).card):
 Q.Adj x y↔Disjoint (T.filter (Q.Adj x)) (T.filter (Q.Adj y)):=by
 classical
 constructor
 · intro had
   apply Finset.disjoint_left.mpr
   intro z hz hz'
   exact Q.isIndepSet_neighborSet_of_triangleFree hm.1 z (mem_filter.mp hz).2.symm (mem_filter.mp hz').2.symm had.ne had
 · intro hdis
   obtain ⟨z,hz,hzy⟩:=hpos y hy
   have hypos:0<(T.filter (Q.Adj y)).card:=card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hzy⟩⟩
   have hne:x≠y:=fun he=>by
     subst y
     exact (Finset.disjoint_left.mp hdis) (mem_filter.mpr ⟨hz,hzy⟩) (mem_filter.mpr ⟨hz,hzy⟩)
   have hsub:(T.filter (Q.Adj x))∪(T.filter (Q.Adj y))⊆T:=union_subset (filter_subset _ _) (filter_subset _ _)
   have hcov:(T.filter (Q.Adj x))∪(T.filter (Q.Adj y))=T:=by
     apply eq_of_subset_of_card_le hsub
     rw [card_union_of_disjoint hdis,hT]
     omega
   by_contra hn
   obtain ⟨u,hxu,hyu⟩:=d12nonedge_common Q hm hne hn
   have hu:u∉T:=fun hu=>Finset.disjoint_left.mp hdis (mem_filter.mpr ⟨hu,hxu⟩) (mem_filter.mpr ⟨hu,hyu⟩)
   obtain ⟨t,ht,hut⟩:=hpos u hu
   have hmem:t∈(T.filter (Q.Adj x))∪(T.filter (Q.Adj y)):=hcov.symm ▸ ht
   rcases mem_union.mp hmem with h|h
   · exact Q.isIndepSet_neighborSet_of_triangleFree hm.1 t (mem_filter.mp h).2.symm hut.symm hxu.ne hxu
   · exact Q.isIndepSet_neighborSet_of_triangleFree hm.1 t (mem_filter.mp h).2.symm hut.symm hyu.ne hyu

theorem coreTripleHighUnique {n:Nat}(Q:SimpleGraph (Fin n))
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (htf:∀ x y,(∀ z,Q.Adj x z↔Q.Adj y z)→x=y)
 (T:Finset (Fin n))(hT:T.card=3)
 (hpos:∀ x∉T,∃ z∈T,Q.Adj x z)
 (x y:Fin n)(hx:x∉T)(hy:y∉T)
 (hs:2≤(T.filter (Q.Adj x)).card)
 (he:T.filter (Q.Adj x)=T.filter (Q.Adj y)):x=y:=by
 apply htf
 intro z
 by_cases hz:z∈T
 · constructor
   · intro h
     exact (mem_filter.mp (he ▸ mem_filter.mpr ⟨hz,h⟩)).2
   · intro h
     exact (mem_filter.mp (he.symm ▸ mem_filter.mpr ⟨hz,h⟩)).2
 · have hs':2≤(T.filter (Q.Adj y)).card:=he ▸ hs
   rw [coreTripleComplementAdj Q hm T hT hpos x z hx hz hs,
       coreTripleComplementAdj Q hm T hT hpos y z hy hz hs',he]

theorem coreTripleSingletonCap {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)
 (ht:Q.CliqueFree 3)(hlo:∀ i,1≤w i)
 (ha:∀ S:Finset (Fin n),Q.IsIndepSet (S:Set (Fin n))→(∑ i∈S,w i)≤6)
 (T:Finset (Fin n))(hT:T.card=3)(hi:Q.IsIndepSet (T:Set (Fin n)))
 (hw:∀ i∈T,w i=2)(a:Fin n)(haT:a∈T):
 (((univ\T:Finset (Fin n)).filter fun x=>T.filter (Q.Adj x)={a})).card≤2:=by
 classical
 let F:Finset (Fin n):=(univ\T).filter fun x=>T.filter (Q.Adj x)={a}
 have hF (x:Fin n)(hx:x∈F):T.filter (Q.Adj x)={a}:=(mem_filter.mp hx).2
 have hA (x:Fin n)(hx:x∈F):Q.Adj x a:=by
   have h:a∈T.filter (Q.Adj x):=by rw [hF x hx];simp
   exact (mem_filter.mp h).2
 have hdis:Disjoint F (T.erase a):=by
   apply Finset.disjoint_left.mpr
   intro x hx hy
   exact (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_erase.mp hy).2
 have hI:Q.IsIndepSet (↑(F∪T.erase a):Set (Fin n)):=by
   intro x hx y hy hne had
   rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
   · exact Q.isIndepSet_neighborSet_of_triangleFree ht a (hA x hx).symm (hA y hy).symm hne had
   · have h:y∈T.filter (Q.Adj x):=mem_filter.mpr ⟨(mem_erase.mp hy).2,had⟩
     rw [hF x hx] at h
     exact (mem_erase.mp hy).1 (mem_singleton.mp h)
   · have h:x∈T.filter (Q.Adj y):=mem_filter.mpr ⟨(mem_erase.mp hx).2,had.symm⟩
     rw [hF y hy] at h
     exact (mem_erase.mp hx).1 (mem_singleton.mp h)
   · exact hi (mem_erase.mp hx).2 (mem_erase.mp hy).2 hne had
 have H:=ha _ hI
 have hsum:(∑ i∈T.erase a,w i)=4:=by
   rw [show (∑ i∈T.erase a,w i)=∑ _i∈T.erase a,(2:Nat) from sum_congr rfl (fun i hi=>hw i (mem_erase.mp hi).2)]
   rw [sum_const,card_erase_of_mem haT,hT]
   decide
 have hle:F.card≤∑ i∈F,w i:=by
   simpa using (sum_le_sum (s:=F) (f:=fun _=>1) (g:=w) (fun i _=>hlo i))
 rw [sum_union hdis,hsum] at H
 change F.card≤2
 omega

theorem coreFourteenNoDoubleTriple {n:Nat}(hn:14≤n)(Q:SimpleGraph (Fin n))(w:Fin n→Nat)
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (htf:∀ x y,(∀ z,Q.Adj x z↔Q.Adj y z)→x=y)
 (hlo:∀ i,1≤w i)
 (ha:∀ S:Finset (Fin n),Q.IsIndepSet (S:Set (Fin n))→(∑ i∈S,w i)≤6)
 (T:Finset (Fin n))(hT:T.card=3)(hi:Q.IsIndepSet (T:Set (Fin n)))
 (hw:∀ i∈T,w i=2):False:=by
 classical
 let X:Finset (Fin n):=univ\T
 let F:Finset (Finset (Fin n)):=T.powerset.erase ∅
 let B:Finset (Finset (Fin n)):=T.image fun a=>{a}
 let s (x:Fin n):Finset (Fin n):=T.filter (Q.Adj x)
 have hpos:=coreTripleOutsideMeet Q w hlo ha T hT hi hw
 have hmap:∀ x∈X,s x∈F:=by
   intro x hx
   obtain ⟨z,hz,hxz⟩:=hpos x (mem_sdiff.mp hx).2
   apply mem_erase.mpr
   refine ⟨?_,mem_powerset.mpr (filter_subset _ _)⟩
   intro he
   have H:z∈s x:=mem_filter.mpr ⟨hz,hxz⟩
   rw [he] at H
   exact notMem_empty _ H
 have hB:B⊆F:=by
   intro A hA
   obtain ⟨a,ha,rfl⟩:=mem_image.mp hA
   exact mem_erase.mpr ⟨by simp,mem_powerset.mpr (singleton_subset_iff.mpr ha)⟩
 have hFc:F.card=7:=by
   unfold F
   rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,hT]
   decide
 have hBc:B.card=3:=by
   rw [show B=T.image (fun a=>({a}:Finset (Fin n))) from rfl,card_image_of_injective _ (fun _ _ h=>singleton_injective h),hT]
 have hFbound (A:Finset (Fin n))(hA:A∈F):((X.filter fun x=>s x=A)).card≤1+(if A∈B then 1 else 0):=by
   by_cases hAB:A∈B
   · obtain ⟨a,haT,rfl⟩:=mem_image.mp hAB
     simpa [hAB,X,s] using coreTripleSingletonCap Q w hm.1 hlo ha T hT hi hw a haT
   · have hcard:2≤A.card:=by
       have h0:0<A.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hA).1)
       by_contra! hn
       obtain ⟨a,he⟩:=card_eq_one.mp (show A.card=1 by omega)
       have haT:a∈T:=(mem_powerset.mp (mem_erase.mp hA).2) (he.symm ▸ mem_singleton_self _)
       exact hAB (mem_image.mpr ⟨a,haT,he.symm⟩)
     have H:(X.filter fun x=>s x=A).card≤1:=by
       apply card_le_one.mpr
       intro x hx y hy
       have Hx: x∉T:=(mem_sdiff.mp (mem_filter.mp hx).1).2
       have Hy: y∉T:=(mem_sdiff.mp (mem_filter.mp hy).1).2
       have H1:s x=A:=(mem_filter.mp hx).2
       have H2:s y=A:=(mem_filter.mp hy).2
       exact coreTripleHighUnique Q hm htf T hT hpos x y Hx Hy (by change 2≤(s x).card; rw [H1];exact hcard) (H1.trans H2.symm)
     simpa [hAB] using H
 have H:=card_eq_sum_card_fiberwise (f:=s) (s:=X) (t:=F) hmap
 have Hsum:X.card≤∑ A∈F,(1+(if A∈B then 1 else 0):Nat):=by
   rw [H]
   exact sum_le_sum hFbound
 have hfilter:F.filter (·∈B)=B:=by ext A; simp only [mem_filter]; exact ⟨And.right,fun h=>⟨hB h,h⟩⟩
 have hs:(∑ A∈F,(1+(if A∈B then 1 else 0):Nat))=10:=by
   rw [sum_add_distrib,←sum_filter]
   simp [hfilter,hFc,hBc]
 rw [hs] at Hsum
 have hX:X.card=n-3:=by
   unfold X
   rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hT]
 omega

theorem corePairRamseyBound {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(ht:Q.CliqueFree 3)
 (hα:∀ S:Finset (Fin n),Q.IsIndepSet (S:Set (Fin n))→(∑ i∈S,w i)≤6)
 (C:Finset (Fin n))(hCw:∀ v∈C,w v=1)
 (x y:Fin n)(hxy:x≠y)(hx:w x=2)(hy:w y=2)(hna:¬Q.Adj x y):
 C.card≤5+(C.filter (fun v=>Q.Adj v x∨Q.Adj v y)).card:=by
 classical
 by_contra! h
 let A:=C.filter (fun v=>Q.Adj v x∨Q.Adj v y)
 let B:=C\A
 have hAc:5+A.card<C.card:=by exact h
 have hB:B.card≥6:=by rw [show B=C\A from rfl,card_sdiff_of_subset (filter_subset _ _)];omega
 obtain ⟨T,hTB,hT,hTI⟩:=core_ramsey3 n Q ht B hB
 have hTC:T⊆C:=hTB.trans sdiff_subset
 have hxT:x∉T:=fun h=>by have H:=hCw _ (hTC h);omega
 have hyT:y∉T:=fun h=>by have H:=hCw _ (hTC h);omega
 have hNo (z:Fin n)(hz:z∈T):¬Q.Adj z x ∧ ¬Q.Adj z y:=by
   have hh:=(mem_sdiff.mp (hTB hz)).2
   have hc:=hTC hz
   refine ⟨fun h=>hh (mem_filter.mpr ⟨hc,Or.inl h⟩),fun h=>hh (mem_filter.mpr ⟨hc,Or.inr h⟩)⟩
 let S:=insert x (insert y T)
 have hSI:Q.IsIndepSet (S:Set (Fin n)):=by
   intro a ha b hb hn had
   simp only [S,mem_coe,mem_insert] at ha hb
   rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb
   all_goals first | exact hn rfl | exact hna had | exact hna had.symm |
     exact (hNo _ ha).1 had | exact (hNo _ ha).2 had |
     exact (hNo _ hb).1 had.symm | exact (hNo _ hb).2 had.symm |
     exact hTI ha hb hn had
 have H:=hα S hSI
 have hx':x∉insert y T:=by simp [hxy,hxT]
 have hsum:∑ i∈T,w i=3:=by
   calc
    _=∑ i∈T,(1:Nat):=sum_congr rfl fun i hi=>hCw _ (hTC hi)
    _=3:=by simp [hT]
 rw [show S=insert x (insert y T) by rfl,sum_insert hx',sum_insert hyT,hx,hy,hsum] at H
 omega

theorem corePairDegreeBudget {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(ht:Q.CliqueFree 3)
 (hα:∀ S:Finset (Fin n),Q.IsIndepSet (S:Set (Fin n))→(∑ i∈S,w i)≤6)
 (hw:∀ i,1≤w i∧w i≤2)(hd:∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6)
 (x y:Fin n)(hxy:x≠y)(hx:w x=2)(hy:w y=2)(hna:¬Q.Adj x y):
 let D:Finset (Fin n):=univ.filter (fun i=>w i=2)
 let C:Finset (Fin n):=univ.filter (fun i=>w i=1)
 C.card+2*((D.filter (Q.Adj x)).card+(D.filter (Q.Adj y)).card)≤17:=by
 classical
 let D:Finset (Fin n):=univ.filter (fun i=>w i=2)
 let C:Finset (Fin n):=univ.filter (fun i=>w i=1)
 have hCw (i:Fin n)(hi:i∈C):w i=1:=(mem_filter.mp hi).2
 have H:=corePairRamseyBound Q w ht hα C hCw x y hxy hx hy hna
 have hdx:2*(D.filter (Q.Adj x)).card+(C.filter (Q.Adj x)).card≤6:=(d12degrees Q w hw hd x).2
 have hdy:2*(D.filter (Q.Adj y)).card+(C.filter (Q.Adj y)).card≤6:=(d12degrees Q w hw hd y).2
 have hsub:(C.filter (fun v=>Q.Adj v x∨Q.Adj v y))⊆(C.filter (Q.Adj x))∪(C.filter (Q.Adj y)):=by
   intro v hv
   rcases (mem_filter.mp hv).2 with h|h
   · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨(mem_filter.mp hv).1,h.symm⟩))
   · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨(mem_filter.mp hv).1,h.symm⟩))
 have hle:=(card_le_card hsub).trans (card_union_le _ _)
 change C.card+2*((D.filter (Q.Adj x)).card+(D.filter (Q.Adj y)).card)≤17
 omega

theorem coreFourteenNoDenseOpposites {n:Nat}(hn:14≤n)(Q:SimpleGraph (Fin n))(w:Fin n→Nat)
 (ht:Q.CliqueFree 3)
 (hα:∀ S:Finset (Fin n),Q.IsIndepSet (S:Set (Fin n))→(∑ i∈S,w i)≤6)
 (hw:∀ i,1≤w i∧w i≤2)(hs:∑ i:Fin n,w i=18)
 (hd:∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6)
 (x y:Fin n)(hxy:x≠y)(hx:w x=2)(hy:w y=2)(hna:¬Q.Adj x y):
 let D:Finset (Fin n):=univ.filter (fun i=>w i=2)
 (D.filter (Q.Adj x)).card+(D.filter (Q.Adj y)).card≤3:=by
 have H:=corePairDegreeBudget Q w ht hα hw hd x y hxy hx hy hna
 obtain ⟨_,hC,_⟩:=coreClassCounts n w hw hs
 change ((univ:Finset (Fin n)).filter (fun i=>w i=1)).card=2*n-18 at hC
 change ((univ:Finset (Fin n)).filter (fun i=>w i=1)).card+2*(((univ.filter fun i=>w i=2).filter (Q.Adj x)).card+((univ.filter fun i=>w i=2).filter (Q.Adj y)).card)≤17 at H
 rw [hC] at H
 dsimp only
 omega


theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
 classical
 intro h1 h2 n hlo hhi Q hm htf f hsurj hfib P w hP hn hα hPdeg hw hs ha hd h4
 let D:Finset (Fin n):=univ.filter (fun i=>w i=2)
 have hD0: D.card=18-n:=(coreClassCounts n w hw hs).1
 have hD (i:Fin n)(hi:i∈D):w i=2:=(mem_filter.mp hi).2
 have hno (A:Finset (Fin n))(hA:A⊆D)(hI:Q.IsIndepSet (A:Set (Fin n))):A.card≤2:=by
   by_contra! h
   obtain ⟨T,hTA,hT⟩:=exists_subset_card_eq (show 3≤A.card by omega)
   have hTI:Q.IsIndepSet (T:Set (Fin n)):=by
     intro x hx y hy hne had
     exact hI (hTA hx) (hTA hy) hne had
   exact coreFourteenNoDoubleTriple hlo Q w hm htf (fun i=>(hw i).1) ha T hT hTI (fun i hi=>hD i (hA (hTA hi)))
 by_cases hE:∃ x y:Fin n,w x=2∧w y=2∧Q.Adj x y
 · obtain ⟨x,y,hx,hy,hxy⟩:=hE
   have hpair:({x,y}:Finset (Fin n))⊆D:=by
     intro i hi
     simp only [mem_insert,mem_singleton] at hi
     rcases hi with rfl|rfl <;> simp [D,hx,hy]
   have hDc:=card_le_card hpair
   rw [card_pair hxy.ne,hD0] at hDc
   have h16:n≤16:=by omega
   obtain ⟨q,hq,e,he⟩:=h1 n hlo h16 Q hm htf f hsurj hfib hP hn hα hPdeg hw hs ha hd h4 ⟨x,y,hx,hy,hxy⟩ hno
     (fun x y hxy hx hy ha'=>corePairDegreeBudget Q w hm.1 ha hw hd x y hxy hx hy ha')
   refine ⟨q,?_,e,he⟩
   simp only [List.mem_cons,List.mem_singleton] at hq ⊢
   tauto
 · have hedg (x y:Fin n)(hx:w x=2)(hy:w y=2):¬Q.Adj x y:=fun h=>hE ⟨x,y,hx,hy,h⟩
   have hI:Q.IsIndepSet (D:Set (Fin n)):=by
     intro x hx y hy _
     exact hedg x y (hD x hx) (hD y hy)
   have hDc:=hno D (subset_refl _) hI
   rw [hD0] at hDc
   have h16:16≤n:=by omega
   obtain ⟨q,hq,e,he⟩:=h2 n h16 hhi Q hm htf f hsurj hfib hP hn hα hPdeg hw hs ha hd h4 hedg
   refine ⟨q,?_,e,he⟩
   simp only [List.mem_cons,List.mem_singleton] at hq ⊢
   tauto
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
