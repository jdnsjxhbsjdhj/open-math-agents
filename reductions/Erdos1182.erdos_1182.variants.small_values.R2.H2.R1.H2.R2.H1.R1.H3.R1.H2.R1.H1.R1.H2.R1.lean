import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Split off the small twin-free quotient sizes. The smaller finite
hypotheses fix the labeling and multiplicities of the eighteen-vertex
blow-up. They require a dense-mask embedding using only quotient
maximality, twin-freeness, weighted independence and weighted degree.
The remaining hypothesis retains the original conditions for sizes
fourteen through seventeen. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → n ≤ 17 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2) →
  let P := Q.comap f
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →
  47 ≤ Nat.card P.edgeSet →
  (∀ v, 4 ≤ P.degree v ∧ P.degree v ≤ 6) →
  4 ≤ ((univ:Finset (Fin 18)).filter fun v=>P.degree v=6).card →
  (∀ v,P.degree v=6→
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    (X.filter fun x=>(S.filter (P.Adj x)).card=1).card≤3) →
  False

def H2 : Prop :=
  ∀ n:Nat,∀ hlo:10≤n,∀ hhi:n≤12,
  let w (i:Fin n):Nat:=if i.val<18-n then 2 else 1
  let b (x:Fin 18):Fin n:=⟨if x.val<2*(18-n) then x.val/2 else x.val-(18-n),by split <;> omega⟩
  ∀ Q:SimpleGraph (Fin n),Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q→
  (∀ i j,(∀ k,Q.Adj i k↔Q.Adj j k)→i=j)→
  (∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6)→
  (∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6)→
  ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap b).Adj (e i) (e j)

def H3 : Prop :=
  let w (i:Fin 13):Nat:=if i.val<5 then 2 else 1
  let b (x:Fin 18):Fin 13:=⟨if x.val<10 then x.val/2 else x.val-5,by split <;> omega⟩
  ∀ Q:SimpleGraph (Fin 13),Maximal (fun D:SimpleGraph (Fin 13)=>D.CliqueFree 3) Q→
  (∀ i j,(∀ k,Q.Adj i k↔Q.Adj j k)→i=j)→
  (∀ A:Finset (Fin 13),Q.IsIndepSet (A:Set (Fin 13))→(∑ i∈A,w i)≤6)→
  (∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6)→
  ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap b).Adj (e i) (e j)

theorem coreWeightFacts (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n)
    (hsurj:Function.Surjective f)
    (hfib:∀ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2)
    (hα:∀ A:Finset (Fin 18),(Q.comap f).IsIndepSet (A:Set (Fin 18))→A.card≤6)
    (hdeg:∀ v,4≤(Q.comap f).degree v ∧ (Q.comap f).degree v≤6):
    let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
    (∀ i,1≤w i ∧ w i≤2) ∧ (∑ i:Fin n,w i)=18 ∧
    (∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤6) ∧
    (∀ i,4≤∑ j∈Q.neighborFinset i,w j ∧ (∑ j∈Q.neighborFinset i,w j)≤6):=by
  classical
  let P:=Q.comap f
  let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    obtain ⟨x,hx⟩:=hsurj i
    exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,hfib i⟩
  · simpa [w] using (card_eq_sum_card_fiberwise (f:=f) (s:=(univ:Finset (Fin 18))) (t:=(univ:Finset (Fin n))) (by simp)).symm
  · intro A ha
    let T:Finset (Fin 18):=univ.filter fun x=>f x∈A
    have hcard:(∑ i∈A,w i)=T.card:=sum_card_fiberwise_eq_card_filter univ A f
    have hI:P.IsIndepSet (T:Set (Fin 18)):=by
      intro x hx y hy hne had
      have hxy:Q.Adj (f x) (f y):=had
      exact ha (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy.ne hxy
    exact hcard.trans_le (hα _ hI)
  · intro i
    obtain ⟨x,hx⟩:=hsurj i
    let T:Finset (Fin 18):=univ.filter fun y=>f y∈Q.neighborFinset i
    have hcard:(∑ j∈Q.neighborFinset i,w j)=T.card:=sum_card_fiberwise_eq_card_filter univ _ f
    have he:T=P.neighborFinset x:=by
      ext y
      simp only [T,mem_filter,mem_univ,true_and,mem_neighborFinset,P,comap_adj,hx]
    rw [hcard,he,card_neighborFinset_eq_degree]
    exact hdeg x

theorem coreClassCounts (n:Nat) (w:Fin n→Nat) (hw:∀ i,1≤w i ∧ w i≤2)
    (hsum:∑ i:Fin n,w i=18):
    let D:Finset (Fin n):=univ.filter fun i=>w i=2
    let C:Finset (Fin n):=univ.filter fun i=>w i=1
    D.card=18-n ∧ C.card=2*n-18 ∧ Disjoint D C:=by
  classical
  let D:Finset (Fin n):=univ.filter fun i=>w i=2
  let C:Finset (Fin n):=univ.filter fun i=>w i=1
  have hd:Disjoint D C:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h2: w x=2:=(mem_filter.mp hx).2
    have h1: w x=1:=(mem_filter.mp hy).2
    omega
  have hp:D∪C=univ:=by
    ext i
    simp only [D,C,mem_union,mem_filter,mem_univ,true_and,iff_true]
    have hh:=hw i
    omega
  have hc:D.card+C.card=n:=by rw [←card_union_of_disjoint hd,hp,card_univ];simp
  have hD:∑ i∈D,w i=2*D.card:=by
    calc
      _=∑ i∈D,(2:Nat):=sum_congr rfl fun i hi=>(mem_filter.mp hi).2
      _=_:=by simp [Nat.mul_comm]
  have hC:∑ i∈C,w i=C.card:=by
    calc
      _=∑ i∈C,(1:Nat):=sum_congr rfl fun i hi=>(mem_filter.mp hi).2
      _=_:=by simp
  rw [←hp,sum_union hd,hD,hC] at hsum
  change D.card=18-n ∧ C.card=2*n-18 ∧ Disjoint D C
  exact ⟨by omega,by omega,hd⟩


theorem canonicalCards (n:Nat)(hlo:10≤n)(hhi:n≤13):
  let b (x:Fin 18):Fin n:=⟨if x.val<2*(18-n) then x.val/2 else x.val-(18-n),by split <;> omega⟩
  ∀ i:Fin n,((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card=(if i.val<18-n then 2 else 1):=by
  interval_cases n <;> decide +revert

theorem canonicalCounts (n:Nat)(hlo:10≤n)(hhi:n≤13):
  ((univ:Finset (Fin n)).filter (fun i=>i.val<18-n)).card=18-n ∧
  ((univ:Finset (Fin n)).filter (fun i=>¬i.val<18-n)).card=2*n-18:=by
  interval_cases n <;> decide +revert

theorem canonicalEquiv (n:Nat)(hlo:10≤n)(hhi:n≤13)(w:Fin n→Nat)
 (hw:∀ i,1≤w i∧w i≤2)(hs:∑ i,w i=18):
 ∃ E:Fin n≃Fin n,∀ i,w (E.symm i)=(if i.val<18-n then 2 else 1):=by
 classical
 let w0 (i:Fin n):Nat:=if i.val<18-n then 2 else 1
 obtain ⟨hD,hC,_⟩:=coreClassCounts n w hw hs
 obtain ⟨hd,hc⟩:=canonicalCounts n hlo hhi
 have H (k:Nat):((univ:Finset (Fin n)).filter (fun i=>w i=k)).card=
     ((univ:Finset (Fin n)).filter (fun i=>w0 i=k)).card:=by
   by_cases h:k=1∨k=2
   · rcases h with rfl|rfl
     · rw [show ((univ:Finset (Fin n)).filter (fun i=>w i=1)).card=2*n-18 from hC]
       simpa [w0,ite_eq_right_iff] using hc.symm
     · rw [show ((univ:Finset (Fin n)).filter (fun i=>w i=2)).card=18-n from hD]
       have he:((univ:Finset (Fin n)).filter (fun i=>w0 i=2))=univ.filter (fun i=>i.val<18-n):=by
         ext i
         simp only [mem_filter,mem_univ,true_and,w0]
         by_cases hi:i.val<18-n <;> simp [hi]
       rw [he,hd]
   · have h0:((univ:Finset (Fin n)).filter (fun i=>w i=k))=∅:=by
       ext i;simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
       intro he;have W:=hw i;omega
     have h1:((univ:Finset (Fin n)).filter (fun i=>w0 i=k))=∅:=by
       ext i;simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
       intro he;unfold w0 at he;split at he <;> omega
     rw [h0,h1]
 let F (k:Nat):{i:Fin n // w i=k}≃{i:Fin n // w0 i=k}:=Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using H k)
 let E:=Equiv.ofFiberEquiv F
 refine ⟨E,?_⟩
 intro i
 have h:=Equiv.ofFiberEquiv_map F (E.symm i)
 change w0 (E (E.symm i))=w (E.symm i) at h
 rw [E.apply_symm_apply] at h
 exact h.symm

theorem smallCanonicalTransfer (n:Nat)(hlo:10≤n)(hhi:n≤13)
 (Q:SimpleGraph (Fin n))(hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (htf:∀ i j,(∀ k,Q.Adj i k↔Q.Adj j k)→i=j)
 (f:Fin 18→Fin n)(hsurj:Function.Surjective f)
 (hfib:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card≤2)
 (hα:∀ S:Finset (Fin 18),(Q.comap f).IsIndepSet (S:Set (Fin 18))→S.card≤6)
 (hdeg:∀ v,4≤(Q.comap f).degree v ∧ (Q.comap f).degree v≤6)
 (hc:H2)(hd:H3):
 ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
 classical
 let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
 obtain ⟨hw,hs,ha,hD⟩:=coreWeightFacts n Q f hsurj hfib hα hdeg
 change (∀ i,1≤w i∧w i≤2) at hw
 change (∑ i:Fin n,w i)=18 at hs
 obtain ⟨E,hE⟩:=canonicalEquiv n hlo hhi w hw hs
 let Q':=Q.comap E.symm.toEmbedding
 let w0(i:Fin n):Nat:=if i.val<18-n then 2 else 1
 have hQ't:Q'.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=Q) E.symm.toEmbedding).isContained hm.1
 have hQ'm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q':=by
   refine ⟨hQ't,?_⟩
   intro A hA hle i j hij
   by_contra hno
   have hne:E.symm i≠E.symm j:=E.symm.injective.ne hij.ne
   obtain ⟨S,hi,hj,hI,hJ⟩:=Q.exists_of_maximal_cliqueFree_not_adj (n:=2) hm hne hno
   have hS:S.card=1:=by have H:=hI.card_eq;rw [card_insert_of_notMem hi] at H;omega
   obtain ⟨x,hx⟩:=card_pos.mp (show 0<S.card by omega)
   have hix:Q.Adj (E.symm i) x:=hI.isClique (mem_insert_self _ _) (mem_insert_of_mem hx) (fun he=>hi (he.symm ▸ hx))
   have hjx:Q.Adj (E.symm j) x:=hJ.isClique (mem_insert_self _ _) (mem_insert_of_mem hx) (fun he=>hj (he.symm ▸ hx))
   have hi':Q'.Adj i (E x):=by change Q.Adj (E.symm i) (E.symm (E x));simpa
   have hj':Q'.Adj j (E x):=by change Q.Adj (E.symm j) (E.symm (E x));simpa
   exact A.isIndepSet_neighborSet_of_triangleFree hA (E x) (hle hi').symm (hle hj').symm hij.ne hij
 have hQ'tw (i j:Fin n)(h:∀ k,Q'.Adj i k↔Q'.Adj j k):i=j:=by
   apply E.symm.injective
   apply htf
   intro k
   have H:=h (E k)
   change Q.Adj (E.symm i) (E.symm (E k))↔Q.Adj (E.symm j) (E.symm (E k)) at H
   simpa using H
 have hQ'α (A:Finset (Fin n))(hA:Q'.IsIndepSet (A:Set (Fin n))):
     (∑ i∈A,w0 i)≤6:=by
   have hI:Q.IsIndepSet (A.map E.symm.toEmbedding:Set (Fin n)):=by
     intro i hi j hj hne had
     obtain ⟨x,hx,rfl⟩:=mem_map.mp hi
     obtain ⟨y,hy,rfl⟩:=mem_map.mp hj
     exact hA hx hy (fun he=>hne (congrArg E.symm he)) had
   have H:=ha _ hI
   rw [sum_map] at H
   change (∑ i∈A,w (E.symm i))≤6 at H
   simpa only [hE,w0] using H
 have hQ'deg (i:Fin n):4≤∑ j∈Q'.neighborFinset i,w0 j ∧ (∑ j∈Q'.neighborFinset i,w0 j)≤6:=by
   have he:(Q'.neighborFinset i).map E.symm.toEmbedding=Q.neighborFinset (E.symm i):=by
     ext x
     simp only [mem_map,mem_neighborFinset,Equiv.toEmbedding_apply]
     constructor
     · rintro ⟨y,hy,rfl⟩;exact hy
     · intro hx
       refine ⟨E x,?_,E.symm_apply_apply x⟩
       change Q.Adj (E.symm i) (E.symm (E x))
       simpa
   have H:=hD (E.symm i)
   change 4≤∑ j∈Q.neighborFinset (E.symm i),w j ∧ (∑ j∈Q.neighborFinset (E.symm i),w j)≤6 at H
   rw [←he,sum_map] at H
   change 4≤∑ j∈Q'.neighborFinset i,w (E.symm j) ∧ (∑ j∈Q'.neighborFinset i,w (E.symm j))≤6 at H
   simpa only [hE,w0] using H
 let b (x:Fin 18):Fin n:=⟨if x.val<2*(18-n) then x.val/2 else x.val-(18-n),by split <;> omega⟩
 have Hemb:∃ g:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬(Q'.comap b).Adj (g i) (g j):=by
   by_cases hh:n≤12
   · exact hc n hlo hh Q' hQ'm hQ'tw hQ'α hQ'deg
   · have he:n=13:=by omega
     subst n
     exact hd Q' hQ'm hQ'tw hQ'α hQ'deg
 obtain ⟨g,hg⟩:=Hemb
 let B (x:Fin 18):Fin n:=E.symm (b x)
 have hB (i:Fin n):((univ:Finset (Fin 18)).filter (fun x=>B x=i)).card=w i:=by
   have H:((univ:Finset (Fin 18)).filter (fun x=>B x=i))=univ.filter (fun x=>b x=E i):=by
     ext x;simp only [mem_filter,mem_univ,true_and,B];exact E.symm.apply_eq_iff_eq_symm_apply
   rw [H,canonicalCards n hlo hhi,←hE,E.symm_apply_apply]
 let F (i:Fin n):{x:Fin 18 // B x=i}≃{x:Fin 18 // f x=i}:=Fintype.equivOfCardEq (by
   simpa only [Fintype.card_subtype,hB,w] using (show w i=w i from rfl))
 let L:=Equiv.ofFiberEquiv F
 have hL (x:Fin 18):f (L x)=B x:=Equiv.ofFiberEquiv_map F x
 refine ⟨g.trans L.toEmbedding,?_⟩
 intro i j hij hb had
 change Q.Adj (f (L (g i))) (f (L (g j))) at had
 rw [hL,hL] at had
 exact hg i j hij hb had

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
 classical
 intro h1 h2 h3 n hlo hhi Q hm htf f hsurj hfib P hP hn hα hE hdeg h6 hgate
 by_cases h:n≤13
 · exact hn (smallCanonicalTransfer n hlo h Q hm htf f hsurj hfib hα hdeg h2 h3)
 · exact h1 n (by omega) hhi Q hm htf f hsurj hfib hP hn hα hE hdeg h6 hgate
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
