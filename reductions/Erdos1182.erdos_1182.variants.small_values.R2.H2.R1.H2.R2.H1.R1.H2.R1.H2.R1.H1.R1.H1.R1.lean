import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Isolate the ten-class, no-triple case. Eight double classes and two
singleton classes are forced. The second hypothesis tests one canonical
18-vertex blow-up of the ten-vertex quotient, and either supplies the
excluded first-mask embedding or the prescribed ten-class isomorphism.
The first hypothesis retains eleven-class quotients and triple fibers. -/
open Finset SimpleGraph
open scoped Classical BigOperators
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ n : ℕ, 10 ≤ n → n ≤ 11 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤3) →
  (∀ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) →
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7) →
  (∃ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) ∧
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)=7) →
  let P := Q.comap f
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))) →
  (n=11 ∨ ∃ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card=3) →
  ∃ q∈([0x9c7063b12664999b0db0f04209040871c1120,0xc19cc19c04c61318e4ce4db66d80000c08401e] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true

def H2 : Prop :=
  let w (i:Fin 10):Nat:=if i.val<8 then 2 else 1
  let b (x:Fin 18):Fin 10:=⟨if x.val<16 then x.val/2 else x.val-8,by split <;> omega⟩
  ∀ Q:SimpleGraph (Fin 10),Maximal (fun D:SimpleGraph (Fin 10)=>D.CliqueFree 3) Q→
  (∀ i j,(∀ k,Q.Adj i k↔Q.Adj j k)→i=j)→
  (∀ A:Finset (Fin 10),Q.IsIndepSet (A:Set (Fin 10))→(∑ i∈A,w i)≤7)→
  (∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap b).Adj (e i) (e j))∨
  (∃ e:Fin 18≃Fin 18,∀ i j,(Q.comap b).Adj i j↔(e i).val≠(e j).val ∧
    (0xc19cc19c04c61318e4ce4db66d80000c08401e:Nat).testBit (max (e i).val (e j).val*(max (e i).val (e j).val-1)/2+min (e i).val (e j).val)=true)

theorem tenBlowCard :
  let b (x:Fin 18):Fin 10:=⟨if x.val<16 then x.val/2 else x.val-8,by split <;> omega⟩
  ∀ i:Fin 10,((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card=(if i.val<8 then 2 else 1):=by decide

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
 classical
 intro h1 h2 n hlo hhi Q hm htwin f hsurj hfib hα h7 P hP hn hPα hP7
 by_cases hgate:n=11∨∃ z,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card=3
 · exact h1 n hlo hhi Q hm htwin f hsurj hfib hα h7 hP hn hPα hP7 hgate
 push_neg at hgate
 have h10:n=10:=by omega
 subst n
 let w (i:Fin 10):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
 have hw (i:Fin 10):1≤w i∧w i≤3:=by
   obtain ⟨x,hx⟩:=hsurj i
   exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,hfib i⟩
 have hs:(∑ i:Fin 10,w i)=18:=by
   simpa [w] using (card_eq_sum_card_fiberwise (f:=f) (s:=(univ:Finset (Fin 18))) (t:=(univ:Finset (Fin 10))) (by simp)).symm
 let C:Finset (Fin 10):=univ.filter fun i=>w i=1
 let D:Finset (Fin 10):=univ.filter fun i=>w i=2
 let T:Finset (Fin 10):=univ.filter fun i=>w i=3
 obtain ⟨hc,hsum⟩:=weight_counts w hw
 change C.card+D.card+T.card=10 at hc
 change C.card+2*D.card+3*T.card=∑ i:Fin 10,w i at hsum
 rw [hs] at hsum
 have hT:T=∅:=by
   ext i
   simp only [T,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
   exact hgate.2 i
 have hTc:T.card=0:=by rw [hT,card_empty]
 have hCc:C.card=2:=by omega
 have hDc:D.card=8:=by omega
 let W:List Nat:=[2,2,2,2,2,2,2,2,1,1]
 obtain ⟨E,hE⟩:=weight_match w W hw (by decide) (by
   intro k hk1 hk2
   have hk:k=1∨k=2∨k=3:=by omega
   rcases hk with rfl|rfl|rfl
   · change C.card=_
     rw [hCc];decide
   · change D.card=_
     rw [hDc];decide
   · change T.card=_
     rw [hTc];decide)
 have hwE (i:Fin 10):w (E.symm i)=(if i.val<8 then 2 else 1):=by
   have H:=hE (E.symm i)
   rw [E.apply_symm_apply] at H
   have H0:∀ j:Fin 10,W[j.val]?.getD 0=(if j.val<8 then 2 else 1):=by decide
   exact H.trans (H0 i)
 let Q':=Q.comap E.symm.toEmbedding
 have hQ't:Q'.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=Q) E.symm.toEmbedding).isContained hm.1
 have hQ'm:Maximal (fun D:SimpleGraph (Fin 10)=>D.CliqueFree 3) Q':=by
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
 have hQ'tw (i j:Fin 10)(h:∀ k,Q'.Adj i k↔Q'.Adj j k):i=j:=by
   apply E.symm.injective
   apply htwin
   intro k
   have H:=h (E k)
   change Q.Adj (E.symm i) (E.symm (E k))↔Q.Adj (E.symm j) (E.symm (E k)) at H
   simpa using H
 have hQ'α (A:Finset (Fin 10))(hA:Q'.IsIndepSet (A:Set (Fin 10))):
     (∑ i∈A,(if i.val<8 then 2 else 1 : Nat))≤7:=by
   have hI:Q.IsIndepSet (A.map E.symm.toEmbedding:Set (Fin 10)):=by
     intro i hi j hj hne had
     obtain ⟨x,hx,rfl⟩:=mem_map.mp hi
     obtain ⟨y,hy,rfl⟩:=mem_map.mp hj
     exact hA hx hy (fun he=>hne (congrArg E.symm he)) had
   have H:=hα _ hI
   rw [sum_map] at H
   change (∑ i∈A,w (E.symm i))≤7 at H
   simpa only [hwE] using H
 let b (x:Fin 18):Fin 10:=⟨if x.val<16 then x.val/2 else x.val-8,by split <;> omega⟩
 let B (x:Fin 18):Fin 10:=E.symm (b x)
 have hB (i:Fin 10):((univ:Finset (Fin 18)).filter (fun x=>B x=i)).card=w i:=by
   have H:((univ:Finset (Fin 18)).filter (fun x=>B x=i))=univ.filter (fun x=>b x=E i):=by
     ext x;simp only [mem_filter,mem_univ,true_and,B];exact E.symm.apply_eq_iff_eq_symm_apply
   rw [H,tenBlowCard,←hwE,E.symm_apply_apply]
 let F (i:Fin 10):{x:Fin 18 // B x=i}≃{x:Fin 18 // f x=i}:=Fintype.equivOfCardEq (by
   simpa only [Fintype.card_subtype,hB,w] using (show w i=w i from rfl))
 let L:=Equiv.ofFiberEquiv F
 have hL (x:Fin 18):f (L x)=B x:=Equiv.ofFiberEquiv_map F x
 rcases h2 Q' hQ'm hQ'tw hQ'α with ⟨g,hg⟩|⟨e,he⟩
 · exfalso
   apply hn
   refine ⟨g.trans L.toEmbedding,?_⟩
   intro i j hij hb had
   change Q.Adj (f (L (g i))) (f (L (g j))) at had
   rw [hL,hL] at had
   exact hg i j hij hb had
 · refine ⟨0xc19cc19c04c61318e4ce4db66d80000c08401e,by simp,L.symm.trans e,?_⟩
   intro i j
   have hi:f i=B (L.symm i):=by simpa using hL (L.symm i)
   have hj:f j=B (L.symm j):=by simpa using hL (L.symm j)
   change Q.Adj (f i) (f j)↔_
   rw [hi,hj]
   exact he (L.symm i) (L.symm j)
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
