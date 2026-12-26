import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Separate five concrete six-double-class configurations from
the remaining twelve-class quotient graphs. A weight-three class
makes six double classes impossible, so it remains in the first
hypothesis, not a repeated triple-fiber problem. If six doubled
classes occur, weighting and total size force exactly six single
classes. Relabel the quotient and use the finite canonical blow-up
certificate of the second hypothesis; equal fiber sizes transfer
the embedding to any original labeling. -/
open Finset SimpleGraph
open scoped Classical BigOperators
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 12 → ∀ Q : SimpleGraph (Fin n),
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
  (∀ m∈([1184,5792,13057,17568,7672]:List Nat),∀ u:Fin 6↪Fin n,
    (∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=u i)).card=2)→
    ¬(∀ i j:Fin 6,Q.Adj (u i) (u j)↔
      i≠j ∧ m.testBit (max i.val j.val*(max i.val j.val-1)/2+min i.val j.val)=true))→
  False

def H2 : Prop :=
  let w (i:Fin 12):Nat:=if i.val<6 then 2 else 1
  let b (x:Fin 18):Fin 12:=⟨if x.val<12 then x.val/2 else x.val-6,by split <;> omega⟩
  ∀ Q:SimpleGraph (Fin 12),Maximal (fun D:SimpleGraph (Fin 12)=>D.CliqueFree 3) Q→
  (∀ A:Finset (Fin 12),Q.IsIndepSet (A:Set (Fin 12))→(∑ i∈A,w i)≤7)→
  ∀ m∈([1184,5792,13057,17568,7672]:List Nat),
  (∀ i j:Fin 6,Q.Adj ⟨i.val,by omega⟩ ⟨j.val,by omega⟩↔
    i≠j ∧ m.testBit (max i.val j.val*(max i.val j.val-1)/2+min i.val j.val)=true)→
  ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap b).Adj (e i) (e j)


theorem fixedBlowCard :
  let b (x:Fin 18):Fin 12:=⟨if x.val<12 then x.val/2 else x.val-6,by split <;> omega⟩
  ∀ i:Fin 12,((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card=(if i.val<6 then 2 else 1):=by decide

theorem fiveCoreTransfer (hcert:H2) (n:Nat)(hn:n=12)
 (Q:SimpleGraph (Fin n))(hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (f:Fin 18→Fin n)(hsurj:Function.Surjective f)(hfib:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card≤3)
 (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7)
 (m:Nat)(hM:m∈([1184,5792,13057,17568,7672]:List Nat))
 (u:Fin 6↪Fin n)(hu:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=u i)).card=2)
 (hD:∀ i j:Fin 6,Q.Adj (u i) (u j)↔i≠j ∧ m.testBit (max i.val j.val*(max i.val j.val-1)/2+min i.val j.val)=true):
 ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
 classical
 let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
 have hw (i:Fin n):1≤w i∧w i≤3:=by
   obtain ⟨x,hx⟩:=hsurj i
   exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,hfib i⟩
 have hs:(∑ i:Fin n,w i)=18:=by
   simpa [w] using (card_eq_sum_card_fiberwise (f:=f) (s:=(univ:Finset (Fin 18))) (t:=(univ:Finset (Fin n))) (by simp)).symm
 let D:Finset (Fin n):=univ.filter (fun i=>w i=2)
 let C:Finset (Fin n):=univ.filter (fun i=>w i=1)
 let T:Finset (Fin n):=univ.filter (fun i=>w i=3)
 obtain ⟨hcnt,hsum⟩:=weight_counts w hw
 change C.card+D.card+T.card=n at hcnt
 change C.card+2*D.card+3*T.card=∑ i:Fin n,w i at hsum
 rw [hs] at hsum
 have hsub:univ.image u⊆D:=by intro z hz;obtain ⟨i,_,rfl⟩:=mem_image.mp hz;exact mem_filter.mpr ⟨mem_univ _,hu i⟩
 have h6:=card_le_card hsub
 rw [card_image_of_injective _ u.injective,card_univ,Fintype.card_fin] at h6
 have hDc:D.card=6:=by omega
 have hCc:C.card=6:=by omega
 have hTc:T.card=0:=by omega
 have hU:univ.image u=D:=eq_of_subset_of_card_le hsub (by rw [hDc,card_image_of_injective _ u.injective,card_univ,Fintype.card_fin])
 let V:Fin 6≃C:=Fintype.equivOfCardEq (by simp [hCc])
 let v:Fin 6↪Fin n:=V.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
 have hv (i:Fin 6):w (v i)=1:=(mem_filter.mp (V i).property).2
 have hdis (i j:Fin 6):u i≠v j:=fun h=>by have H:=hu i;change w (u i)=2 at H;rw [h,hv] at H;omega
 let l (i:Fin 12):Fin n:=if h:i.val<6 then u ⟨i.val,h⟩ else v ⟨i.val-6,by omega⟩
 have hli:Function.Injective l:=by
   intro i j h
   unfold l at h
   by_cases hi:i.val<6 <;> by_cases hj:j.val<6 <;> simp only [dif_pos,dif_neg,hi,hj] at h
   · exact Fin.ext (congrArg (fun x:Fin 6=>x.val) (u.injective h))
   · exact (hdis _ _ h).elim
   · exact (hdis _ _ h.symm).elim
   · have H:=congrArg Fin.val (v.injective h);apply Fin.ext;change i.val-6=j.val-6 at H;omega
 have hls:Function.Surjective l:=by
   intro z
   rcases show w z=1∨w z=2 by
     have H:=hw z
     have H':w z≠3:=fun h=>by
       have hz:z∈T:=mem_filter.mpr ⟨mem_univ _,h⟩
       have hc:=card_pos.mpr ⟨z,hz⟩
       omega
     omega with h1|h2
   · let j:=V.symm ⟨z,mem_filter.mpr ⟨mem_univ _,h1⟩⟩
     have hj:v j=z:=by exact congrArg Subtype.val (V.apply_symm_apply _)
     refine ⟨⟨6+j.val,by omega⟩,?_⟩
     have H:¬6+j.val<6:=by omega
     simp only [l,dif_neg H]
     convert hj using 2
     apply Fin.ext
     simp
   · have hz:z∈univ.image u:=hU.symm ▸ mem_filter.mpr ⟨mem_univ _,h2⟩
     obtain ⟨i,_,rfl⟩:=mem_image.mp hz
     exact ⟨⟨i.val,by omega⟩,by simp [l,i.isLt]⟩
 let E:=Equiv.ofBijective l ⟨hli,hls⟩
 let Q':=Q.comap E.toEmbedding
 have hwE (i:Fin 12):w (E i)=(if i.val<6 then 2 else 1):=by
   change w (l i)=(if i.val<6 then 2 else 1)
   by_cases hi:i.val<6
   · simpa [l,hi] using hu ⟨i.val,hi⟩
   · simpa [l,hi] using hv ⟨i.val-6,by omega⟩
 have hQ't:Q'.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=Q) E.toEmbedding).isContained hm.1
 have hQ'm:Maximal (fun D:SimpleGraph (Fin 12)=>D.CliqueFree 3) Q':=by
   refine ⟨hQ't,?_⟩
   intro A hA hle i j hij
   by_contra hno
   have hne:E i≠E j:=E.injective.ne hij.ne
   obtain ⟨S,hi,hj,hI,hJ⟩:=Q.exists_of_maximal_cliqueFree_not_adj (n:=2) hm hne hno
   have hS:S.card=1:=by have H:=hI.card_eq;rw [card_insert_of_notMem hi] at H;omega
   obtain ⟨x,hx⟩:=card_pos.mp (show 0<S.card by omega)
   have hix:Q.Adj (E i) x:=hI.isClique (mem_insert_self _ _) (mem_insert_of_mem hx) (fun he=>hi (he.symm ▸ hx))
   have hjx:Q.Adj (E j) x:=hJ.isClique (mem_insert_self _ _) (mem_insert_of_mem hx) (fun he=>hj (he.symm ▸ hx))
   have hi':Q'.Adj i (E.symm x):=by change Q.Adj (E i) (E (E.symm x));simpa
   have hj':Q'.Adj j (E.symm x):=by change Q.Adj (E j) (E (E.symm x));simpa
   exact A.isIndepSet_neighborSet_of_triangleFree hA (E.symm x) (hle hi').symm (hle hj').symm hij.ne hij
 have hQ'α (A:Finset (Fin 12))(hA:Q'.IsIndepSet (A:Set (Fin 12))):
     (∑ i∈A,(if i.val<6 then 2 else 1 : Nat))≤7:=by
   have hI:Q.IsIndepSet (A.map E.toEmbedding:Set (Fin n)):=by
     intro i hi j hj hne had
     obtain ⟨x,hx,rfl⟩:=mem_map.mp hi
     obtain ⟨y,hy,rfl⟩:=mem_map.mp hj
     exact hA hx hy (fun he=>hne (congrArg E he)) had
   simpa only [sum_map,Equiv.toEmbedding_apply,←hwE,w] using hα _ hI
 have hD' (i j:Fin 6):Q'.Adj ⟨i.val,by omega⟩ ⟨j.val,by omega⟩↔
    i≠j ∧ m.testBit (max i.val j.val*(max i.val j.val-1)/2+min i.val j.val)=true:=by
   change Q.Adj (l ⟨i.val,by omega⟩) (l ⟨j.val,by omega⟩)↔_
   simpa [l,i.isLt,j.isLt] using hD i j
 let b (x:Fin 18):Fin 12:=⟨if x.val<12 then x.val/2 else x.val-6,by split <;> omega⟩
 obtain ⟨g,hg⟩:=hcert Q' hQ'm hQ'α m hM hD'
 let B (x:Fin 18):Fin n:=E (b x)
 have hB (i:Fin n):((univ:Finset (Fin 18)).filter (fun x=>B x=i)).card=w i:=by
   have H:((univ:Finset (Fin 18)).filter (fun x=>B x=i))=univ.filter (fun x=>b x=E.symm i):=by
     ext x;simp only [mem_filter,mem_univ,true_and,B];exact E.apply_eq_iff_eq_symm_apply
   rw [H,fixedBlowCard,←hwE,E.apply_symm_apply]
 let F (i:Fin n):{x:Fin 18 // B x=i}≃{x:Fin 18 // f x=i}:=Fintype.equivOfCardEq (by
   simpa only [Fintype.card_subtype,hB,w] using (show w i=w i from rfl))
 let L:=Equiv.ofFiberEquiv F
 have hL (x:Fin 18):f (L x)=B x:=Equiv.ofFiberEquiv_map F x
 refine ⟨g.trans L.toEmbedding,?_⟩
 intro i j hij hbit had
 change Q.Adj (f (L (g i))) (f (L (g j))) at had
 rw [hL,hL] at had
 exact hg i j hij hbit had

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
 classical
 intro h1 h2 n hlo hhi Q hm htwin f hsurj hfib hα h7 P hP hn hPα hP7
 by_cases hgate:∀ m∈([1184,5792,13057,17568,7672]:List Nat),∀ u:Fin 6↪Fin n,
    (∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=u i)).card=2)→
    ¬(∀ i j:Fin 6,Q.Adj (u i) (u j)↔
      i≠j ∧ m.testBit (max i.val j.val*(max i.val j.val-1)/2+min i.val j.val)=true)
 · exact h1 n hlo hhi Q hm htwin f hsurj hfib hα h7 hP hn hPα hP7 hgate
 · push_neg at hgate
   obtain ⟨m,hM,u,hu,hD⟩:=hgate
   exact hn (fiveCoreTransfer h2 n (by omega) Q hm f hsurj hfib hα m hM u hu hD)
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
