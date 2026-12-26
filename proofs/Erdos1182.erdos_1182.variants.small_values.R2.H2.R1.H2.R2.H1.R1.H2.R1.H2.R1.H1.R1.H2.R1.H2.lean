import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @kumagi
open Finset SimpleGraph
open scoped Classical BigOperators
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
namespace E18SparseEight
def d6Tag (p:Fin 6→Bool):Nat:=
  (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
  (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem d6TagLt : ∀ p:Fin 6→Bool,d6Tag p<64:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem d6TagBit : ∀ (p:Fin 6→Bool) (i:Fin 6),(d6Tag p).testBit i.val=p i:=by decide

def tcMask {n:Nat} (m:Nat) (i j:Fin n):Bool:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  decide (a<b) && m.testBit (b*(b-1)/2+a)

noncomputable def d12tag {n:Nat}(Q:SimpleGraph (Fin n))(u:Fin 6↪Fin n)(x:Fin n):Nat:=
 d6Tag (fun i=>decide (Q.Adj x (u i)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem d12tag_bit {n:Nat}(Q:SimpleGraph (Fin n))(u:Fin 6↪Fin n)(x:Fin n)(i:Fin 6):
 (d12tag Q u x).testBit i.val=decide (Q.Adj x (u i)):=d6TagBit _ _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem d12tag_lt {n:Nat}(Q:SimpleGraph (Fin n))(u:Fin 6↪Fin n)(x:Fin n):d12tag Q u x<64:=d6TagLt _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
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

noncomputable def d12b {n:Nat}(u v:Fin 6↪Fin n)(x:Fin 18):Fin n:=
 if h:x.val<12 then u ⟨x.val/2,by omega⟩ else v ⟨x.val-12,by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem d12fiberCard {n:Nat}(w:Fin n→Nat)(hw:∀ i,1≤w i∧w i≤2)
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter (fun i=>w i=2))(hV:univ.image v=univ.filter (fun i=>w i=1)):
 ∀ i:Fin n,((univ:Finset (Fin 18)).filter (fun x=>d12b u v x=i)).card=w i:=by
 classical
 have hu(i:Fin 6):w (u i)=2:=by
   have H:u i∈univ.filter (fun i=>w i=2):=hU ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
   exact (mem_filter.mp H).2
 have hv(i:Fin 6):w (v i)=1:=by
   have H:v i∈univ.filter (fun i=>w i=1):=hV ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
   exact (mem_filter.mp H).2
 have hdis(i j:Fin 6):u i≠v j:=fun h=>by have H:=hu i;rw [h,hv] at H;omega
 intro i
 rcases show w i=1∨w i=2 by have H:=hw i;omega with h1|h2
 · have H:i∈univ.filter (fun i=>w i=1):=mem_filter.mpr ⟨mem_univ _,h1⟩
   rw [←hV] at H
   obtain ⟨j,_,rfl⟩:=mem_image.mp H
   let z:Fin 18:=⟨12+j.val,by omega⟩
   have he:((univ:Finset (Fin 18)).filter (fun x=>d12b u v x=v j))={z}:=by
     ext x
     simp only [mem_filter,mem_univ,true_and,mem_singleton]
     change (d12b u v x=v j)↔x=z
     unfold d12b
     by_cases hx:x.val<12
     · rw [dif_pos hx]
       exact ⟨fun h=>(hdis _ _ h).elim,fun h=>by subst x;have :=j.isLt;change 12+j.val<12 at hx;omega⟩
     · rw [dif_neg hx]
       constructor
       · intro h
         have hh:=congrArg Fin.val (v.injective h)
         apply Fin.ext
         change x.val-12=j.val at hh
         change x.val=12+j.val
         omega
       · intro h
         subst x
         congr 1
         apply Fin.ext
         change 12+j.val-12=j.val
         omega
   rw [he,card_singleton,hv]
 · have H:i∈univ.filter (fun i=>w i=2):=mem_filter.mpr ⟨mem_univ _,h2⟩
   rw [←hU] at H
   obtain ⟨j,_,rfl⟩:=mem_image.mp H
   let a:Fin 18:=⟨2*j.val,by omega⟩
   let b:Fin 18:=⟨2*j.val+1,by omega⟩
   have hab:a≠b:=fun h=>by have H:=congrArg Fin.val h;change 2*j.val=2*j.val+1 at H;omega
   have he:((univ:Finset (Fin 18)).filter (fun x=>d12b u v x=u j))={a,b}:=by
     ext x
     simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
     change (d12b u v x=u j)↔x=a∨x=b
     unfold d12b
     by_cases hx:x.val<12
     · rw [dif_pos hx]
       constructor
       · intro h
         have hh:=congrArg Fin.val (u.injective h)
         change x.val/2=j.val at hh
         rcases show x.val=2*j.val∨x.val=2*j.val+1 by omega with h|h
         · exact Or.inl (Fin.ext h)
         · exact Or.inr (Fin.ext h)
       · rintro (rfl|rfl) <;> congr 1 <;> apply Fin.ext <;> simp [a,b] <;> omega
     · rw [dif_neg hx]
       constructor
       · intro h;exact (hdis _ _ h.symm).elim
       · rintro (rfl|rfl)
         · have :=j.isLt;change ¬2*j.val<12 at hx;omega
         · have :=j.isLt;change ¬2*j.val+1<12 at hx;omega
   rw [he,card_pair hab,hu]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem firstD12lift {n:Nat}(Q:SimpleGraph (Fin n))(f:Fin 18→Fin n)
 (w:Fin n→Nat)(hw:∀ i,1≤w i∧w i≤2)
 (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=w i)
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter (fun i=>w i=2))(hV:univ.image v=univ.filter (fun i=>w i=1))
 (g:Fin 10↪Fin 18)(hg:∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
  ¬Q.Adj (d12b u v (g i)) (d12b u v (g j))):
 ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
 classical
 let b:=d12b u v
 let E (i:Fin n):{x:Fin 18 // b x=i}≃{x:Fin 18 // f x=i}:=Fintype.equivOfCardEq (by
   have H:((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card=w i:=d12fiberCard w hw u v hU hV i
   simpa only [Fintype.card_subtype,hf,H] using (show w i=w i from rfl))
 let F:=Equiv.ofFiberEquiv E
 have hF (x:Fin 18):f (F x)=b x:=Equiv.ofFiberEquiv_map E x
 refine ⟨g.trans F.toEmbedding,?_⟩
 intro i j hij hbit had
 change Q.Adj (f (F (g i))) (f (F (g j))) at had
 rw [hF,hF] at had
 exact hg i j hij hbit had

def cpAllowed : List Nat:=[0,1,2,4,5,6,8,9,10,12,13,14,16,17,18,32,33,34,48,49,50]

def cpUpper (a b:Nat)(i j:Fin 14):Bool:=
 let x:=min i.val j.val
 let y:=max i.val j.val
 if hx:x<12 then
   if hy:y<12 then tcMask 13057 (⟨x/2,by omega⟩:Fin 6) ⟨y/2,by omega⟩
   else (if y=12 then a else b).testBit (x/2)
 else decide (x<y) && (a &&& b)==0

def cpTable : List (Nat×Nat×Nat):=List.flatten [[(1,1,66399469452),(1,4,198992273172),(4,1,198992272990),(1,5,66401769762),(5,1,66303885794),(1,8,198992273172),(8,1,198992272990),(1,9,66401764272),(9,1,66303880304),(1,12,198992273172),(12,1,198992272990),(1,13,198998033472),(13,1,198997534064),(1,16,109993157652),(16,1,109993157470),(1,17,66399474942)],[(17,1,66301590974),(1,32,109993157652),(32,1,109993157470),(1,33,66399469452),(33,1,66301585484),(1,48,109993157652),(48,1,109993157470),(1,49,109998917952),(49,1,109998418544),(2,2,22125797772),(2,4,198991126182),(4,2,198991126000),(2,6,22128098082),(6,2,22030214114),(2,8,198991126182),(8,2,198991126000)],[(2,10,22128092592),(10,2,22030208624),(2,12,198991126182),(12,2,198991126000),(2,14,198998038542),(14,2,198997539134),(2,16,109992010662),(16,2,109992010480),(2,18,22125803262),(18,2,22027919294),(2,32,109992010662),(32,2,109992010480),(2,34,22125797772),(34,2,22027913804),(2,48,109992010662),(48,2,109992010480)],[(2,50,109998923022),(50,2,109998423614),(4,4,22128098082),(4,5,66401769762),(5,4,66303885794),(4,6,22128098082),(6,4,22030214114),(4,8,199020007424),(8,4,199013015712),(4,9,198992272990),(9,4,198992273172),(4,10,198991126000),(10,4,198991126182),(4,12,199222767072),(12,4,199124883104),(4,13,199109401456)],[(13,4,199214776544),(4,14,199109406526),(14,4,199214781614),(5,5,66401769762),(5,8,198992273172),(8,5,198992272990),(5,9,198998033472),(9,5,198997534064),(5,12,199214776544),(12,5,199109401456),(5,13,198998033472),(13,5,198997534064),(6,6,22128098082),(6,8,198991126182),(8,6,198991126000),(6,10,198998038542)],[(10,6,198997539134),(6,12,199214781614),(12,6,199109406526),(6,14,198998038542),(14,6,198997539134),(8,8,22128092592),(8,9,66401764272),(9,8,66303880304),(8,10,22128092592),(10,8,22030208624),(8,12,199222767072),(12,8,199124883104),(8,13,199109401456),(13,8,199214776544),(8,14,199109406526),(14,8,199214781614)],[(9,9,66401764272),(9,12,199214776544),(12,9,199109401456),(9,13,198998033472),(13,9,198997534064),(10,10,22128092592),(10,12,199214781614),(12,10,199109406526),(10,14,198998038542),(14,10,198997539134),(12,12,199222767072),(12,13,199109401456),(13,12,199214776544),(12,14,199109406526),(14,12,199214781614),(13,13,198998033472)],[(14,14,198998038542),(16,16,22125803262),(16,17,66399474942),(17,16,66301590974),(16,18,22125803262),(18,16,22027919294),(16,32,110050856384),(32,16,110043864672),(16,33,109993157470),(33,16,109993157652),(16,34,109992010480),(34,16,109992010662),(16,48,110673118752),(48,16,110575234784),(16,49,110529788656),(49,16,110635163744)],[(16,50,110529793726),(50,16,110635168814),(17,17,66399474942),(17,32,109993157652),(32,17,109993157470),(17,33,109998917952),(33,17,109998418544),(17,48,110635163744),(48,17,110529788656),(17,49,109998917952),(49,17,109998418544),(18,18,22125803262),(18,32,109992010662),(32,18,109992010480),(18,34,109998923022),(34,18,109998423614)],[(18,48,110635168814),(48,18,110529793726),(18,50,109998923022),(50,18,109998423614),(32,32,22125797772),(32,33,66399469452),(33,32,66301585484),(32,34,22125797772),(34,32,22027913804),(32,48,110673118752),(48,32,110575234784),(32,49,110529788656),(49,32,110635163744),(32,50,110529793726),(50,32,110635168814),(33,33,66399469452)],[(33,48,110635163744),(48,33,110529788656),(33,49,109998917952),(49,33,109998418544),(34,34,22125797772),(34,48,110635168814),(48,34,110529793726),(34,50,109998923022),(50,34,109998423614),(48,48,110673118752),(48,49,110529788656),(49,48,110635163744),(48,50,110529793726),(50,48,110635168814),(49,49,109998917952),(50,50,109998923022)]]

def cpMap (c:Nat)(i:Fin 10):Fin 14:=Fin.ofNat 14 (c/14^i.val)

def cpValid (a b c:Nat):Prop:=
 Function.Injective (cpMap c) ∧ ∀ i j:Fin 10,i<j→
 (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
 cpUpper a b (cpMap c i) (cpMap c j)=false
instance (a b c:Nat):Decidable (cpValid a b c):=by unfold cpValid Function.Injective;infer_instance

def cpGood (a b:Nat):Bool:=(cpTable.find? (fun t=>t.1==a && t.2.1==b)).isSome

def cpGroup (k:Fin 4):Nat:= (if k.val/2=0 then 1 else 2)+2^(2+2*(k.val%2))+2^(3+2*(k.val%2))

def cpForce (k:Fin 4)(a b:Nat):Prop:=
 a∈cpAllowed→b∈cpAllowed→a.testBit (k.val/2)=true→a.testBit (2+2*(k.val%2))=true→
 b.testBit (k.val/2)=true→b.testBit (3+2*(k.val%2))=true→
 (a=cpGroup k ∧ b=cpGroup k)∨(a≠b ∧ cpGood a b=true)
instance (k:Fin 4)(a b:Nat):Decidable (cpForce k a b):=by unfold cpForce;infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpAllowedComplete : ∀ a:Fin 64,
 (∀ i j:Fin 6,tcMask 13057 i j=true→¬(a.val.testBit i.val=true ∧ a.val.testBit j.val=true))→a.val∈cpAllowed:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpExtra : ∀ a:Fin 64,a.val∈cpAllowed→a.val≠0→∃ k:Fin 4,cpGood a.val (cpGroup k)=true:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpGroupInj : Function.Injective cpGroup:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert0 : ∀ t∈([(1,1,66399469452),(1,4,198992273172),(4,1,198992272990),(1,5,66401769762),(5,1,66303885794),(1,8,198992273172),(8,1,198992272990),(1,9,66401764272),(9,1,66303880304),(1,12,198992273172),(12,1,198992272990),(1,13,198998033472),(13,1,198997534064),(1,16,109993157652),(16,1,109993157470),(1,17,66399474942)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert1 : ∀ t∈([(17,1,66301590974),(1,32,109993157652),(32,1,109993157470),(1,33,66399469452),(33,1,66301585484),(1,48,109993157652),(48,1,109993157470),(1,49,109998917952),(49,1,109998418544),(2,2,22125797772),(2,4,198991126182),(4,2,198991126000),(2,6,22128098082),(6,2,22030214114),(2,8,198991126182),(8,2,198991126000)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert2 : ∀ t∈([(2,10,22128092592),(10,2,22030208624),(2,12,198991126182),(12,2,198991126000),(2,14,198998038542),(14,2,198997539134),(2,16,109992010662),(16,2,109992010480),(2,18,22125803262),(18,2,22027919294),(2,32,109992010662),(32,2,109992010480),(2,34,22125797772),(34,2,22027913804),(2,48,109992010662),(48,2,109992010480)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert3 : ∀ t∈([(2,50,109998923022),(50,2,109998423614),(4,4,22128098082),(4,5,66401769762),(5,4,66303885794),(4,6,22128098082),(6,4,22030214114),(4,8,199020007424),(8,4,199013015712),(4,9,198992272990),(9,4,198992273172),(4,10,198991126000),(10,4,198991126182),(4,12,199222767072),(12,4,199124883104),(4,13,199109401456)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert4 : ∀ t∈([(13,4,199214776544),(4,14,199109406526),(14,4,199214781614),(5,5,66401769762),(5,8,198992273172),(8,5,198992272990),(5,9,198998033472),(9,5,198997534064),(5,12,199214776544),(12,5,199109401456),(5,13,198998033472),(13,5,198997534064),(6,6,22128098082),(6,8,198991126182),(8,6,198991126000),(6,10,198998038542)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert5 : ∀ t∈([(10,6,198997539134),(6,12,199214781614),(12,6,199109406526),(6,14,198998038542),(14,6,198997539134),(8,8,22128092592),(8,9,66401764272),(9,8,66303880304),(8,10,22128092592),(10,8,22030208624),(8,12,199222767072),(12,8,199124883104),(8,13,199109401456),(13,8,199214776544),(8,14,199109406526),(14,8,199214781614)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert6 : ∀ t∈([(9,9,66401764272),(9,12,199214776544),(12,9,199109401456),(9,13,198998033472),(13,9,198997534064),(10,10,22128092592),(10,12,199214781614),(12,10,199109406526),(10,14,198998038542),(14,10,198997539134),(12,12,199222767072),(12,13,199109401456),(13,12,199214776544),(12,14,199109406526),(14,12,199214781614),(13,13,198998033472)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert7 : ∀ t∈([(14,14,198998038542),(16,16,22125803262),(16,17,66399474942),(17,16,66301590974),(16,18,22125803262),(18,16,22027919294),(16,32,110050856384),(32,16,110043864672),(16,33,109993157470),(33,16,109993157652),(16,34,109992010480),(34,16,109992010662),(16,48,110673118752),(48,16,110575234784),(16,49,110529788656),(49,16,110635163744)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert8 : ∀ t∈([(16,50,110529793726),(50,16,110635168814),(17,17,66399474942),(17,32,109993157652),(32,17,109993157470),(17,33,109998917952),(33,17,109998418544),(17,48,110635163744),(48,17,110529788656),(17,49,109998917952),(49,17,109998418544),(18,18,22125803262),(18,32,109992010662),(32,18,109992010480),(18,34,109998923022),(34,18,109998423614)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert9 : ∀ t∈([(18,48,110635168814),(48,18,110529793726),(18,50,109998923022),(50,18,109998423614),(32,32,22125797772),(32,33,66399469452),(33,32,66301585484),(32,34,22125797772),(34,32,22027913804),(32,48,110673118752),(48,32,110575234784),(32,49,110529788656),(49,32,110635163744),(32,50,110529793726),(50,32,110635168814),(33,33,66399469452)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert10 : ∀ t∈([(33,48,110635163744),(48,33,110529788656),(33,49,109998917952),(49,33,109998418544),(34,34,22125797772),(34,48,110635168814),(48,34,110529793726),(34,50,109998923022),(50,34,109998423614),(48,48,110673118752),(48,49,110529788656),(49,48,110635163744),(48,50,110529793726),(50,48,110635168814),(49,49,109998917952),(50,50,109998923022)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpTableValid : ∀ t∈cpTable,cpValid t.1 t.2.1 t.2.2:=by
 intro t ht
 unfold cpTable at ht
 obtain ⟨l,hl,hm⟩:=List.mem_flatten.mp ht
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
 rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact cpCert0 t hm
 · exact cpCert1 t hm
 · exact cpCert2 t hm
 · exact cpCert3 t hm
 · exact cpCert4 t hm
 · exact cpCert5 t hm
 · exact cpCert6 t hm
 · exact cpCert7 t hm
 · exact cpCert8 t hm
 · exact cpCert9 t hm
 · exact cpCert10 t hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpForce0 : ∀ a b:Fin 64,cpForce 0 a.val b.val:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpForce1 : ∀ a b:Fin 64,cpForce 1 a.val b.val:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpForce2 : ∀ a b:Fin 64,cpForce 2 a.val b.val:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpForce3 : ∀ a b:Fin 64,cpForce 3 a.val b.val:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpForced (k:Fin 4)(a b:Fin 64):cpForce k a.val b.val:=by
 fin_cases k
 · exact cpForce0 a b
 · exact cpForce1 a b
 · exact cpForce2 a b
 · exact cpForce3 a b

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpMapOfGood (a b:Nat)(hg:cpGood a b=true):
 ∃ e:Fin 10↪Fin 14,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
 cpUpper a b (e i) (e j)=false:=by
 unfold cpGood at hg
 cases he:cpTable.find? (fun t=>t.1==a && t.2.1==b) with
 | none=>simp [he] at hg
 | some z=>
   have hm:=List.mem_of_find?_eq_some he
   have hh:=List.find?_some he
   simp only [Bool.and_eq_true,beq_iff_eq] at hh
   obtain ⟨hi,hc⟩:=cpTableValid z hm
   refine ⟨⟨cpMap z.2.2,hi⟩,?_⟩
   simpa [hh.1,hh.2] using hc

def cpInc (a b:Fin 6)(i:Fin 14):Fin 18:=
 if h:i.val<12 then ⟨i.val,by omega⟩ else if i.val=12 then ⟨12+a.val,by omega⟩ else ⟨12+b.val,by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpInc_inj (a b:Fin 6)(hab:a≠b):Function.Injective (cpInc a b):=by
 intro i j h
 have H:=congrArg Fin.val h
 by_cases hi:i.val<12 <;> by_cases hj:j.val<12
 · exact Fin.ext (by simpa [cpInc,hi,hj] using H)
 · by_cases hj':j.val=12 <;> simp [cpInc,hi,hj,hj'] at H <;> omega
 · by_cases hi':i.val=12 <;> simp [cpInc,hi,hj,hi'] at H <;> omega
 · by_cases hi':i.val=12 <;> by_cases hj':j.val=12 <;> simp [cpInc,hi,hj,hi',hj'] at H
   · exact Fin.ext (by omega)
   · exact (hab (Fin.ext (by omega))).elim
   · exact (hab (Fin.ext (by omega))).elim
   · exact Fin.ext (by have h1:=i.isLt;have h2:=j.isLt;omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpTagAllowed {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)(u:Fin 6↪Fin n)
 (hD:∀ i j:Fin 6,tcMask 13057 i j=true↔Q.Adj (u i) (u j))(x:Fin n):
 d12tag Q u x∈cpAllowed:=by
 let a:Fin 64:=⟨d12tag Q u x,d12tag_lt Q u x⟩
 apply cpAllowedComplete a
 intro i j h hij
 change (d12tag Q u x).testBit i.val=true ∧ (d12tag Q u x).testBit j.val=true at hij
 rw [d12tag_bit,d12tag_bit] at hij
 have had:Q.Adj (u i) (u j):=(hD i j).mp h
 exact Q.isIndepSet_neighborSet_of_triangleFree ht x (of_decide_eq_true hij.1) (of_decide_eq_true hij.2) had.ne had

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpIntersectNoEdge {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)(u:Fin 6↪Fin n)
 (x y:Fin n)(h:Q.Adj x y):d12tag Q u x &&& d12tag Q u y=0:=by
 apply Nat.eq_of_testBit_eq
 intro k
 rw [Nat.testBit_and,Nat.zero_testBit]
 by_cases hk:k<6
 · let j:Fin 6:=⟨k,hk⟩
   change ((d12tag Q u x).testBit j.val && (d12tag Q u y).testBit j.val)=false
   rw [d12tag_bit,d12tag_bit]
   by_cases ha:Q.Adj x (u j)
   · have hb:¬Q.Adj y (u j):=fun hb=>Q.isIndepSet_neighborSet_of_triangleFree ht _ ha.symm hb.symm h.ne h
     simp [ha,hb]
   · simp [ha]
 · have hk':6≤k:=by omega
   have H:d12tag Q u x<2^k:=lt_of_lt_of_le (d12tag_lt Q u x) (by exact Nat.pow_le_pow_right (by decide : 0<2) hk')
   rw [Nat.testBit_eq_false_of_lt H]
   simp

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpUpperSym (a b:Nat)(i j:Fin 14):cpUpper a b i j=cpUpper a b j i:=by
 simp only [cpUpper,min_comm,max_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpUpperSound {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)
 (u v:Fin 6↪Fin n)(hD:∀ i j:Fin 6,tcMask 13057 i j=true↔Q.Adj (u i) (u j))
 (a b:Fin 6)(i j:Fin 14)(had:Q.Adj (d12b u v (cpInc a b i)) (d12b u v (cpInc a b j))):
 cpUpper (d12tag Q u (v a)) (d12tag Q u (v b)) i j=true:=by
 classical
 have H (i j:Fin 14)(hle:i.val≤j.val)
     (had:Q.Adj (d12b u v (cpInc a b i)) (d12b u v (cpInc a b j))):
     cpUpper (d12tag Q u (v a)) (d12tag Q u (v b)) i j=true:=by
   by_cases hi:i.val<12 <;> by_cases hj:j.val<12
   · unfold cpUpper
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_pos hj]
     apply (hD _ _).mpr
     simpa [cpInc,d12b,hi,hj] using had
   · unfold cpUpper
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_neg hj]
     by_cases h:j.val=12
     · have H0:=d12tag_bit Q u (v a) ⟨i.val/2,by omega⟩
       have ha:Q.Adj (v a) (u ⟨i.val/2,by omega⟩):=by
         simpa [cpInc,d12b,hi,hj,h] using had.symm
       rw [if_pos h]
       exact H0.trans (decide_eq_true ha)
     · have H0:=d12tag_bit Q u (v b) ⟨i.val/2,by omega⟩
       have ha:Q.Adj (v b) (u ⟨i.val/2,by omega⟩):=by
         simpa [cpInc,d12b,hi,hj,h] using had.symm
       rw [if_neg h]
       exact H0.trans (decide_eq_true ha)
   · omega
   · have hne:i≠j:=fun h=>by subst j;exact Q.irrefl had
     have hi':i.val=12:=by have h0:=i.isLt;have h1:=j.isLt;have h2:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hj':j.val=13:=by have h0:=j.isLt;have h2:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hb:Q.Adj (v a) (v b):=by simpa [cpInc,d12b,hi,hj,hi',hj'] using had
     unfold cpUpper
     simp [min_eq_left hle,max_eq_right hle,hi,hi',hj',cpIntersectNoEdge Q ht u _ _ hb]
 rcases le_total i.val j.val with h|h
 · exact H i j h had
 · rw [cpUpperSym]
   exact H j i h had.symm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpPairEmbedding {n:Nat}(Q:SimpleGraph (Fin n))(f:Fin 18→Fin n)
 (w:Fin n→Nat)(ht:Q.CliqueFree 3)(hw:∀ i,1≤w i∧w i≤2)
 (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=w i)
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter (fun i=>w i=2))
 (hV:univ.image v=univ.filter (fun i=>w i=1))
 (hD:∀ i j:Fin 6,tcMask 13057 i j=true↔Q.Adj (u i) (u j))
 (a b:Fin 6)(hne:a≠b)
 (hg:cpGood (d12tag Q u (v a)) (d12tag Q u (v b))=true):
 ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
 obtain ⟨e,he⟩:=cpMapOfGood _ _ hg
 apply firstD12lift Q f w hw hf u v hU hV (e.trans ⟨cpInc a b,cpInc_inj a b hne⟩)
 intro i j hij hb had
 exact Bool.noConfusion ((cpUpperSound Q ht u v hD a b (e i) (e j) had).symm.trans (he i j hij hb))

def cpEnd (k:Fin 4):Fin 6:=⟨k.val/2,by omega⟩

def cpSide (k:Fin 4)(j:Fin 2):Fin 6:=⟨2+2*(k.val%2)+j.val,by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpMustNo : ∀ (k:Fin 4)(j:Fin 2),cpEnd k≠cpSide k j ∧
 tcMask 13057 (cpEnd k) (cpSide k j)=false ∧
 ∀ z:Fin 6,¬(tcMask 13057 (cpEnd k) z=true ∧ tcMask 13057 (cpSide k j) z=true):=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpWeightedTripleTwo {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)
 (ha:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤7)
 (T:Finset (Fin n))(hT:T.card=3)(hi:Q.IsIndepSet (T:Set (Fin n)))(hw:∀ i∈T,w i=2)
 (x y:Fin n)(hx:w x=1)(hy:w y=1)(hne:x≠y)(hn:¬Q.Adj x y)
 (hnx:∀ i∈T,¬Q.Adj x i)(hny:∀ i∈T,¬Q.Adj y i):False:=by
 classical
 have hxT:x∉T:=fun h=>by have H:=hw x h;omega
 have hyT:y∉T:=fun h=>by have H:=hw y h;omega
 have hI:Q.IsIndepSet (↑(insert x (insert y T)):Set (Fin n)):=by
   intro a ha b hb hne' had
   simp only [coe_insert,Set.mem_insert_iff,mem_coe] at ha hb
   rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb
   all_goals first | exact hne' rfl | exact hn had | exact hn had.symm |
     exact hnx _ hb had | exact hny _ hb had | exact hnx _ ha had.symm |
     exact hny _ ha had.symm | exact hi ha hb hne' had
 have H:=ha _ hI
 have hsum:(∑ i∈T,w i)=6:=by
   rw [show (∑ i∈T,w i)=∑ _i∈T,(2:Nat) from sum_congr rfl hw];simp [hT]
 rw [sum_insert (by simp [hne,hxT]),sum_insert hyT,hx,hy,hsum] at H
 omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCoreImpossible {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(f:Fin 18→Fin n)
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (hw:∀ i,1≤w i∧w i≤2)
 (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=w i)
 (ha:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤7)
 (hn:¬∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j))
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter fun i=>w i=2)
 (hV:univ.image v=univ.filter fun i=>w i=1)
 (hD:∀ i j:Fin 6,tcMask 13057 i j=true↔Q.Adj (u i) (u j)):False:=by
 classical
 have hUw (i:Fin 6):w (u i)=2:=by
   have H:u i∈univ.filter (fun i=>w i=2):=hU ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
   exact (mem_filter.mp H).2
 have hVw (i:Fin 6):w (v i)=1:=by
   have H:v i∈univ.filter (fun i=>w i=1):=hV ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
   exact (mem_filter.mp H).2
 let tag (i:Fin 6):Nat:=d12tag Q u (v i)
 have haTag (i:Fin 6):tag i∈cpAllowed:=cpTagAllowed Q hm.1 u hD (v i)
 have hbit (i j:Fin 6):(tag i).testBit j.val=decide (Q.Adj (v i) (u j)):=d12tag_bit Q u (v i) j
 have hbad (i j:Fin 6)(hne:i≠j):cpGood (tag i) (tag j)≠true:=fun h=>hn (cpPairEmbedding Q f w hm.1 hw hf u v hU hV hD i j hne h)
 have hmust (k:Fin 4)(j:Fin 2):∃ i:Fin 6,(tag i).testBit (cpEnd k).val=true ∧ (tag i).testBit (cpSide k j).val=true:=by
   obtain ⟨z,hz1,hz2⟩:=d12nonedge_common Q hm (u.injective.ne (cpMustNo k j).1)
     (fun had=>Bool.noConfusion ((hD _ _).mpr had |>.symm.trans (cpMustNo k j).2.1))
   rcases show w z=1∨w z=2 by have H:=hw z;omega with h1|h2
   · have hz:z∈univ.image v:=hV.symm ▸ mem_filter.mpr ⟨mem_univ _,h1⟩
     obtain ⟨i,_,rfl⟩:=mem_image.mp hz
     exact ⟨i,(hbit i _).trans (decide_eq_true hz1.symm),(hbit i _).trans (decide_eq_true hz2.symm)⟩
   · have hz:z∈univ.image u:=hU.symm ▸ mem_filter.mpr ⟨mem_univ _,h2⟩
     obtain ⟨i,_,rfl⟩:=mem_image.mp hz
     exact ((cpMustNo k j).2.2 i ⟨(hD _ _).mpr hz1,(hD _ _).mpr hz2⟩).elim
 have hgroup (k:Fin 4):∃ i:Fin 6,tag i=cpGroup k:=by
   obtain ⟨i,hi0,hi1⟩:=hmust k 0
   obtain ⟨j,hj0,hj1⟩:=hmust k 1
   have hside:(cpSide k 1).val=3+2*(k.val%2):=by change 2+2*(k.val%2)+1=3+2*(k.val%2);omega
   rw [hside] at hj1
   have H:=cpForced k ⟨tag i,d12tag_lt Q u (v i)⟩ ⟨tag j,d12tag_lt Q u (v j)⟩
   have H':(tag i=cpGroup k ∧ tag j=cpGroup k)∨(tag i≠tag j ∧ cpGood (tag i) (tag j)=true):=
     H (haTag i) (haTag j) hi0 hi1 hj0 hj1
   rcases H' with h|h
   · exact ⟨i,h.1⟩
   · exact (hbad i j (fun he=>h.1 (congrArg tag he)) h.2).elim
 choose g hg using hgroup
 have hgi:Function.Injective g:=fun i j h=>cpGroupInj ((hg i).symm.trans ((congrArg tag h).trans (hg j)))
 let G:Finset (Fin 6):=univ.image g
 have hGc:G.card=4:=by simp [G,card_image_of_injective _ hgi]
 let X:Finset (Fin 6):=univ\G
 have hXc:X.card=2:=by unfold X;rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hGc]
 have hzero (i:Fin 6)(hi:i∈X):tag i=0:=by
   by_contra h
   obtain ⟨k,hk⟩:=cpExtra ⟨tag i,d12tag_lt Q u (v i)⟩ (haTag i) h
   have hne:i≠g k:=fun he=>(mem_sdiff.mp hi).2 (mem_image.mpr ⟨k,mem_univ _,he.symm⟩)
   rw [←hg] at hk
   exact hbad i (g k) hne hk
 obtain ⟨a,b,hab,hX⟩:=card_eq_two.mp hXc
 have haX:a∈X:=by rw [hX];simp
 have hbX:b∈X:=by rw [hX];simp
 let c:=g 3
 have hcG:c∈G:=mem_image.mpr ⟨3,mem_univ _,rfl⟩
 have hac:a≠c:=fun he=>(mem_sdiff.mp haX).2 (he.symm ▸ hcG)
 have hbc:b≠c:=fun he=>(mem_sdiff.mp hbX).2 (he.symm ▸ hcG)
 let T:Finset (Fin n):={u 0,u 2,u 3}
 have hT:T.card=3:=by simp [T,u.injective.ne (by decide : (0:Fin 6)≠2),u.injective.ne (by decide : (0:Fin 6)≠3),u.injective.ne (by decide : (2:Fin 6)≠3)]
 have hTI:Q.IsIndepSet (T:Set (Fin n)):=by
   intro x hx y hy hne had
   simp only [T,mem_coe,mem_insert,mem_singleton] at hx hy
   rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
   all_goals first | exact hne rfl | exact Bool.noConfusion ((hD _ _).mpr had)
 have hTw (i:Fin n)(hi:i∈T):w i=2:=by
   simp only [T,mem_insert,mem_singleton] at hi
   rcases hi with rfl|rfl|rfl <;> exact hUw _
 have hca:tag c=50:=(hg 3).trans (by decide)
 have hNo (x:Fin 6)(hx:tag x=0∨tag x=50)(z:Fin n)(hz:z∈T):¬Q.Adj (v x) z:=by
   intro had
   simp only [T,mem_insert,mem_singleton] at hz
   rcases hz with rfl|rfl|rfl
   all_goals 
     first
     | have H:=(hbit x 0).trans (decide_eq_true had);rcases hx with h|h <;> rw [h] at H <;> contradiction
     | have H:=(hbit x 2).trans (decide_eq_true had);rcases hx with h|h <;> rw [h] at H <;> contradiction
     | have H:=(hbit x 3).trans (decide_eq_true had);rcases hx with h|h <;> rw [h] at H <;> contradiction
 have H1:=hNo a (Or.inl (hzero a haX))
 have H2:=hNo b (Or.inl (hzero b hbX))
 have H3:=hNo c (Or.inr hca)
 by_cases hab':Q.Adj (v a) (v b)
 · by_cases hac':Q.Adj (v a) (v c)
   · have hbc':¬Q.Adj (v b) (v c):=Q.isIndepSet_neighborSet_of_triangleFree hm.1 _ hab' hac' (v.injective.ne hbc)
     exact cpWeightedTripleTwo Q w ha T hT hTI hTw _ _ (hVw _) (hVw _) (v.injective.ne hbc) hbc' H2 H3
   · exact cpWeightedTripleTwo Q w ha T hT hTI hTw _ _ (hVw _) (hVw _) (v.injective.ne hac) hac' H1 H3
 · exact cpWeightedTripleTwo Q w ha T hT hTI hTw _ _ (hVw _) (hVw _) (v.injective.ne hab) hab' H1 H2

def pathAllowed : List Nat:=[0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,32,34,40,42,48]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathAllowedComplete : ∀ a:Fin 64,
 (∀ i j:Fin 6,tcMask 5792 i j=true→¬(a.val.testBit i.val=true ∧ a.val.testBit j.val=true))→a.val∈pathAllowed:=by decide

def pathUpper (a b:Nat)(i j:Fin 14):Bool:=
 let x:=min i.val j.val
 let y:=max i.val j.val
 if hx:x<12 then
   if hy:y<12 then tcMask 5792 (⟨x/2,by omega⟩:Fin 6) ⟨y/2,by omega⟩
   else (if y=12 then a else b).testBit (x/2)
 else decide (x<y) && (a &&& b)==0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathTagShape1 : ∀ a:Fin 64,a.val∈pathAllowed→a.val.testBit 0=true→a.val.testBit 4=true→a.val=17∨a.val=21:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathTagShape2 : ∀ a:Fin 64,a.val∈pathAllowed→a.val.testBit 4=true→a.val.testBit 5=true→a.val=48:=by decide

def pathMap : Fin 10→Fin 14:=![4,0,12,5,6,7,13,1,2,3]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathMapInj : Function.Injective pathMap:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathMap17 : ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→pathUpper 17 48 (pathMap i) (pathMap j)=false:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathMap21 : ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→pathUpper 21 48 (pathMap i) (pathMap j)=false:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathTagAllowed {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)(u:Fin 6↪Fin n)
 (hD:∀ i j:Fin 6,tcMask 5792 i j=true↔Q.Adj (u i) (u j))(x:Fin n):
 d12tag Q u x∈pathAllowed:=by
 let a:Fin 64:=⟨d12tag Q u x,d12tag_lt Q u x⟩
 apply pathAllowedComplete a
 intro i j h hij
 change (d12tag Q u x).testBit i.val=true ∧ (d12tag Q u x).testBit j.val=true at hij
 rw [d12tag_bit,d12tag_bit] at hij
 have had:Q.Adj (u i) (u j):=(hD i j).mp h
 exact Q.isIndepSet_neighborSet_of_triangleFree ht x (of_decide_eq_true hij.1) (of_decide_eq_true hij.2) had.ne had

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathUpperSym (a b:Nat)(i j:Fin 14):pathUpper a b i j=pathUpper a b j i:=by
 simp only [pathUpper,min_comm,max_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathUpperSound {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)
 (u v:Fin 6↪Fin n)(hD:∀ i j:Fin 6,tcMask 5792 i j=true↔Q.Adj (u i) (u j))
 (a b:Fin 6)(i j:Fin 14)(had:Q.Adj (d12b u v (cpInc a b i)) (d12b u v (cpInc a b j))):
 pathUpper (d12tag Q u (v a)) (d12tag Q u (v b)) i j=true:=by
 classical
 have H (i j:Fin 14)(hle:i.val≤j.val)
     (had:Q.Adj (d12b u v (cpInc a b i)) (d12b u v (cpInc a b j))):
     pathUpper (d12tag Q u (v a)) (d12tag Q u (v b)) i j=true:=by
   by_cases hi:i.val<12 <;> by_cases hj:j.val<12
   · unfold pathUpper
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_pos hj]
     apply (hD _ _).mpr
     simpa [cpInc,d12b,hi,hj] using had
   · unfold pathUpper
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_neg hj]
     by_cases h:j.val=12
     · have H0:=d12tag_bit Q u (v a) ⟨i.val/2,by omega⟩
       have ha:Q.Adj (v a) (u ⟨i.val/2,by omega⟩):=by
         simpa [cpInc,d12b,hi,hj,h] using had.symm
       rw [if_pos h]
       exact H0.trans (decide_eq_true ha)
     · have H0:=d12tag_bit Q u (v b) ⟨i.val/2,by omega⟩
       have ha:Q.Adj (v b) (u ⟨i.val/2,by omega⟩):=by
         simpa [cpInc,d12b,hi,hj,h] using had.symm
       rw [if_neg h]
       exact H0.trans (decide_eq_true ha)
   · omega
   · have hne:i≠j:=fun h=>by subst j;exact Q.irrefl had
     have hi':i.val=12:=by have h0:=i.isLt;have h1:=j.isLt;have h2:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hj':j.val=13:=by have h0:=j.isLt;have h2:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hb:Q.Adj (v a) (v b):=by simpa [cpInc,d12b,hi,hj,hi',hj'] using had
     unfold pathUpper
     simp [min_eq_left hle,max_eq_right hle,hi,hi',hj',cpIntersectNoEdge Q ht u _ _ hb]
 rcases le_total i.val j.val with h|h
 · exact H i j h had
 · rw [pathUpperSym]
   exact H j i h had.symm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem doubleMustSingleton {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)(hw:∀ i,1≤w i∧w i≤2)
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter fun i=>w i=2)(hV:univ.image v=univ.filter fun i=>w i=1)
 (m:Nat)(hD:∀ i j:Fin 6,tcMask m i j=true↔Q.Adj (u i) (u j))
 (i j:Fin 6)(hne:i≠j)(hn:tcMask m i j=false)
 (hcommon:∀ z:Fin 6,¬(tcMask m i z=true ∧ tcMask m j z=true)):
 ∃ k:Fin 6,(d12tag Q u (v k)).testBit i.val=true ∧ (d12tag Q u (v k)).testBit j.val=true:=by
 classical
 obtain ⟨z,h1,h2⟩:=d12nonedge_common Q hm (u.injective.ne hne)
    (fun had=>Bool.noConfusion ((hD _ _).mpr had |>.symm.trans hn))
 rcases show w z=1∨w z=2 by have H:=hw z;omega with hz|hz
 · have H:z∈univ.image v:=hV.symm ▸ mem_filter.mpr ⟨mem_univ _,hz⟩
   obtain ⟨k,_,rfl⟩:=mem_image.mp H
   exact ⟨k,(d12tag_bit Q u _ _).trans (decide_eq_true h1.symm),(d12tag_bit Q u _ _).trans (decide_eq_true h2.symm)⟩
 · have H:z∈univ.image u:=hU.symm ▸ mem_filter.mpr ⟨mem_univ _,hz⟩
   obtain ⟨k,_,rfl⟩:=mem_image.mp H
   exact (hcommon k ⟨(hD _ _).mpr h1,(hD _ _).mpr h2⟩).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathCoreEmbedding {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(f:Fin 18→Fin n)
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (hw:∀ i,1≤w i∧w i≤2)
 (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=w i)
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter fun i=>w i=2)
 (hV:univ.image v=univ.filter fun i=>w i=1)
 (hD:∀ i j:Fin 6,tcMask 5792 i j=true↔Q.Adj (u i) (u j)):
 ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
 obtain ⟨a,ha0,ha4⟩:=doubleMustSingleton Q w hm hw u v hU hV 5792 hD 0 4 (by decide) (by decide) (by decide)
 obtain ⟨b,hb4,hb5⟩:=doubleMustSingleton Q w hm hw u v hU hV 5792 hD 4 5 (by decide) (by decide) (by decide)
 have ha: d12tag Q u (v a)=17∨d12tag Q u (v a)=21:=
   pathTagShape1 ⟨_,d12tag_lt Q u (v a)⟩ (pathTagAllowed Q hm.1 u hD (v a)) ha0 ha4
 have hb:d12tag Q u (v b)=48:=
   pathTagShape2 ⟨_,d12tag_lt Q u (v b)⟩ (pathTagAllowed Q hm.1 u hD (v b)) hb4 hb5
 have hne:a≠b:=fun he=>by rw [he,hb] at ha;omega
 let e:Fin 10↪Fin 14:=⟨pathMap,pathMapInj⟩
 apply firstD12lift Q f w hw hf u v hU hV (e.trans ⟨cpInc a b,cpInc_inj a b hne⟩)
 intro i j hij hbit had
 have H:=pathUpperSound Q hm.1 u v hD a b (e i) (e j) had
 change pathUpper (d12tag Q u (v a)) (d12tag Q u (v b)) (pathMap i) (pathMap j)=true at H
 rw [hb] at H
 rcases ha with h|h
 · rw [h,pathMap17 i j hij hbit] at H; contradiction
 · rw [h,pathMap21 i j hij hbit] at H; contradiction

def p3Allowed : List Nat:=[0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,24,25,32,34,36,38,40,42]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3AllowedComplete : ∀ a:Fin 64,
 (∀ i j:Fin 6,tcMask 17568 i j=true→¬(a.val.testBit i.val=true ∧ a.val.testBit j.val=true))→a.val∈p3Allowed:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3Shape1 : ∀ a:Fin 64,a.val∈p3Allowed→a.val.testBit 0=true→a.val.testBit 1=true→a.val∈([3,7,11]:List Nat):=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3Shape2 : ∀ a:Fin 64,a.val∈p3Allowed→a.val.testBit 2=true→a.val.testBit 4=true→a.val∈([20,21]:List Nat):=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3Shape3 : ∀ a:Fin 64,a.val∈p3Allowed→a.val.testBit 3=true→a.val.testBit 4=true→a.val∈([24,25]:List Nat):=by decide

def p3Upper (tags:Fin 3→Nat)(i j:Fin 15):Bool:=
 let x:=min i.val j.val
 let y:=max i.val j.val
 if hx:x<12 then
   if hy:y<12 then tcMask 17568 (⟨x/2,by omega⟩:Fin 6) ⟨y/2,by omega⟩
   else (tags ⟨y-12,by omega⟩).testBit (x/2)
 else decide (x<y) && (tags ⟨x-12,by omega⟩ &&& tags ⟨y-12,by omega⟩)==0

def p3Map (a b c:Nat):Fin 10→Fin 15:=
 if b=20 then
   if c=24 then ![4,0,10,5,13,6,14,1,2,3] else ![0,6,14,1,10,11,13,7,2,3]
 else if c=24 then ![0,4,13,1,10,11,14,5,2,3]
 else if a=11 then ![6,2,12,7,14,4,13,3,10,11] else ![4,2,12,5,13,6,14,3,10,11]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3MapCheck : ∀ a∈([3,7,11]:List Nat),∀ b∈([20,21]:List Nat),∀ c∈([24,25]:List Nat),
 Function.Injective (p3Map a b c) ∧ ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
 p3Upper ![a,b,c] (p3Map a b c i) (p3Map a b c j)=false:=by decide

def p3Inc (s:Fin 3↪Fin 6)(i:Fin 15):Fin 18:=
 if h:i.val<12 then ⟨i.val,by omega⟩ else ⟨12+(s ⟨i.val-12,by omega⟩).val,by have H:=(s ⟨i.val-12,by omega⟩).isLt;omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3IncInj (s:Fin 3↪Fin 6):Function.Injective (p3Inc s):=by
 intro i j h
 have H:=congrArg Fin.val h
 by_cases hi:i.val<12 <;> by_cases hj:j.val<12 <;> simp [p3Inc,hi,hj] at H
 · exact Fin.ext H
 · have h0:=(s ⟨j.val-12,by omega⟩).isLt;omega
 · have h0:=(s ⟨i.val-12,by omega⟩).isLt;omega
 · have H':s ⟨i.val-12,by omega⟩=s ⟨j.val-12,by omega⟩:=Fin.ext H
   have h0:=congrArg Fin.val (s.injective H')
   apply Fin.ext
   change i.val-12=j.val-12 at h0
   omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3TagAllowed {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)(u:Fin 6↪Fin n)
 (hD:∀ i j:Fin 6,tcMask 17568 i j=true↔Q.Adj (u i) (u j))(x:Fin n):
 d12tag Q u x∈p3Allowed:=by
 let a:Fin 64:=⟨d12tag Q u x,d12tag_lt Q u x⟩
 apply p3AllowedComplete a
 intro i j h hij
 change (d12tag Q u x).testBit i.val=true ∧ (d12tag Q u x).testBit j.val=true at hij
 rw [d12tag_bit,d12tag_bit] at hij
 have had:Q.Adj (u i) (u j):=(hD i j).mp h
 exact Q.isIndepSet_neighborSet_of_triangleFree ht x (of_decide_eq_true hij.1) (of_decide_eq_true hij.2) had.ne had

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3UpperSym (tags:Fin 3→Nat)(i j:Fin 15):p3Upper tags i j=p3Upper tags j i:=by simp only [p3Upper,min_comm,max_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3UpperSound {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)
 (u v:Fin 6↪Fin n)(hD:∀ i j:Fin 6,tcMask 17568 i j=true↔Q.Adj (u i) (u j))
 (s:Fin 3↪Fin 6)(i j:Fin 15)(had:Q.Adj (d12b u v (p3Inc s i)) (d12b u v (p3Inc s j))):
 p3Upper (fun k=>d12tag Q u (v (s k))) i j=true:=by
 classical
 have H (i j:Fin 15)(hle:i.val≤j.val)
     (had:Q.Adj (d12b u v (p3Inc s i)) (d12b u v (p3Inc s j))):
     p3Upper (fun k=>d12tag Q u (v (s k))) i j=true:=by
   by_cases hi:i.val<12 <;> by_cases hj:j.val<12
   · unfold p3Upper
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_pos hj]
     apply (hD _ _).mpr
     simpa [p3Inc,d12b,hi,hj] using had
   · unfold p3Upper
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_neg hj]
     have ha:Q.Adj (v (s ⟨j.val-12,by omega⟩)) (u ⟨i.val/2,by omega⟩):=by
       simpa [p3Inc,d12b,hi,hj] using had.symm
     exact (d12tag_bit Q u _ _).trans (decide_eq_true ha)
   · omega
   · have hne:i≠j:=fun h=>by subst j;exact Q.irrefl had
     have hlt:i.val<j.val:=by have H:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hb:Q.Adj (v (s ⟨i.val-12,by omega⟩)) (v (s ⟨j.val-12,by omega⟩)):=by
       simpa [p3Inc,d12b,hi,hj] using had
     unfold p3Upper
     simp [min_eq_left hle,max_eq_right hle,hi,hlt,cpIntersectNoEdge Q ht u _ _ hb]
 rcases le_total i.val j.val with h|h
 · exact H i j h had
 · rw [p3UpperSym]
   exact H j i h had.symm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathPairCoreEmbedding {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(f:Fin 18→Fin n)
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (hw:∀ i,1≤w i∧w i≤2)
 (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=w i)
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter fun i=>w i=2)
 (hV:univ.image v=univ.filter fun i=>w i=1)
 (hD:∀ i j:Fin 6,tcMask 17568 i j=true↔Q.Adj (u i) (u j)):
 ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
 obtain ⟨a,ha0,ha1⟩:=doubleMustSingleton Q w hm hw u v hU hV 17568 hD 0 1 (by decide) (by decide) (by decide)
 obtain ⟨b,hb2,hb4⟩:=doubleMustSingleton Q w hm hw u v hU hV 17568 hD 2 4 (by decide) (by decide) (by decide)
 obtain ⟨c,hc3,hc4⟩:=doubleMustSingleton Q w hm hw u v hU hV 17568 hD 3 4 (by decide) (by decide) (by decide)
 have ha:=p3Shape1 ⟨_,d12tag_lt Q u (v a)⟩ (p3TagAllowed Q hm.1 u hD (v a)) ha0 ha1
 have hb:=p3Shape2 ⟨_,d12tag_lt Q u (v b)⟩ (p3TagAllowed Q hm.1 u hD (v b)) hb2 hb4
 have hc:=p3Shape3 ⟨_,d12tag_lt Q u (v c)⟩ (p3TagAllowed Q hm.1 u hD (v c)) hc3 hc4
 let ta:=d12tag Q u (v a)
 let tb:=d12tag Q u (v b)
 let tc:=d12tag Q u (v c)
 change ta∈[3,7,11] at ha
 change tb∈[20,21] at hb
 change tc∈[24,25] at hc
 have hab:a≠b:=fun h=>by subst b;change ta∈[20,21] at hb;simp at ha hb;omega
 have hac:a≠c:=fun h=>by subst c;change ta∈[24,25] at hc;simp at ha hc;omega
 have hbc:b≠c:=fun h=>by subst c;change tb∈[24,25] at hc;simp at hb hc;omega
 let s:Fin 3↪Fin 6:=⟨![a,b,c],by intro i j h;fin_cases i <;> fin_cases j <;> simp_all⟩
 have htag:(fun k=>d12tag Q u (v (s k)))=(![ta,tb,tc]:Fin 3→Nat):=by funext i;fin_cases i <;> rfl
 obtain ⟨he,hmap⟩:=p3MapCheck ta ha tb hb tc hc
 let e:Fin 10↪Fin 15:=⟨p3Map ta tb tc,he⟩
 apply firstD12lift Q f w hw hf u v hU hV (e.trans ⟨p3Inc s,p3IncInj s⟩)
 intro i j hij hbit had
 have H:=p3UpperSound Q hm.1 u v hD s (e i) (e j) had
 rw [htag] at H
 exact Bool.noConfusion (H.symm.trans (hmap i j hij hbit))

def m3Allowed:List Nat:=[0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,24,25,32,34,36,38,40,42,48,52,56]

def m3Low:List Nat:=[0,1,2,4,8,16,32]

def m3Pair:List Nat:=[3,5,6,9,10,17,20,24,34,36,40,48]

def m3Triple:List Nat:=[7,11,21,25,38,42,52,56]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3AllowedComplete : ∀ a:Fin 64,
 (∀ i j:Fin 6,tcMask 1184 i j=true→¬(a.val.testBit i.val=true ∧ a.val.testBit j.val=true))→a.val∈m3Allowed:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3Partition : ∀ a∈m3Allowed,a∈m3Low∨a∈m3Pair∨a∈m3Triple:=by decide

def m3Upper2 (a b:Nat)(i j:Fin 14):Bool:=
 let x:=min i.val j.val
 let y:=max i.val j.val
 if hx:x<12 then
   if hy:y<12 then tcMask 1184 (⟨x/2,by omega⟩:Fin 6) ⟨y/2,by omega⟩
   else (if y=12 then a else b).testBit (x/2)
 else decide (x<y) && (a &&& b)==0

def m3Upper3 (tags:Fin 3→Nat)(i j:Fin 15):Bool:=
 let x:=min i.val j.val
 let y:=max i.val j.val
 if hx:x<12 then
   if hy:y<12 then tcMask 1184 (⟨x/2,by omega⟩:Fin 6) ⟨y/2,by omega⟩
   else (tags ⟨y-12,by omega⟩).testBit (x/2)
 else decide (x<y) && (tags ⟨x-12,by omega⟩ &&& tags ⟨y-12,by omega⟩)==0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3TagAllowed {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)(u:Fin 6↪Fin n)
 (hD:∀ i j:Fin 6,tcMask 1184 i j=true↔Q.Adj (u i) (u j))(x:Fin n):
 d12tag Q u x∈m3Allowed:=by
 let a:Fin 64:=⟨d12tag Q u x,d12tag_lt Q u x⟩
 apply m3AllowedComplete a
 intro i j h hij
 change (d12tag Q u x).testBit i.val=true ∧ (d12tag Q u x).testBit j.val=true at hij
 rw [d12tag_bit,d12tag_bit] at hij
 have had:Q.Adj (u i) (u j):=(hD i j).mp h
 exact Q.isIndepSet_neighborSet_of_triangleFree ht x (of_decide_eq_true hij.1) (of_decide_eq_true hij.2) had.ne had

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3Upper2Sym (a b:Nat)(i j:Fin 14):m3Upper2 a b i j=m3Upper2 a b j i:=by
 simp only [m3Upper2,min_comm,max_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3Upper2Sound {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)
 (u v:Fin 6↪Fin n)(hD:∀ i j:Fin 6,tcMask 1184 i j=true↔Q.Adj (u i) (u j))
 (a b:Fin 6)(i j:Fin 14)(had:Q.Adj (d12b u v (cpInc a b i)) (d12b u v (cpInc a b j))):
 m3Upper2 (d12tag Q u (v a)) (d12tag Q u (v b)) i j=true:=by
 classical
 have H (i j:Fin 14)(hle:i.val≤j.val)
     (had:Q.Adj (d12b u v (cpInc a b i)) (d12b u v (cpInc a b j))):
     m3Upper2 (d12tag Q u (v a)) (d12tag Q u (v b)) i j=true:=by
   by_cases hi:i.val<12 <;> by_cases hj:j.val<12
   · unfold m3Upper2
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_pos hj]
     apply (hD _ _).mpr
     simpa [cpInc,d12b,hi,hj] using had
   · unfold m3Upper2
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_neg hj]
     by_cases h:j.val=12
     · have H0:=d12tag_bit Q u (v a) ⟨i.val/2,by omega⟩
       have ha:Q.Adj (v a) (u ⟨i.val/2,by omega⟩):=by
         simpa [cpInc,d12b,hi,hj,h] using had.symm
       rw [if_pos h]
       exact H0.trans (decide_eq_true ha)
     · have H0:=d12tag_bit Q u (v b) ⟨i.val/2,by omega⟩
       have ha:Q.Adj (v b) (u ⟨i.val/2,by omega⟩):=by
         simpa [cpInc,d12b,hi,hj,h] using had.symm
       rw [if_neg h]
       exact H0.trans (decide_eq_true ha)
   · omega
   · have hne:i≠j:=fun h=>by subst j;exact Q.irrefl had
     have hi':i.val=12:=by have h0:=i.isLt;have h1:=j.isLt;have h2:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hj':j.val=13:=by have h0:=j.isLt;have h2:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hb:Q.Adj (v a) (v b):=by simpa [cpInc,d12b,hi,hj,hi',hj'] using had
     unfold m3Upper2
     simp [min_eq_left hle,max_eq_right hle,hi,hi',hj',cpIntersectNoEdge Q ht u _ _ hb]
 rcases le_total i.val j.val with h|h
 · exact H i j h had
 · rw [m3Upper2Sym]
   exact H j i h had.symm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3Upper3Sym (tags:Fin 3→Nat)(i j:Fin 15):m3Upper3 tags i j=m3Upper3 tags j i:=by simp only [m3Upper3,min_comm,max_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3Upper3Sound {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)
 (u v:Fin 6↪Fin n)(hD:∀ i j:Fin 6,tcMask 1184 i j=true↔Q.Adj (u i) (u j))
 (s:Fin 3↪Fin 6)(i j:Fin 15)(had:Q.Adj (d12b u v (p3Inc s i)) (d12b u v (p3Inc s j))):
 m3Upper3 (fun k=>d12tag Q u (v (s k))) i j=true:=by
 classical
 have H (i j:Fin 15)(hle:i.val≤j.val)
     (had:Q.Adj (d12b u v (p3Inc s i)) (d12b u v (p3Inc s j))):
     m3Upper3 (fun k=>d12tag Q u (v (s k))) i j=true:=by
   by_cases hi:i.val<12 <;> by_cases hj:j.val<12
   · unfold m3Upper3
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_pos hj]
     apply (hD _ _).mpr
     simpa [p3Inc,d12b,hi,hj] using had
   · unfold m3Upper3
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_neg hj]
     have ha:Q.Adj (v (s ⟨j.val-12,by omega⟩)) (u ⟨i.val/2,by omega⟩):=by
       simpa [p3Inc,d12b,hi,hj] using had.symm
     exact (d12tag_bit Q u _ _).trans (decide_eq_true ha)
   · omega
   · have hne:i≠j:=fun h=>by subst j;exact Q.irrefl had
     have hlt:i.val<j.val:=by have H:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hb:Q.Adj (v (s ⟨i.val-12,by omega⟩)) (v (s ⟨j.val-12,by omega⟩)):=by
       simpa [p3Inc,d12b,hi,hj] using had
     unfold m3Upper3
     simp [min_eq_left hle,max_eq_right hle,hi,hlt,cpIntersectNoEdge Q ht u _ _ hb]
 rcases le_total i.val j.val with h|h
 · exact H i j h had
 · rw [m3Upper3Sym]
   exact H j i h had.symm

def m3Witness : List (Nat×Fin 6×Fin 6):=[(3,0,2),(5,0,1),(6,0,1),(9,0,1),(10,0,1),(17,0,1),(20,0,2),(24,0,3),(34,0,1),(36,0,2),(40,0,3),(48,0,4)]

def m3W (a:Nat):Fin 6×Fin 6:=((m3Witness.find? fun r=>r.1==a).getD (0,0,0)).2

def m3LowTable : List (Nat×Nat):=[(0,21071652312),(1,242440010712),(2,197955512388),(4,153682987698),(8,109409316018),(16,65134497348),(32,21071652312)]

def m3PairTable : List (Nat×Nat×Nat):=[(3,5,154498477392),(3,7,154498477392),(3,21,243072492800),(5,3,154497977984),(5,7,154498477392),(5,11,242862812754),(6,3,154819596736),(6,7,154819596736),(6,11,198590288064),(9,3,110224306304),(9,7,242651985718),(9,11,110224805712),(10,3,110545925056),(10,7,198379461028),(10,11,110545925056),(17,3,242440011692),(17,7,242440011692),(17,11,242438864702),(20,5,66256118656),(20,7,153894962312),(20,21,66256118656),(24,9,66239983936),(24,11,109621290632),(24,25,66239983936),(34,3,197955512976),(34,7,197955512976),(34,11,197954365986),(36,5,153682988286),(36,7,153682988286),(36,21,153679547316),(40,9,109409316606),(40,11,109409316606),(40,25,109405875636),(48,17,65134497936),(48,21,65134497936),(48,25,65133350946)]

def m3TripTable : List (Nat×Nat×Nat×Nat):=[(7,11,21,449868039392),(7,11,25,449526371012),(7,21,25,449183140234),(7,38,42,366828921454),(11,21,25,449170288236),(11,38,42,366816069456)]

def m3LowMap (a:Nat)(i:Fin 10):Fin 14:=cpMap ((m3LowTable.find? fun r=>r.1==a).getD (0,0)).2 i

def m3PairMap (a b:Nat)(i:Fin 10):Fin 14:=cpMap ((m3PairTable.find? fun r=>r.1==a && r.2.1==b).getD (0,0,0)).2.2 i

def m3TripMap (a b c:Nat)(i:Fin 10):Fin 15:=Fin.ofNat 15 (((m3TripTable.find? fun r=>r.1==a && r.2.1==b && r.2.2.1==c).getD (0,0,0,0)).2.2.2/15^i.val)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3WitnessNo : ∀ a∈m3Pair,(m3W a).1≠(m3W a).2 ∧
 tcMask 1184 (m3W a).1 (m3W a).2=false ∧ ∀ k:Fin 6,¬(tcMask 1184 (m3W a).1 k=true ∧ tcMask 1184 (m3W a).2 k=true):=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3LowCheck : ∀ a∈m3Low,∀ b∈m3Allowed,Function.Injective (m3LowMap a) ∧
 ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
 m3Upper2 a b (m3LowMap a i) (m3LowMap a j)=false:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3PairCheck : ∀ a∈m3Pair,∀ b∈m3Allowed,b.testBit (m3W a).1.val=true→b.testBit (m3W a).2.val=true→
 a≠b ∧ Function.Injective (m3PairMap a b) ∧
 ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
 m3Upper2 a b (m3PairMap a b i) (m3PairMap a b j)=false:=by decide

def m3TripPatterns:List (Nat×Nat×Nat):=[(7,11,21),(7,11,25),(7,21,25),(7,38,42),(11,21,25),(11,38,42)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3TripCheck : ∀ t∈m3TripPatterns,Function.Injective (m3TripMap t.1 t.2.1 t.2.2) ∧
 ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
 m3Upper3 ![t.1,t.2.1,t.2.2] (m3TripMap t.1 t.2.1 t.2.2 i) (m3TripMap t.1 t.2.1 t.2.2 j)=false:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3TripleComplement : ∀ a∈m3Triple,
 ((univ:Finset (Fin 6)).filter (fun i=>a.testBit i.val=false)).card=3 ∧
 (∀ i j:Fin 6,a.testBit i.val=false→a.testBit j.val=false→tcMask 1184 i j=false) ∧
 ∃ i:Fin 6,a.testBit i.val=true:=by decide

def m3TagIndex : Fin 8→Nat:=![7,11,21,25,38,42,52,56]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3TagIndexInj : Function.Injective m3TagIndex:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3TagIndexCover : ∀ a∈m3Triple,∃ i:Fin 8,m3TagIndex i=a:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3FindTrip : ∀ S:Finset (Fin 8),S.card=6→(0∈S∨1∈S)→
 ∃ i∈S,∃ j∈S,∃ k∈S,(m3TagIndex i,m3TagIndex j,m3TagIndex k)∈m3TripPatterns:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3TripDistinct : ∀ t∈m3TripPatterns,t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3Mandatory01 : ∀ a∈m3Triple,a.testBit 0=true→a.testBit 1=true→a=7∨a=11:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3CoreImpossible {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(f:Fin 18→Fin n)
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (hw:∀ i,1≤w i∧w i≤2)
 (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=w i)
 (ha:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤7)
 (hn:¬∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j))
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter fun i=>w i=2)
 (hV:univ.image v=univ.filter fun i=>w i=1)
 (hD:∀ i j:Fin 6,tcMask 1184 i j=true↔Q.Adj (u i) (u j)):False:=by
 classical
 have hUw (i:Fin 6):w (u i)=2:=by
   have H:u i∈univ.filter (fun i=>w i=2):=hU ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
   exact (mem_filter.mp H).2
 have hVw (i:Fin 6):w (v i)=1:=by
   have H:v i∈univ.filter (fun i=>w i=1):=hV ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
   exact (mem_filter.mp H).2
 let tag (i:Fin 6):Nat:=d12tag Q u (v i)
 have hTag (i:Fin 6):tag i∈m3Allowed:=m3TagAllowed Q hm.1 u hD (v i)
 have hbit (i j:Fin 6):(tag i).testBit j.val=decide (Q.Adj (v i) (u j)):=d12tag_bit Q u (v i) j
 have hmap2 (a b:Fin 6)(hne:a≠b)(g:Fin 10→Fin 14)(hgi:Function.Injective g)
   (hg:∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→m3Upper2 (tag a) (tag b) (g i) (g j)=false):False:=by
   apply hn
   let e:Fin 10↪Fin 14:=⟨g,hgi⟩
   apply firstD12lift Q f w hw hf u v hU hV (e.trans ⟨cpInc a b,cpInc_inj a b hne⟩)
   intro i j hij hb had
   have H:=m3Upper2Sound Q hm.1 u v hD a b (e i) (e j) had
   exact Bool.noConfusion (H.symm.trans (hg i j hij hb))
 have hTriple (i:Fin 6):tag i∈m3Triple:=by
   rcases m3Partition (tag i) (hTag i) with hl|hp|ht
   · obtain ⟨j,hj⟩:=exists_ne i
     obtain ⟨hgi,hg⟩:=m3LowCheck (tag i) hl (tag j) (hTag j)
     exact (hmap2 i j hj.symm _ hgi hg).elim
   · obtain ⟨hne,hn,hnc⟩:=m3WitnessNo (tag i) hp
     obtain ⟨j,h1,h2⟩:=doubleMustSingleton Q w hm hw u v hU hV 1184 hD (m3W (tag i)).1 (m3W (tag i)).2 hne hn hnc
     obtain ⟨hne',hgi,hg⟩:=m3PairCheck (tag i) hp (tag j) (hTag j) h1 h2
     exact (hmap2 i j (fun h=>hne' (congrArg tag h)) _ hgi hg).elim
   · exact ht
 have hInj:Function.Injective tag:=by
   intro a b he
   by_contra hne
   obtain ⟨hcard,hind,k,hk⟩:=m3TripleComplement (tag a) (hTriple a)
   let I:Finset (Fin 6):=univ.filter fun i=>(tag a).testBit i.val=false
   let T:Finset (Fin n):=I.map u
   have hT:T.card=3:=by simpa [T,I] using hcard
   have hwT (x:Fin n)(hx:x∈T):w x=2:=by
     obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
     exact hUw i
   have hTI:Q.IsIndepSet (T:Set (Fin n)):=by
     intro x hx y hy hne had
     obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
     obtain ⟨j,hj,rfl⟩:=mem_map.mp hy
     exact Bool.noConfusion ((hind i j (mem_filter.mp hi).2 (mem_filter.mp hj).2).symm.trans ((hD i j).mpr had))
   have hNo (x:Fin 6)(hx:tag x=tag a)(z:Fin n)(hz:z∈T):¬Q.Adj (v x) z:=by
     obtain ⟨i,hi,rfl⟩:=mem_map.mp hz
     intro had
     have H:=(hbit x i).trans (decide_eq_true had)
     rw [hx,(mem_filter.mp hi).2] at H
     contradiction
   have h1:Q.Adj (v a) (u k):=of_decide_eq_true ((hbit a k).symm.trans hk)
   have h2:Q.Adj (v b) (u k):=of_decide_eq_true ((hbit b k).symm.trans (he ▸ hk))
   have hnab:¬Q.Adj (v a) (v b):=Q.isIndepSet_neighborSet_of_triangleFree hm.1 _ h1.symm h2.symm (v.injective.ne hne)
   exact cpWeightedTripleTwo Q w ha T hT hTI hwT _ _ (hVw _) (hVw _) (v.injective.ne hne) hnab (hNo a rfl) (hNo b he.symm)
 let G:Finset Nat:=univ.image tag
 have hGc:G.card=6:=by simp [G,card_image_of_injective _ hInj]
 let S:Finset (Fin 8):=univ.filter fun i=>m3TagIndex i∈G
 have hSG:S.image m3TagIndex=G:=by
   ext a
   simp only [S,mem_image,mem_filter,mem_univ,true_and]
   constructor
   · rintro ⟨i,hi,rfl⟩;exact hi
   · intro ha'
     obtain ⟨j,_,rfl⟩:=mem_image.mp ha'
     obtain ⟨i,hi⟩:=m3TagIndexCover (tag j) (hTriple j)
     exact ⟨i,by rw [hi];exact mem_image.mpr ⟨j,mem_univ _,rfl⟩,hi⟩
 have hSc:S.card=6:=by rw [←card_image_of_injective _ m3TagIndexInj,hSG,hGc]
 obtain ⟨j,hj0,hj1⟩:=doubleMustSingleton Q w hm hw u v hU hV 1184 hD 0 1 (by decide) (by decide) (by decide)
 have h7or11:tag j=7∨tag j=11:=m3Mandatory01 _ (hTriple j) hj0 hj1
 have hS0:0∈S∨1∈S:=by
   rcases h7or11 with h|h
   · left;apply mem_filter.mpr;refine ⟨mem_univ _,mem_image.mpr ⟨j,mem_univ _,?_⟩⟩
     exact h
   · right;apply mem_filter.mpr;refine ⟨mem_univ _,mem_image.mpr ⟨j,mem_univ _,?_⟩⟩
     exact h
 obtain ⟨i,hi,j,hj,k,hk,hp⟩:=m3FindTrip S hSc hS0
 obtain ⟨a,_,hA⟩:=mem_image.mp (mem_filter.mp hi).2
 obtain ⟨b,_,hB⟩:=mem_image.mp (mem_filter.mp hj).2
 obtain ⟨c,_,hC⟩:=mem_image.mp (mem_filter.mp hk).2
 obtain ⟨hab,hac,hbc⟩:=m3TripDistinct _ hp
 have hab':a≠b:=fun he=>hab (hA.symm.trans ((congrArg tag he).trans hB))
 have hac':a≠c:=fun he=>hac (hA.symm.trans ((congrArg tag he).trans hC))
 have hbc':b≠c:=fun he=>hbc (hB.symm.trans ((congrArg tag he).trans hC))
 let s:Fin 3↪Fin 6:=⟨![a,b,c],by intro i j h;fin_cases i <;> fin_cases j <;> simp_all⟩
 have htag:(fun k=>d12tag Q u (v (s k)))=(![m3TagIndex i,m3TagIndex j,m3TagIndex k]:Fin 3→Nat):=by
   funext z;fin_cases z <;> first | exact hA | exact hB | exact hC
 obtain ⟨hgi,hg⟩:=m3TripCheck _ hp
 let e:Fin 10↪Fin 15:=⟨m3TripMap (m3TagIndex i) (m3TagIndex j) (m3TagIndex k),hgi⟩
 apply hn
 apply firstD12lift Q f w hw hf u v hU hV (e.trans ⟨p3Inc s,p3IncInj s⟩)
 intro p q hpq hbit had
 have H:=m3Upper3Sound Q hm.1 u v hD s (e p) (e q) had
 rw [htag] at H
 exact Bool.noConfusion (H.symm.trans (hg p q hpq hbit))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem doubleTripleMissCap {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(ht:Q.CliqueFree 3)
 (ha:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤7)
 (T C:Finset (Fin n))(hT:T.card=3)(hi:Q.IsIndepSet (T:Set (Fin n)))
 (hw:∀ i∈T,w i=2)(hCw:∀ i∈C,w i=1):
 (C.filter fun x=>∀ z∈T,¬Q.Adj x z).card≤2:=by
 classical
 let A:=C.filter fun x=>∀ z∈T,¬Q.Adj x z
 by_contra! h
 change 2<A.card at h
 obtain ⟨B,hBA,hB⟩:=exists_subset_card_eq (show 3≤A.card by omega)
 have hcl:Q.IsNClique 3 B:=by
   refine ⟨?_,hB⟩
   intro x hx y hy hne
   have hAx:=mem_filter.mp (hBA hx)
   have hAy:=mem_filter.mp (hBA hy)
   by_contra hn
   exact cpWeightedTripleTwo Q w ha T hT hi hw x y (hCw x hAx.1) (hCw y hAy.1) hne hn hAx.2 hAy.2
 exact ht B hcl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem doubleK33Impossible {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(ht:Q.CliqueFree 3)
 (ha:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤7)
 (T U C:Finset (Fin n))(hT:T.card=3)(hU:U.card=3)(hC:5≤C.card)
 (hTI:Q.IsIndepSet (T:Set (Fin n)))(hUI:Q.IsIndepSet (U:Set (Fin n)))
 (hTw:∀ i∈T,w i=2)(hUw:∀ i∈U,w i=2)(hCw:∀ i∈C,w i=1)
 (hB:∀ x∈T,∀ y∈U,Q.Adj x y):False:=by
 classical
 let A:=C.filter fun x=>∀ z∈T,¬Q.Adj x z
 let B:=C.filter fun x=>∀ z∈U,¬Q.Adj x z
 have hA:=doubleTripleMissCap Q w ht ha T C hT hTI hTw hCw
 have hB':=doubleTripleMissCap Q w ht ha U C hU hUI hUw hCw
 have hcov:C⊆A∪B:=by
   intro x hx
   apply mem_union.mpr
   by_cases h:∀ z∈T,¬Q.Adj x z
   · exact Or.inl (mem_filter.mpr ⟨hx,h⟩)
   · push_neg at h
     obtain ⟨z,hz,hxz⟩:=h
     apply Or.inr
     apply mem_filter.mpr
     refine ⟨hx,?_⟩
     intro y hy hxy
     have had:=hB z hz y hy
     exact Q.isIndepSet_neighborSet_of_triangleFree ht x hxz hxy had.ne had
 have H: C.card≤A.card+B.card:=(card_le_card hcov).trans (card_union_le _ _)
 change A.card≤2 at hA
 change B.card≤2 at hB'
 omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem fiveFiniteLocal : H2:=by
 classical
 intro Q hm hα m hM hD
 let w (i:Fin 12):Nat:=if i.val<6 then 2 else 1
 let b (x:Fin 18):Fin 12:=⟨if x.val<12 then x.val/2 else x.val-6,by split <;> omega⟩
 let u:Fin 6↪Fin 12:=⟨fun i=>⟨i.val,by omega⟩,fun i j h=>Fin.ext (congrArg (fun x:Fin 12=>x.val) h)⟩
 let v:Fin 6↪Fin 12:=⟨fun i=>⟨6+i.val,by omega⟩,fun i j h=>Fin.ext (by have H:=congrArg Fin.val h;change 6+i.val=6+j.val at H;omega)⟩
 have hw:∀ i,1≤w i∧w i≤2:=by dsimp [w];decide
 have hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card=w i:=by
   exact fixedBlowCard
 have hU:univ.image u=univ.filter fun i=>w i=2:=by dsimp [u,w];decide
 have hV:univ.image v=univ.filter fun i=>w i=1:=by dsimp [v,w];decide
 have hD' (i j:Fin 6):tcMask m i j=true↔Q.Adj (u i) (u j):=by
   change tcMask m i j=true↔Q.Adj ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
   rw [hD i j]
   unfold tcMask
   simp only [Bool.and_eq_true,decide_eq_true_eq]
   have H:min i.val j.val < max i.val j.val↔i≠j:=by
     constructor
     · intro h he;subst j;simp at h
     · intro h
       have he:i.val≠j.val:=fun h'=>h (Fin.ext h')
       omega
   rw [H]
 have ha:(∀ A:Finset (Fin 12),Q.IsIndepSet (A:Set (Fin 12))→(∑ i∈A,w i)≤7):=hα
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hM
 rcases hM with rfl|rfl|rfl|rfl|rfl
 · by_contra h
   exact m3CoreImpossible Q w b hm hw hf ha h u v hU hV hD'
 · exact pathCoreEmbedding Q w b hm hw hf u v hU hV hD'
 · by_contra h
   exact cpCoreImpossible Q w b hm hw hf ha h u v hU hV hD'
 · exact pathPairCoreEmbedding Q w b hm hw hf u v hU hV hD'
 · exfalso
   let T:Finset (Fin 12):={u 0,u 1,u 2}
   let U:Finset (Fin 12):={u 3,u 4,u 5}
   let C:Finset (Fin 12):=univ.image v
   have hT:T.card=3:=by dsimp [T,u];decide
   have hU':U.card=3:=by dsimp [U,u];decide
   have hC:5≤C.card:=by dsimp [C,v];decide
   have hTI:Q.IsIndepSet (T:Set (Fin 12)):=by
     intro x hx y hy hne had
     simp only [T,mem_coe,mem_insert,mem_singleton] at hx hy
     rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
     all_goals exact Bool.noConfusion ((hD' _ _).mpr had)
   have hUI:Q.IsIndepSet (U:Set (Fin 12)):=by
     intro x hx y hy hne had
     simp only [U,mem_coe,mem_insert,mem_singleton] at hx hy
     rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
     all_goals exact Bool.noConfusion ((hD' _ _).mpr had)
   have hTw (i:Fin 12)(hi:i∈T):w i=2:=by
     simp only [T,mem_insert,mem_singleton] at hi
     rcases hi with rfl|rfl|rfl <;> decide
   have hUw (i:Fin 12)(hi:i∈U):w i=2:=by
     simp only [U,mem_insert,mem_singleton] at hi
     rcases hi with rfl|rfl|rfl <;> decide
   have hCw (i:Fin 12)(hi:i∈C):w i=1:=by
     have hh:i∈univ.filter (fun i=>w i=1):=hV ▸ hi
     exact (mem_filter.mp hh).2
   have hB:∀ x∈T,∀ y∈U,Q.Adj x y:=by
     intro x hx y hy
     simp only [T,U,mem_insert,mem_singleton] at hx hy
     rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
     all_goals apply (hD' _ _).mp;decide
   exact doubleK33Impossible Q w hm.1 ha T U C hT hU' hC hTI hUI hTw hUw hCw hB
end E18SparseEight

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := E18SparseEight.fiveFiniteLocal
