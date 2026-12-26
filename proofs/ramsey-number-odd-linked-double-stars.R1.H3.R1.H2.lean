import OMAReductions.R_ramsey_number_odd_linked_double_stars_R1_H3_R1
import Mathlib
namespace OMA.P_ramsey_number_odd_linked_double_stars_R1_H3_R1_H2
open SimpleGraph
open scoped Classical
open Finset (univ biUnion_subset eq_univ_of_card sum_comm card_filter sum_insert filter_union)
open Finset renaming mem_of_mem_erase→ fE,mem_toList→ mTL,mem_filter→ mF,mem_sdiff→ mS,mem_erase→ mE,mem_image→ mI,mem_union_left→ q3,mem_union_right→ q5,mem_union→ mU,mem_inter→ ks,mem_insert_self→ kl,mem_insert_of_mem→ q2,mem_insert→ kd,mem_singleton→ w0,mem_univ→ mUv,card_image_of_injective→ w6,card_image_of_injOn→ cIO,card_sdiff_of_subset→ ky,card_erase_of_mem→ cEr,card_union_of_disjoint→ k6,card_insert_of_notMem→ kw,card_le_card→ kk,card_union_le→ cUL,card_pos→ kf,one_lt_card→ oLC,le_card_sdiff→ lSd,exists_subset_card_eq→ kv,disjoint_left→ dL,filter_subset→ ki,subset_univ→ ug,nodup_toList→ km,inter_subset_left→ iSL,eq_of_subset_of_card_le→ eSC,card_univ→ uj,length_toList→ q4,mem_biUnion→ mBU,card_biUnion→ cBU,filter_subset_filter→ fSF,card_image_le→ cIL,card_union_add_card_inter→ y5,card_le_univ→ cLU,card_singleton→ cSg,notMem_erase→ nME,union_subset→ w8,erase_subset→ eSb,union_sdiff_of_subset→ uSd,add_sum_erase→ aSE,sum_le_sum→ sLS,mem_Icc→ mIc,sdiff_subset→ sdSb,empty_subset→ emSb,subset_union_left→ sbUL,union_comm→ uCm,inter_comm→ iCm,card_eq_zero→ cEZ,erase_eq_of_notMem→ u3,insert_subset→ iSb,card_insert_le→ ue,Subset.antisymm→ um,singleton_subset_iff→ uz
open List (mem_flatMap idxOf_lt_length_iff getElem_idxOf length_eq_one_iff)
open List renaming mem_of_mem_take→ kz,mem_of_mem_drop→ kx,mem_toFinset→ q8,getElem_append_left→ q7,getElem_append_right→ kn,getElem_cons_succ→ ud,getElem_cons_zero→ gCZ,getElem_reverse→ k3,getElem_take→ q9,getElem_drop→ ko,getElem_ofFn→ ul,getElem_mem→ gM,getElem_of_mem→ k0,nodup_iff_injective_getElem→ nInj,toFinset_card_of_nodup→ uk,length_append→ kt,length_drop→ ke,length_take→ kg,length_reverse→ y9,length_ofFn→ lFn,getLast_eq_getElem→ kq,head_eq_getElem→ ku,mem_append→ y6,mem_reverse→ w9,mem_ofFn→ mFn,length_pos_of_ne_nil→ lPN,nodup_append→ k9,nodup_cons→ k7,nodup_singleton→ nSg,take_append_drop→ tAD,eq_nil_of_length_eq_zero→ eNL,length_cons→ k8,flatMap_cons→ fMC,length_map→ lMp,getElem_map→ gMp,mem_cons→ y3,length_nil→ y7,mem_of_mem_tail→ up,exists_cons_of_ne_nil→ eCN,drop_sublist→ dSb,take_sublist→ tSb,nodup_reverse→ nRv,nodup_ofFn→ nOF,not_mem_nil→ nMN,getLast_append_of_ne_nil→ ui,head_append_of_ne_nil→ hAp,mem_singleton→ mLSg,nodup_nil→ nNL,getLast_cons→ uh,getLast_singleton→ gLS
open Fintype renaming card_fin→ uf,card→ fCd
open SimpleGraph renaming compl_adj→ cpAd
open Nat renaming min_eq_left→ mEqL,add_le_add_right→ aLAR,mul_le_mul_right→ mLMR,sub_le_sub_right→ sLSR,add_zero→ uv,mod_mod→ mMd,mod_mod_of_dvd→ uu
abbrev fM {α} {s:Finset α} {p:α→ Prop} {dp:DecidablePred p} {a} (h:a∈@Finset.filter α p dp s):=mF.mp h
abbrev sM {α} [DecidableEq α] {s t:Finset α} {a} (h:a∈s\t):=mS.mp h
abbrev eM {α} [DecidableEq α] {s:Finset α} {a b} (h:a∈s.erase b):=mE.mp h
abbrev tM {α} [DecidableEq α] {s:Finset α} {a} (h:a∈s.toList):=mTL.mp h
abbrev tP {α} [DecidableEq α] {l:List α} {a} (h:a∈l):=q8.mpr h
abbrev nI {α} {l:List α} (h:l.Nodup):=nInj.mp h
abbrev nIF {α} {l:List α} (h:l.Nodup) {n} {a b:Fin n} (ha:a.val<l.length) (hb:b.val<l.length) (he:l[a.val]'ha=l[b.val]'hb):a=b:=Fin.ext (congrArg (Fin.val (n:=l.length)) ((nI h) (a₁:=⟨a.val,ha⟩) (a₂:=⟨b.val,hb⟩) he))
abbrev q6 {n} {a b : Fin n} (h : a=b):=congrArg Fin.val h
abbrev qz:=@Nat.mod_eq_of_lt
abbrev kj:=@Nat.add_mod_right
abbrev ut:=@Nat.div_add_mod
abbrev nAM:=@Nat.add_mul_mod_self_left
abbrev kh:=@Nat.mod_self
abbrev nLt:=@Nat.mod_lt
abbrev uw:=@Nat.mod_eq_sub_mod
abbrev nMM:=@Nat.mod_add_mod
abbrev uo:=@Nat.add_mod
abbrev un:=@mMd
abbrev aS {V} {G:SimpleGraph V} {u v:V} (h:G.Adj u v):=h.symm
abbrev sG (V:Type*):=SimpleGraph V
abbrev ux {V:Type*} (H:sG V):Hᶜᶜ=H:=compl_compl H
abbrev fI {α β:Sort*} (f:α→β):=Function.Injective f
abbrev w5 {α:Type*} {a b:α} (h:some a=some b):=Option.some.inj h
def IP {V:Type*} (G:sG V) (l:List V):Prop:=
 l.Nodup∧∀ (i:ℕ) (hi:i+1< l.length),G.Adj l[i] l[i+1]
def IC {V:Type*} (G:sG V) (l:List V):Prop:=
 3≤ l.length∧l.Nodup∧∀ (i:ℕ) (hi:i< l.length),G.Adj l[i] (l[(i+1)%l.length]'(nLt _ (by omega)))
lemma iPNl {V:Type*} {G:sG V}:IP G []:=
 ⟨nNL,fun _ h=>by simp at h⟩
lemma iPS {V:Type*} {G:sG V} (x:V):IP G [x]:=
 ⟨nSg x,fun _ h=>by simp at h⟩
lemma kp {V:Type*} {G:sG V} {l:List V}
  (hc:IC G l) {k:ℕ} (hk:k≤ l.length):IP G (l.take k):=by
 refine ⟨hc.2.1.sublist (tSb k l),fun i hi=>?_⟩
 have d:(l.take k).length=k:=by simp [kg,mEqL hk]
 have e:i+1< l.length:=by omega
 have f:=hc.2.2 i (by omega)
 simp [qz e] at f;simpa [q9] using f
lemma iPR {V:Type*} {G:sG V} {l:List V}
  (hp:IP G l):IP G l.reverse:=by
 refine ⟨nRv.mpr hp.1,fun i hi=>?_⟩
 rw [y9] at hi;rw [k3,k3];have hlt:l.length-1-(i+1)+1< l.length:=by omega
 have h:=hp.2 (l.length-1-(i+1)) hlt
 have d:l[l.length-1-(i+1)+1]'hlt=l[l.length-1-i]:=by congr 1;omega
 rw [d] at h;exact aS h
lemma y4 {V:Type*} {G:sG V} {l:List V}
  (hp:IP G l) (k:ℕ):IP G (l.drop k):=by
 refine ⟨hp.1.sublist (dSb k l),fun i hi=>?_⟩
 rw [ke] at hi;rw [ko,ko];simpa [Nat.add_assoc] using hp.2 (k+i) (by omega)
lemma uq {V:Type*} {G:sG V} {l:List V}
  (hp:IP G l) (k:ℕ):IP G (l.take k):=by
 refine ⟨hp.1.sublist (tSb k l),fun i hi=>?_⟩
 rw [kg] at hi;rw [q9,q9];exact hp.2 i (by omega)
lemma w3 {V:Type*} {G:sG V} {l₁ l₂:List V}
  (h₁:IP G l₁) (h₂:IP G l₂)
  (d:∀ x∈l₁,x∉l₂)
  (e:∀ (hne₁:l₁≠[]) (hne₂:l₂≠[]),G.Adj (l₁.getLast hne₁) (l₂.head hne₂)):
  IP G (l₁++l₂):=by
 refine ⟨k9.mpr ⟨h₁.1,h₂.1,fun a ha b hb he=>d a ha (he▸hb)⟩,fun i hi=>?_⟩
 rw [kt] at hi;by_cases hlt:i+1< l₁.length
 · rw [q7 (by omega),q7 hlt]
   exact h₁.2 i hlt
 · by_cases heq:i+1=l₁.length
   · have zaa:i< l₁.length:=by omega
     have hne₁:l₁≠[]:=by intro h;simp [h] at zaa
     have hne₂:l₂≠[]:=by intro h;simp [h] at hi;omega
     rw [q7 zaa,kn (by omega)]
     have f:l₁[i]'zaa=l₁.getLast hne₁:=by rw [kq];congr 1;omega
     have g:l₂[i+1-l₁.length]=l₂.head hne₂:=by rw [ku];congr 1;omega
     rw [f,g];exact e hne₁ hne₂
   · rw [kn (by omega),kn (by omega)]
     simpa [show i+1-l₁.length=i-l₁.length+1 by omega] using h₂.2 (i-l₁.length) (by omega)
lemma k2 {V:Type*} {G:sG V} {x:V} {l:List V}
  (hp:IP G l) (d:x∉l)
  (e:∀ (f:l≠[]),G.Adj x (l.head f)):IP G (x::l):=by
 simpa using w3 (iPS x) hp
  (fun a ha=>by simp at ha;subst ha;exact d)
  (fun _ f=>by simpa using e f)
lemma iPN {V:Type*} {G:sG V} {l:List V} {x:V}
  (hp:IP G l) (d:x∉l)
  (e:∀ (f:l≠[]),G.Adj (l.getLast f) x):IP G (l++[x]):=
 w3 hp (iPS x)
  (fun a ha hb=>by simp at hb;subst hb;exact d ha)
  (fun f _=>by simpa using e f)
lemma iPF {V:Type*} {G:sG V} {k:ℕ} (f:Fin k→V)
  (hinj:fI f)
  (hadj:∀ (i:ℕ) (hi:i+1< k),G.Adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩)):
  IP G (List.ofFn f):=
 ⟨nOF.mpr hinj,fun i hi=>by
  simp [lFn] at hi;simp [ul];exact hadj i hi⟩
lemma iCF {V:Type*} {G:sG V} {k:ℕ} (hk:3≤ k) (f:Fin k→V)
  (hinj:fI f)
  (hadj:∀ (i:ℕ) (hi:i< k),G.Adj (f ⟨i,hi⟩) (f ⟨(i+1)%k,nLt _ (by omega)⟩)):
  IC G (List.ofFn f):=
 ⟨by simp [hk],nOF.mpr hinj,fun i hi=>by
  simp [lFn] at hi;simp [lFn,ul];exact hadj i hi⟩
lemma w4 {V:Type*} {G:sG V} {l:List V}
  (hp:IP G l) (d:3≤ l.length)
  (e:G.Adj (l[l.length-1]) (l[0])):IC G l:=by
 refine ⟨d,hp.1,fun i hi=>?_⟩
 by_cases hlt:i+1< l.length
 · simpa [qz hlt] using hp.2 i hlt
 · have f:i=l.length-1:=by omega
   have g:(i+1)%l.length=0:=by rw [show i+1=l.length by omega,kh]
   rw [show l[i]=l[l.length-1] by congr 1,
     show l[(i+1)%l.length]'(nLt _ (by omega))=l[0] by congr 1]
   exact e
lemma kc {V:Type*} {l:List V} (r i:ℕ)
  (d:0< l.length) (hi:i< l.length):
  (l.drop (r%l.length)++l.take (r%l.length))[i]'(by
   simp [kt,ke,kg];omega)=
  l[(r+i)%l.length]'(nLt _ d):=by
 set k:=r%l.length
 have e:k< l.length:=nLt r d
 have f:∀ h:¬ k+i< l.length,(k+i)%l.length=k+i-l.length:=fun h=>by
  rw [uw (by omega),qz (by omega)]
 have g:(r+i)%l.length=(k+i)%l.length:=by simp [k,uo]
 have j:l[(r+i)%l.length]'(nLt _ d)=l[(k+i)%l.length]'(nLt _ d):=by congr 1
 rw [j];by_cases h:k+i< l.length
 · have h1:l[(k+i)%l.length]'(nLt _ d)=l[k+i]'h:=by congr 1;exact qz h
   rw [h1,q7 (by simp [ke];omega),ko]
 · have m:=f h
   have h1:l[(k+i)%l.length]'(nLt _ d)=l[k+i-l.length]:=by congr 1
   rw [h1,kn (by simp [ke];omega),q9];congr 1;simp [ke];omega
lemma uc {V:Type*} {G:sG V} {l:List V}
  (hc:IC G l) (r:ℕ):IC G (l.drop (r%l.length)++l.take (r%l.length)):=by
 set k:=r%l.length
 have d:0< l.length:=by have:=hc.1;omega
 have e:(l.drop k++l.take k).length=l.length:=by simp [kt,ke,kg];omega
 refine ⟨by rw [e];exact hc.1,?_,fun i hi=>?_⟩
 · have f:(l.take k++l.drop k).Nodup:=by simpa [tAD] using hc.2.1
   rw [k9] at f ⊢;exact ⟨f.2.1,f.1,fun a ha b hb=>(f.2.2 b hb a ha).symm⟩
 · have g:i< l.length:=by omega
   have h1:=kc (l:=l) r i d g
   have h2:(l.drop k++l.take k)[(i+1)%(l.drop k++l.take k).length]'(nLt _ (by omega))=
     l[(r+(i+1)%l.length)%l.length]'(nLt _ d):=by
    have j:(i+1)%(l.drop k++l.take k).length=(i+1)%l.length:=by rw [e]
    have ha:(l.drop k++l.take k)[(i+1)%(l.drop k++l.take k).length]'(nLt _ (by omega))=
      (l.drop k++l.take k)[(i+1)%l.length]'(by rw [e];exact nLt _ d):=by congr 1
    rw [ha];exact kc (l:=l) r ((i+1)%l.length) d (nLt _ d)
   rw [h1,h2];have m:(r+(i+1)%l.length)%l.length=((r+i)%l.length+1)%l.length:=by
    rw [Nat.add_mod_mod,nMM,Nat.add_assoc]
   rw [show l[(r+(i+1)%l.length)%l.length]'(nLt _ d)=l[((r+i)%l.length+1)%l.length]'(nLt _ d) by congr 1]
   exact hc.2.2 ((r+i)%l.length) (nLt _ d)
lemma kr {V:Type*} {l:List V} (r:ℕ) (x:V):
  x∈l.drop (r%l.length)++l.take (r%l.length)↔x∈l:=by
 rw [y6,or_comm,← y6,tAD]
lemma iCRv {V:Type*} {G:sG V} {l:List V}
  (hc:IC G l):IC G l.reverse:=by
 have d:0< l.length:=by have:=hc.1;omega
 refine ⟨by simpa using hc.1,nRv.mpr hc.2.1,fun i hi=>?_⟩
 rw [y9] at hi;rw [k3,k3];by_cases hLt:i+1< l.length
 · have e:(i+1)%l.reverse.length=i+1:=by rw [y9];exact qz hLt
   have h:=hc.2.2 (l.length-2-i) (by omega)
   rw [show l[l.length-1-i]=l[l.length-2-i+1] by congr 1;omega,
     show l[l.length-1-(i+1)%l.reverse.length]=l[l.length-2-i] by congr 1;rw [e];omega]
   have h2:l[(l.length-2-i+1)%l.length]'(nLt _ d)=l[l.length-2-i+1]:=by congr 1;exact qz (by omega)
   rw [h2] at h;exact aS h
 · have f:i=l.length-1:=by omega
   have g:(i+1)%l.reverse.length=0:=by rw [y9,show i+1=l.length by omega,kh]
   have h:=hc.2.2 (l.length-1) (by omega)
   have h2:l[(l.length-1+1)%l.length]'(nLt _ d)=l[0]:=by congr 1;rw [show l.length-1+1=l.length by omega,kh]
   rw [h2] at h;rw [show l[l.length-1-i]=l[0] by congr 1;omega,
     show l[l.length-1-(i+1)%l.reverse.length]=l[l.length-1] by congr 1;rw [g];omega]
   exact aS h
lemma cIA {V:Type*} {G:sG V} {C M:List V}
  (hC:IC G C) (hM:IP G M) (e:M≠[])
  {a b:ℕ} (ha:a<C.length) (hb:b<C.length) (f:a≠b)
  (g:∀ z∈M,z∉C)
  (h1:G.Adj (C[b]'hb) (M.head e)) (h2:G.Adj (M.getLast e) (C[a]'ha)):
  let d:=(b+C.length-a)%C.length
  ∃ C':List V,IC G C'∧C'.length=d+1+M.length:=by
 intro d
 have j:0<C.length:=by have:=hC.1;omega
 have k:d<C.length:=nLt _ j
 let Cr:=C.drop (a%C.length)++C.take (a%C.length);have m:IC G Cr:=uc hC a
 have o:Cr.length=C.length:=by dsimp [Cr];simp [kt,ke,kg];omega
 let q:=Cr.take (d+1);have r:q.length=d+1:=by simp [q,kg];omega
 have u:∀ i (hi:i< d+1),q[i]=C[(a+i)%C.length]'(nLt _ j):=fun i hi=>by
  dsimp [q,Cr];rw [q9,kc _ _ j (by omega)]
 have h0:q[0]=C[a]'ha:=by simpa [qz ha] using u 0 (by omega)
 have hl:q[d]=C[b]'hb:=by
  rw [u d (by omega)];congr 1
  by_cases hle:a≤ b
  · have:d=b-a:=by dsimp [d];rw [show b+C.length-a=(b-a)+C.length by omega,kj,qz (by omega)]
    rw [this,show a+(b-a)=b by omega,qz hb]
  · have:d=b+C.length-a:=by dsimp [d];exact qz (by omega)
    rw [this,show a+(b+C.length-a)=b+C.length by omega,kj,qz hb]
 have v:IP G (q++M):=w3 (kp m (by omega)) hM
  (fun z hz1 hz2=>g z hz2 ((kr a z).mp (kz hz1)))
  (fun _ _=>by rw [kq];simp [r,hl];exact h1)
 have w:(q++M).length=d+1+M.length:=by simp [r]
 have x:3≤(q++M).length:=by
  have:=lPN e
  have:1≤ d:=by
   by_contra hc;have y:d=0:=by omega
   by_cases hle:a≤ b
   · have:d=b-a:=by dsimp [d];rw [show b+C.length-a=(b-a)+C.length by omega,kj,qz (by omega)]
     omega
   · have:d=b+C.length-a:=by dsimp [d];exact qz (by omega)
     omega
  omega
 refine ⟨q++M,w4 v x (by
  have:=lPN e
  rw [show (q++M)[(q++M).length-1]=M.getLast e by
     rw [kq,kn (by rw [r,w];omega)];congr 1;rw [r,w];omega,
    q7 (by omega),h0];exact h2),w⟩
lemma cCA {V:Type*} {G:sG V} {C M:List V}
  (hC:IC G C) (hM:IP G M)
  {a b:ℕ} (ha:a< b) (hb:b<C.length) {x:V}
  (d:x∉C) (e:x∉M) (f:∀ z∈M,z∉C)
  (g:G.Adj x (C[a])) (k:G.Adj x (C[b]))
  (m:∀ (o:M=[]),G.Adj (C[(b+1)%C.length]'(nLt _ (by have:=hC.1;omega))) (C[a+1]))
  (q:∀ (r:M≠[]),G.Adj (C[(b+1)%C.length]'(nLt _ (by have:=hC.1;omega))) (M.head r))
  (u:∀ (r:M≠[]),G.Adj (M.getLast r) (C[a+1])):
  ∃ C':List V,IC G C'∧C'.length=C.length+1+M.length:=by
 set L:=C.length;have v:0<L:=by have:=hC.1;omega
 have w:=nI hC.2.1;let y:=(C.take (a+1)).reverse++(C.drop (b+1)).reverse
 let za:=(C.drop (a+1)).take (b-a);have zb:y.length=L-(b-a):=by simp [y,kg,ke];omega
 have zc:za.length=b-a:=by simp [za,kg,ke];omega
 have zd:∀ z,z∈y∨z∈za→ z∈C:=fun z hz=>by
  simp [y,za,y6,w9] at hz;rcases hz with (h|h)|h<;>[exact kz h;exact kx h;exact kx (kz h)]
 have ze:IP G y:=w3
  (iPR (uq (by simpa using kp hC le_rfl) _))
  (iPR (y4 (by simpa using kp hC le_rfl) _))
  (fun z h1 h2=>by
   obtain ⟨i,hi,rfl⟩:=k0 (w9.mp h1)
   obtain ⟨j,hj,he⟩:=k0 (w9.mp h2)
   simp [kg] at hi;simp [ke] at hj;rw [q9,ko] at he;have:=q6 (w (a₁:=⟨b+1+j,by omega⟩) (a₂:=⟨i,by omega⟩) he);dsimp at this;omega)
  (fun h1 h2=>by
   have zf:(C.take (a+1)).reverse.getLast h1=C[0]:=by
    rw [kq,k3];simp [kg,q9]
   have zg:(C.drop (b+1)).reverse.head h2=C[L-1]:=by
    have zh:b+1<L:=by by_contra hc;simp [List.drop_eq_nil_of_le (by omega:C.length≤ b+1)] at h2
    rw [ku,k3];simp [ke,ko];congr 1;omega
   rw [zf,zg];have:=hC.2.2 (L-1) (by omega)
   have zi:C[(L-1+1)%C.length]'(nLt _ v)=C[0]:=by
    congr 1;change (L-1+1)%L=0;rw [show L-1+1=L by omega,kh]
   rw [zi] at this;exact aS this)
 have zj:IP G za:=uq (y4 (by simpa using kp hC le_rfl) _) _
 have zk:∀ z∈y,z∉za:=fun z h1 h2=>by
  obtain ⟨j,hj,rfl⟩:=k0 h2;simp [za,kg,ke] at hj;rw [q9,ko] at *
  simp [y,y6,w9] at h1;rcases h1 with h'|h'
  · obtain ⟨i,hi,he⟩:=k0 h';simp [kg] at hi;rw [q9] at he
    have:=q6 (w (a₁:=⟨i,by omega⟩) (a₂:=⟨a+1+j,by omega⟩) he);dsimp at this;omega
  · obtain ⟨i,hi,he⟩:=k0 h';simp [ke] at hi;rw [ko] at he
    have:=q6 (w (a₁:=⟨b+1+i,by omega⟩) (a₂:=⟨a+1+j,by omega⟩) he);dsimp at this;omega
 have zl:y[0]=C[a]:=by
  dsimp [y];rw [q7 (by simp [kg];omega),k3];simp [kg,q9];congr 1;omega
 have zm:y[y.length-1]=C[(b+1)%L]'(nLt _ v):=by
  by_cases zh:b+1=L
  · have zn:(C.drop (b+1)).reverse=[]:=by simp [List.drop_eq_nil_of_le (by omega:L≤ b+1)]
    dsimp [y];rw [q7 (by simp [kg,zn];omega),k3]
    simp [kg,q9,zh];congr 1;omega
  · dsimp [y];rw [kn (by simp [kg,ke];omega),k3]
    simp [kg,ke,ko,qz (by omega:b+1<L)];congr 1;omega
 have zo:za[0]=C[a+1]:=by simp [za,q9,ko]
 have zp:za[za.length-1]=C[b]:=by
  simp [za,q9,ko];congr 1;omega
 have zq:IP G (M++za):=w3 hM zj
  (fun z h1 h2=>f z h1 (zd z (Or.inr h2)))
  (fun r _=>by rw [ku,zo];exact u r)
 have zr:IP G (y++(M++za)):=w3 ze zq
  (fun z h1 h2=>(y6.mp h2).elim (fun hm=>f z hm (zd z (Or.inl h1))) (zk z h1))
  (fun _ _=>by
   rw [kq,zm];by_cases hMnil:M=[]
   · subst hMnil;simp [List.nil_append];rw [ku,zo];exact m rfl
   · rw [hAp hMnil];exact q hMnil)
 let C':=x::(y++(M++za));have zs:IP G C':=k2 zr
  (fun h=>by
   simp [y6] at h;rcases h with h1|h2|h3
   · exact d (zd x (Or.inl h1))
   · exact e h2
   · exact d (zd x (Or.inr h3)))
  (fun _=>by rw [ku,q7 (by omega),zl];exact g)
 have zt:C'.length=L+1+M.length:=by simp [C',zb,zc];omega
 refine ⟨C',w4 zs (by omega) (by
  have zu:C'[C'.length-1]=C[b]:=by
   have h1:C'[C'.length-1]=C'[(y++(M++za)).length-1+1]'(by simp [C',zb,zc];omega):=by congr 1;simp [C',zb,zc];omega
   rw [h1];dsimp [C'];rw [kn (by simp [zb,zc];omega),kn (by simp [zc];omega)]
   convert zp using 2;simp only [zb,zc,kt];omega
  rw [zu];exact aS k),zt⟩
lemma iCB {V:Type*} {G:sG V}
  {A B:Finset V} {k:ℕ} (hk:2≤ k) (hA:k≤A.card) (hB:k≤B.card)
  (d:Disjoint A B) (hadj:∀ a∈A,∀ b∈B,G.Adj a b):
  ∃ l:List V,IC G l∧l.length=2*k∧(∀ x∈l,x∈A∨x∈B)∧
   (∀ (j:ℕ) (hj:2*j< l.length),l[2*j]'hj∈A):=by
 obtain ⟨A',hA'sub,hA'card⟩:=kv hA
 obtain ⟨B',hB'sub,hB'card⟩:=kv hB
 let aL:=A'.toList
 let bL:=B'.toList
 have e:aL.length=k:=by simp [aL,hA'card]
 have g:bL.length=k:=by simp [bL,hB'card]
 let f:Fin (2*k)→V:=fun i=>
  if i.val%2=0 then aL[i.val / 2] else bL[i.val / 2]
 have m:∀ j (hj:j< k),aL[j]∈A:=fun j hj=>
  hA'sub (tM (gM _))
 have o:∀ j (hj:j< k),bL[j]∈B:=fun j hj=>
  hB'sub (tM (gM _))
 have q:=nI (show aL.Nodup from km A');have r:=nI (show bL.Nodup from km B');have u:fI f:=fun i j hij=>by
  ext;dsimp [f] at hij
  by_cases h1:i.val%2=0<;>by_cases h2:j.val%2=0
  · simp [h1,h2] at hij
    have:=q6 (q (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij)
    dsimp at this;omega
  · simp [h1,h2] at hij
    exact absurd (hij▸o _ (by omega)) (dL.mp d (m _ (by omega)))
  · simp [h1,h2] at hij
    exact absurd (hij.symm▸o _ (by omega)) (dL.mp d (m _ (by omega)))
  · simp [h1,h2] at hij
    have:=q6 (r (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij)
    dsimp at this;omega
 have v:IC G (List.ofFn f):=iCF (by omega) f u fun i hi=>by
  dsimp [f];by_cases hp:i%2=0
  · have w:(i+1)%(2*k)=i+1:=qz (by omega)
    simp [hp,w,show (i+1)%2≠0 by omega,
     show (i+1) / 2=i / 2 by omega]
    exact hadj _ (m _ (by omega)) _ (o _ (by omega))
  · have y:((i+1)%(2*k))%2=0:=by
     by_cases hl:i+1=2*k
     · rw [hl,kh]
     · rw [qz (by omega:i+1<2*k)];omega
    have z:(i+1)%(2*k)<2*k:=nLt _ (by omega)
    simp [hp,y];exact aS (hadj _ (m _ (by omega)) _ (o _ (by omega)))
 exact ⟨List.ofFn f,v,by simp,fun x hx=>by
  obtain ⟨i,rfl⟩:=mFn.mp hx;dsimp [f]
  split_ifs<;>[exact Or.inl (m _ (by omega));exact Or.inr (o _ (by omega))],
  fun j hj=>by simp [lFn] at hj;simp [ul,f,show (2*j)%2=0 by omega];exact m j (by omega)⟩

noncomputable def dIn {V:Type*} (G:sG V) (S:Finset V) (v:V):ℕ:=
 (S.filter (G.Adj v)).card
lemma k5 {V:Type*} (G:sG V) (S:Finset V) (v:V) [DecidablePred (G.Adj v)]:
  (S.filter (G.Adj v)).card=dIn G S v:=congrArg Finset.card (by ext z;simp)
lemma dCA {V:Type*} [DecidableEq V] (G:sG V) (S:Finset V) (v:V):
  dIn G S v+dIn Gᶜ S v=(S.erase v).card:=by
 have h1:S.filter (G.Adj v)∪S.filter (Gᶜ.Adj v)=S.erase v:=by
  ext x;simp [mU,mF,mE,cpAd]
  constructor
  · rintro (⟨hx,hadj⟩|⟨hx,hne,_⟩)
    · exact ⟨fun h=>G.loopless.irrefl v (h▸hadj),hx⟩
    · exact ⟨fun h=>hne h.symm,hx⟩
  · rintro ⟨hne,hx⟩
    by_cases hadj:G.Adj v x
    · exact Or.inl ⟨hx,hadj⟩
    · exact Or.inr ⟨hx,fun h=>hne h.symm,hadj⟩
 have d:Disjoint (S.filter (G.Adj v)) (S.filter (Gᶜ.Adj v)):=
  dL.mpr fun x h1 h2=>(fM h2).2.2 (fM h1).2
 rw [dIn,dIn];convert (k6 d).symm.trans (congrArg Finset.card h1)
lemma dCN {V:Type*} [DecidableEq V] (G:sG V) (S:Finset V) {v:V}
  (hv:v∉S):dIn G S v+dIn Gᶜ S v=S.card:=by
 rw [dCA,u3 hv]
lemma dCM {V:Type*} [DecidableEq V] (G:sG V) (S:Finset V) {v:V}
  (hv:v∈S):dIn G S v+dIn Gᶜ S v=S.card-1:=by
 rw [dCA,cEr hv]
lemma dMn {V:Type*} [DecidableEq V] (G:sG V) {S T:Finset V} (h:S⊆T) (v:V):
  dIn G S v≤ dIn G T v:=
 kk (fSF _ h)
lemma dDG {V:Type*} [DecidableEq V] (G:sG V) (S T:Finset V) (v:V):
  dIn G S v-T.card≤ dIn G (S \ T) v:=by
 have h:(S.filter (G.Adj v)) \ T⊆(S \ T).filter (G.Adj v):=by
  intro x hx;simp [mS,mF] at hx ⊢;exact ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩
 exact (lSd T _).trans (kk h)
lemma dUD {V:Type*} [DecidableEq V] (G:sG V) {S T:Finset V}
  (hd:Disjoint S T) (v:V):dIn G (S∪T) v=dIn G S v+dIn G T v:=by
 rw [dIn,dIn,dIn,filter_union];exact k6 (hd.mono (ki _ _) (ki _ _))
lemma cNG {V:Type*} (G:sG V) (S:Finset V) (u v:V):
  dIn G S u+dIn G S v-S.card≤(S.filter (fun x=>G.Adj u x∧G.Adj v x)).card:=by
 have hu:=ki (G.Adj u) S
 have hv:=ki (G.Adj v) S
 have h1:=y5 (S.filter (G.Adj u)) (S.filter (G.Adj v));have h2:(S.filter (G.Adj u)∪S.filter (G.Adj v)).card≤S.card:=
  kk (w8 hu hv)
 have h3:S.filter (G.Adj u)∩S.filter (G.Adj v)=S.filter (fun x=>G.Adj u x∧G.Adj v x):=by
  ext x;simp [ks,mF];tauto
 rw [h3] at h1;dsimp [dIn];omega
lemma jS1 {V:Type*} [Fintype V] (G:sG V)
  (A B:Finset V) (r:ℕ) (hr:2≤r)
  (C:List V) (hC:IC G C) (hClen:C.length=2*r)
  (zk:∀ (i:ℕ) (hi:i<C.length),(i%2=0→C[i]∈A)∧(i%2=1→C[i]∈B))
  (i j:Fin r) (hji:j≠i) (hjn:j≠⟨(i.val+1)%r,nLt _ (by omega)⟩)
  (x y:V) (hxA:x∈A) (hyB:y∈B) (hxC:x∉C) (hyC:y∉C)
  (hdisj:Disjoint A B)
  (hxy:G.Adj x y)
  (hxbi:G.Adj x (C[2*i.val+1]'(by omega)))
  (hwjy:G.Adj (C[2*j.val]'(by omega)) y)
  (hwnibj:G.Adj (C[2*((i.val+1)%r)]'(by have:=nLt (i.val+1) (show 0< r by omega);omega)) (C[2*j.val+1]'(by omega))):
  ∃ C':List V,IC G C'∧C'.length=2*(r+1)∧
   ∀ (u:ℕ) (hu:u<C'.length),(u%2=0→C'[u]∈A)∧(u%2=1→C'[u]∈B):=by
 let ni:Fin r:=⟨(i.val+1)%r,nLt _ (by omega)⟩
 let w:Fin r→V:=fun idx=>C[2*idx.val]'(by omega)
 let b:Fin r→V:=fun idx=>C[2*idx.val+1]'(by omega)
 have zb:∀ a∈A,∀ b'∈B,a≠b':=fun a ha b' hb' he=>dL.mp hdisj ha (he▸hb')
 have zn:∀ idx:Fin r,b idx∈B:=fun idx=>(zk _ (by omega)).2 (by omega)
 let t:=(j.val+r-ni.val)%r
 have zab:(ni.val+t)%r=j.val:=by
  by_cases hle:ni.val≤j.val
  · have:t=j.val-ni.val:=by dsimp [t];rw [show j.val+r-ni.val=(j.val-ni.val)+r by omega,kj,qz (by omega)]
    rw [this,show ni.val+(j.val-ni.val)=j.val by omega,qz j.isLt]
  · have:t=j.val+r-ni.val:=qz (by omega)
    rw [this,show ni.val+(j.val+r-ni.val)=j.val+r by omega,kj,qz j.isLt]
 have ht1:1≤t:=by
  by_contra hc;have h0:t=0:=by omega
  exact hjn (Fin.ext (by rw [h0,uv,qz ni.isLt] at zab;exact zab.symm))
 have htr2:t≤r-2:=by
  by_contra hc;have hrm1:t=r-1:=by have:=nLt (j.val+r-ni.val) (show 0< r by omega);omega
  have hji':j.val=i.val:=by
   rw [hrm1] at zab;dsimp [ni] at zab
   by_cases hwr:i.val+1=r
   · rw [hwr,kh,Nat.zero_add,qz (by omega)] at zab;omega
   · have hi':=i.isLt
     rw [qz (show i.val+1< r by omega),show i.val+1+(r-1)=i.val+r by omega,kj,qz hi'] at zab;exact zab.symm
  exact hji (Fin.ext hji')
 let Cr:=C.drop ((2*ni.val)%C.length)++C.take ((2*ni.val)%C.length)
 have hCr:IC G Cr:=uc hC (2*ni.val);have hCrl:Cr.length=2*r:=by dsimp [Cr];simp [kt,ke,kg];omega
 have zac:∀ idx (hidx:idx<2*r),Cr[idx]'(by omega)=C[(2*ni.val+idx)%(2*r)]'(by rw [hClen];exact nLt _ (by omega)):=fun idx hidx=>by
  dsimp [Cr];rw [kc _ _ (by omega) (by omega)];simp only [hClen]
 let P1:=Cr.take (2*t+1);let P2:=(Cr.drop (2*t+1)).take (2*r-2*t-2)
 have h1l:P1.length=2*t+1:=by simp [P1,kg];omega
 have h2l:P2.length=2*r-2*t-2:=by simp [P2,kg,ke];omega
 have hP10:P1[0]'(by omega)=w ni:=by
  dsimp [P1];rw [q9,zac 0 (by omega)];dsimp [w];congr 1;exact qz (show 2*ni.val<2*r by omega)
 have zah:P1[2*t]'(by omega)=w j:=by
  dsimp [P1];rw [q9,zac (2*t) (by omega)];dsimp [w];congr 1
  have hq:r*((ni.val+t) / r)+j.val=ni.val+t:=by have:=ut (ni.val+t) r;rwa [zab] at this
  have h1:2*ni.val+2*t=2*j.val+2*r*((ni.val+t) / r):=by linarith
  rw [h1,nAM];exact qz (show 2*j.val<2*r by omega)
 have hP20:P2[0]'(by omega)=b j:=by
  dsimp [P2];rw [q9,ko,zac (2*t+1) (by omega)];dsimp [b];congr 1
  have hq:r*((ni.val+t) / r)+j.val=ni.val+t:=by have:=ut (ni.val+t) r;rwa [zab] at this
  have h1:2*ni.val+(2*t+1)=(2*j.val+1)+2*r*((ni.val+t) / r):=by linarith
  rw [h1,nAM];exact qz (show 2*j.val+1<2*r by omega)
 have zaj:P2[2*r-2*t-3]'(by omega)=w i:=by
  dsimp [P2];rw [q9,ko]
  have zan:2*t+1+(2*r-2*t-3)=2*r-2:=by omega
  simp only [zan];rw [zac (2*r-2) (by omega)];dsimp [w];congr 1
  dsimp [ni];by_cases hwr:i.val+1=r
  · rw [hwr,kh];simp only [Nat.mul_zero,Nat.zero_add];rw [qz (by omega)];omega
  · have hi':=i.isLt;rw [qz (show i.val+1< r by omega),show 2*(i.val+1)+(2*r-2)=2*i.val+2*r by omega,kj];exact qz (show 2*i.val<2*r by omega)
 have zak:∀ u∈P1,u∉P2:=fun u h1 h2=>by
  have hnd:(Cr.take (2*t+1)++Cr.drop (2*t+1)).Nodup:=by simpa [tAD] using hCr.2.1
  exact (k9.mp hnd).2.2 u h1 u (kz h2) rfl
 have hyCr:y∉Cr:=fun h=>hyC ((kr _ y).mp h)
 have hxCr:x∉Cr:=fun h=>hxC ((kr _ x).mp h)
 have zad:b i∉P1∧b i∉P2:=by
  have zaf:Cr[2*r-1]'(by omega)=b i:=by
   rw [zac (2*r-1) (by omega)];dsimp [b];congr 1
   dsimp [ni];by_cases hwr:i.val+1=r
   · rw [hwr,kh];simp only [Nat.mul_zero,Nat.zero_add];rw [qz (by omega)];omega
   · have hi':=i.isLt;rw [qz (show i.val+1< r by omega),show 2*(i.val+1)+(2*r-1)=(2*i.val+1)+2*r by omega,kj];exact qz (show 2*i.val+1<2*r by omega)
  constructor<;>intro hm
  · obtain ⟨idx,hidx,he⟩:=k0 hm;simp [P1,kg] at hidx;rw [q9] at he
    have:=q6 ((nI hCr.2.1) (a₁:=⟨idx,by omega⟩) (a₂:=⟨2*r-1,by omega⟩) (he.trans zaf.symm));dsimp at this;omega
  · obtain ⟨idx,hidx,he⟩:=k0 hm;simp [P2,kg,ke] at hidx;rw [q9,ko] at he
    have:=q6 ((nI hCr.2.1) (a₁:=⟨2*t+1+idx,by omega⟩) (a₂:=⟨2*r-1,by omega⟩) (he.trans zaf.symm));dsimp at this;omega
 have hbi_ney:b i≠y:=fun h=>hyC (h▸gM _)
 have hmid:IP G [y,x,b i]:=⟨by simp [(zb _ hxA y hyB).symm,zb _ hxA (b i) (zn i),hbi_ney.symm],
  fun u hu=>match u with |0=>aS hxy|1=>hxbi|_+2=>by simp only [k8,y7] at hu;omega⟩
 have zam:G.Adj (b i) (w i):=by
  have:=hC.2.2 (2*i.val) (by omega)
  rw [show C[(2*i.val+1)%C.length]'(nLt _ (show 0<C.length by omega))=b i by dsimp [b];congr 1;exact qz (by omega)] at this;exact aS this
 have hP1p:IP G P1:=kp hCr (by omega)
 have hP2p:IP G P2.reverse:=iPR (uq (y4 (by simpa using kp hCr le_rfl) _) _)
 have htail:IP G ([y,x,b i]++P2.reverse):=w3 hmid hP2p
  (fun u h1 h2=>by simp at h1;rcases h1 with rfl|rfl|rfl<;>[exact hyCr (kx (kz (w9.mp h2)));exact hxCr (kx (kz (w9.mp h2)));exact zad.2 (w9.mp h2)])
  (fun _ _=>by
   have hhd:P2.reverse.head (by intro h;have:=congrArg List.length h;simp [y9,h2l] at this;omega)=w i:=by
    rw [ku,k3];convert zaj using 2;omega
   rw [kq];simp only [hhd];exact zam)
 let C':=P1++([y,x,b i]++P2.reverse)
 have hC'p:IP G C':=w3 hP1p htail
  (fun u h1 h2=>by simp at h2;rcases h2 with rfl|rfl|rfl|h2'<;>[exact hyCr (kz h1);exact hxCr (kz h1);exact zad.1 h1;exact zak u h1 h2'])
  (fun _ _=>by
   have hlst:P1.getLast (by intro h;simp [h] at h1l)=w j:=by
    rw [kq];convert zah using 2;omega
   rw [hlst];simpa using hwjy)
 have hC'l:C'.length=2*(r+1):=by simp [C',h1l,h2l];omega
 have hC'c:IC G C':=w4 hC'p (by omega) (by
  have hfst:C'[0]'(by omega)=w ni:=by dsimp [C'];rw [q7 (by omega),hP10]
  have hlst:C'[C'.length-1]'(by omega)=b j:=by
   have hge:P1.length≤C'.length-1:=by rw [hC'l,h1l];omega
   have zal:C'.length-1-P1.length=(2*r-2*t-3)+3:=by rw [hC'l,h1l];omega
   have hstep:C'[C'.length-1]'(by omega)=([y,x,b i]++P2.reverse)[C'.length-1-P1.length]'(by simp [h2l];omega):=
    kn hge
   rw [hstep]
   simp only [zal]
   change (y::x::b i::P2.reverse)[(2*r-2*t-3)+3]'(by simp [h2l];omega)=b j
   rw [ud,ud,ud,k3];convert hP20 using 2;omega
  rw [hlst,hfst];exact aS hwnibj)
 have hC'a:∀ u (hu:u<C'.length),(u%2=0→C'[u]∈A)∧(u%2=1→C'[u]∈B):=fun u hu=>by
  dsimp [C']
  by_cases h1:u< P1.length
  · rw [q7 h1];dsimp [P1];rw [q9,zac u (by omega)]
    have xe:((2*ni.val+u)%(2*r))%2=(2*ni.val+u)%2:=uu _ (dvd_mul_right 2 r)
    have xf:(2*ni.val+u)%(2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
    exact ⟨fun hp=>(zk _ xf).1 (by omega),fun hp=>(zk _ xf).2 (by omega)⟩
  · rw [kn (by omega)]
    by_cases h2:u-P1.length<3
    · rcases (show u-P1.length=0∨u-P1.length=1∨u-P1.length=2 by omega) with h|h|h <;>
       simp [h,hyB,hxA,zn i]<;>omega
    · have zae:u-P1.length<(y::x::b i::P2.reverse).length:=by simp [h2l];rw [h1l] at h1 ⊢;rw [hC'l] at hu;omega
      have zag:(u-P1.length-3)+3<(y::x::b i::P2.reverse).length:=by omega
      change (u%2=0→(y::x::b i::P2.reverse)[u-P1.length]'zae∈A)∧(u%2=1→(y::x::b i::P2.reverse)[u-P1.length]'zae∈B)
      have zai:∀ (m:ℕ) (hm:m+3<(y::x::b i::P2.reverse).length),
        (y::x::b i::P2.reverse)[m+3]'hm=P2.reverse[m]'(by simp [y9] at hm ⊢;omega):=fun _ _=>rfl
      have zao:2*t+1+(2*r-2*t-2-1-(u-P1.length-3))<2*r:=
       lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) _) (by have:=htr2;have:=ht1;omega)
      have hget:(y::x::b i::P2.reverse)[u-P1.length]'zae=C[(2*ni.val+(2*t+1+(2*r-2*t-2-1-(u-P1.length-3))))%(2*r)]'(by rw [hClen];exact nLt _ (by omega)):=by
       have h1':(y::x::b i::P2.reverse)[u-P1.length]'zae=(y::x::b i::P2.reverse)[(u-P1.length-3)+3]'zag:=by congr 1;omega
       have h2':P2.reverse[u-P1.length-3]'(by simp [y9] at zag ⊢;omega)=P2[2*r-2*t-2-1-(u-P1.length-3)]'(by rw [h2l];omega):=by rw [k3];congr 1;rw [h2l]
       rw [h1',zai,h2'];dsimp [P2];rw [q9,ko,zac _ zao]
      rw [hget]
      let idx:=2*ni.val+(2*t+1+(2*r-2*t-2-1-(u-P1.length-3)))
      have xe:(idx%(2*r))%2=idx%2:=uu _ (dvd_mul_right 2 r)
      have xf:idx%(2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
      have hpar:idx%2=u%2:=by dsimp [idx];rw [h1l] at h1 h2 ⊢;rw [hC'l] at hu;omega
      exact ⟨fun hp=>(zk _ xf).1 (by omega),fun hp=>(zk _ xf).2 (by omega)⟩
 exact ⟨C',hC'c,hC'l,hC'a⟩

def CSt {V:Type*} [DecidableEq V] (G:sG V) (X Z:Finset V) (l:ℕ):Prop:=
  ∃ (z0:V) (Z1 Z2 X1 X2:Finset V),
    z0∈Z∧Z1.card=l-1∧Z2.card=l-1∧
    Disjoint Z1 Z2∧z0∉Z1∧z0∉Z2∧insert z0 (Z1∪Z2)=Z∧
    X1.Nonempty∧X2.Nonempty∧Disjoint X1 X2∧X1∪X2=X∧
    (∀ a∈X1,Z.filter (G.Adj a)=insert z0 Z1)∧
    (∀ a∈X2,Z.filter (G.Adj a)=insert z0 Z2)

def CMt {V:Type*} [DecidableEq V] (G:sG V) (X Z:Finset V) (k l:ℕ):Prop:=
  k=l∧∃ (S P:Finset V) (p:V→V),
    S.card=k-1∧P.card=k∧Disjoint S P∧S∪P=Z∧
    (∀ a∈X,p a∈P)∧
    (∀ a∈X,∀ b∈X,p a=p b→a=b)∧
    (∀ a∈X,Z.filter (G.Adj a)=insert (p a) S)

lemma fPN {r:ℕ} (hr:2≤r) (j:Fin r):((j.val+r-1)%r+1)%r=j.val:=by
 have hj:=j.isLt
 by_cases h0:j.val=0
 · rw [h0,Nat.zero_add,qz (show r-1<r by omega),show r-1+1=r by omega,kh]
 · rw [show j.val+r-1=(j.val-1)+r by omega,kj,qz (show j.val-1<r by omega),show j.val-1+1=j.val by omega,qz hj]
lemma bAC {V:Type*} (G:sG V) (L1 L2:List V)
 (h1:L1.Nodup) (h2:L2.Nodup) (hlen:L1.length=L2.length) (hge:2≤L1.length)
 (hdisj:∀ a∈L1,a∉L2) (hadj:∀ a∈L1,∀ b∈L2,G.Adj a b):
 ∃ C:List V,IC G C∧C.length=2*L1.length∧
  (∀ (i:ℕ) (hi:i<C.length),(i%2=0→C[i]∈L1)∧(i%2=1→C[i]∈L2))∧(∀ u,u∈C↔u∈L1∨u∈L2):=by
 let m:=L1.length
 let f:Fin (2*m)→V:=fun i=>if h:i.val%2=0 then L1[i.val/2]'(by omega) else L2[i.val/2]'(by omega)
 have hfinj:fI f:=by
  intro a b hab;ext;dsimp only [f] at hab
  by_cases ha:a.val%2=0 <;> by_cases hb:b.val%2=0 <;> simp only [ha,hb,↓reduceDIte] at hab
  · have:=q6 ((nI h1) (a₁:=⟨a.val/2,by omega⟩) (a₂:=⟨b.val/2,by omega⟩) hab);dsimp at this;omega
  · exact absurd (hab▸gM _:L2[b.val/2]'(by omega)∈L1) (fun hm=>hdisj _ hm (gM _))
  · exact absurd (hab.symm▸gM _:L2[a.val/2]'(by omega)∈L1) (fun hm=>hdisj _ hm (gM _))
  · have:=q6 ((nI h2) (a₁:=⟨a.val/2,by omega⟩) (a₂:=⟨b.val/2,by omega⟩) hab);dsimp at this;omega
 have hcyc:IC G (List.ofFn f):=iCF (by omega) f hfinj fun i hi=>by
  dsimp only [f]
  by_cases he:i%2=0
  · have hne:¬((i+1)%(2*m)%2=0):=by have:=uu (i+1) (dvd_mul_right 2 m);omega
    simp only [he,hne,↓reduceDIte];exact hadj _ (gM _) _ (gM _)
  · have he':(i+1)%(2*m)%2=0:=by have:=uu (i+1) (dvd_mul_right 2 m);omega
    simp only [he,he',↓reduceDIte];exact aS (hadj _ (gM _) _ (gM _))
 refine ⟨List.ofFn f,hcyc,by simp [m],?_,?_⟩
 · intro i hi;simp only [lFn] at hi;rw [ul];dsimp only [f]
   constructor
   · intro hp;simp only [hp,↓reduceDIte];exact gM _
   · intro hp;have hne:¬(i%2=0):=by omega
     simp only [hne,↓reduceDIte];exact gM _
 · intro u;rw [mFn];constructor
   · rintro ⟨i,rfl⟩;dsimp only [f]
     by_cases he:i.val%2=0
     · simp only [he,↓reduceDIte];exact Or.inl (gM _)
     · simp only [he,↓reduceDIte];exact Or.inr (gM _)
   · rintro (hu1|hu2)
     · obtain ⟨j,hj,rfl⟩:=k0 hu1
       refine ⟨⟨2*j,by omega⟩,?_⟩;dsimp only [f]
       have he:(2*j)%2=0:=by omega
       simp only [he,↓reduceDIte];congr 1;omega
     · obtain ⟨j,hj,rfl⟩:=k0 hu2
       refine ⟨⟨2*j+1,by omega⟩,?_⟩;dsimp only [f]
       have he:¬ ((2*j+1) % 2=0):=by omega
       simp only [he,↓reduceDIte];congr 1;omega
lemma jS2 {V:Type*} [Fintype V] (G:sG V)
  (A B:Finset V) (r:ℕ) (hr:2≤r)
  (C:List V) (hC:IC G C) (hClen:C.length=2*r)
  (zk:∀ (i:ℕ) (hi:i<C.length),(i % 2=0→C[i]∈A)∧(i % 2=1→C[i]∈B))
  (i0 i1 j:Fin r) (hi10:i1≠i0)
  (hj0:j≠⟨(i0.val+1) % r,nLt _ (by omega)⟩)
  (hj1:j≠⟨(i1.val+1) % r,nLt _ (by omega)⟩)
  (x z:V) (hxA:x∈A) (hzB:z∈B) (hxC:x∉C) (hzC:z∉C)
  (hdisj:Disjoint A B)
  (hxb0:G.Adj x (C[2*i0.val+1]'(by omega)))
  (hxb1:G.Adj x (C[2*i1.val+1]'(by omega)))
  (hwjz:G.Adj (C[2*j.val]'(by omega)) z)
  (hw0z:G.Adj (C[2*((i0.val+1) % r)]'(by have:=nLt (i0.val+1) (show 0<r by omega);omega)) z)
  (hwcb:∀ t:Fin r,G.Adj (C[2*((i0.val+1) % r)]'(by have:=nLt (i0.val+1) (show 0<r by omega);omega)) (C[2*t.val+1]'(by omega)))
  (hwn1_cb:∀ t:Fin r,G.Adj (C[2*((i1.val+1) % r)]'(by have:=nLt (i1.val+1) (show 0<r by omega);omega)) (C[2*t.val+1]'(by omega))) :
  ∃ C':List V,IC G C'∧C'.length=2*(r+1)∧
   ∀ (u:ℕ) (hu:u<C'.length),(u % 2=0→C'[u]∈A)∧(u % 2=1→C'[u]∈B):=by
 let ni0:Fin r:=⟨(i0.val+1) % r,nLt _ (by omega)⟩
 let ni1:Fin r:=⟨(i1.val+1) % r,nLt _ (by omega)⟩
 have hi0:=i0.isLt;have hi1:=i1.isLt;have hj':=j.isLt;have hni0:=ni0.isLt;have hni1:=ni1.isLt
 have hne_AB:∀ a∈A,∀ b∈B,a≠b:=fun a ha b hb he=>dL.mp hdisj ha (he▸hb)
 have hw0A:C[2*ni0.val]'(by omega)∈A:=(zk _ (by omega)).1 (by omega)
 let Cr:=C.drop ((2*ni0.val+1)%C.length) ++ C.take ((2*ni0.val+1)%C.length)
 have hCr_rot:Cr.length=2*r:=by dsimp [Cr];simp [kt,ke,kg];omega
 have zbl:IC G Cr:=uc hC (2*ni0.val+1)
 have hCg:∀ (m:ℕ) (hm:m<2*r),
   Cr[m]'(by omega)=C[(2*ni0.val+1+m)%(2*r)]'(by rw [hClen];exact nLt _ (by omega)):=fun m hm=>by
  dsimp [Cr];rw [kc (2*ni0.val+1) m (by omega) (by rw [hClen];exact hm)];simp only [hClen]
 have hCrp:∀ (m:ℕ) (hm:m<2*r),(m % 2=0→Cr[m]'(by omega)∈B)∧(m % 2=1→Cr[m]'(by omega)∈A):=fun m hm=>by
  rw [hCg m hm]
  let idx:=2*ni0.val+1+m
  have xe:(idx % (2*r)) % 2=idx % 2:=uu _ (dvd_mul_right 2 r)
  have xf:idx % (2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
  exact ⟨fun hp=>(zk _ xf).2 (by omega),fun hp=>(zk _ xf).1 (by omega)⟩
 let P0:=Cr.take (2*r-1)
 have hP0l:P0.length=2*r-1:=by simp [P0,kg];omega
 have hP0p:IP G P0:=kp zbl (by omega)
 have zbh:P0[2*r-2]'(by omega)=C[2*i0.val+1]'(by omega):=by
  dsimp [P0];rw [q9,hCg _ (by omega)];congr 1
  by_cases hwr:i0.val+1=r
  · have hn0:ni0.val=0:=by dsimp [ni0];rw [hwr,kh]
    rw [hn0,show 2*0+1+(2*r-2)=2*r-1 by omega,qz (by omega)];omega
  · have hn1:ni0.val=i0.val+1:=qz (by omega)
    rw [hn1,show 2*(i0.val+1)+1+(2*r-2)=(2*i0.val+1)+2*r by omega,kj,qz (by omega)]
 have zbg:Cr[2*r-1]'(by omega)=C[2*ni0.val]'(by omega):=by
  rw [hCg _ (by omega)];congr 1
  rw [show 2*ni0.val+1+(2*r-1)=2*ni0.val+2*r by omega,kj,qz (by omega)]
 let tj:=(j.val+r-ni0.val) % r
 have htj_lt:tj<r:=nLt _ (by omega)
 have hts:(ni0.val+tj)%r=j.val:=by
  dsimp [tj]
  by_cases hle:ni0.val≤j.val
  · rw [show j.val+r-ni0.val=(j.val-ni0.val)+r by omega,kj,qz (show j.val-ni0.val<r by omega),
     show ni0.val+(j.val-ni0.val)=j.val by omega,qz hj']
  · rw [qz (show j.val+r-ni0.val<r by omega),show ni0.val+(j.val+r-ni0.val)=j.val+r by omega,kj,qz hj']
 have htj_pos:1≤tj:=by
  by_contra h;have h0:tj=0:=by omega
  apply hj0;ext
  have hs:=hts;rw [h0,uv,qz ni0.isLt] at hs;exact hs.symm
 have hPj:P0[2*tj-1]'(by omega)=C[2*j.val]'(by omega):=by
  dsimp [P0];rw [q9,hCg _ (by omega)];congr 1
  have h1:=ut (ni0.val+tj) r
  have h2:2*r*((ni0.val+tj) / r)=2*(r*((ni0.val+tj) / r)):=Nat.mul_assoc 2 r _
  rw [show 2*ni0.val+1+(2*tj-1)=2*j.val+2*r*((ni0.val+tj) / r) by omega,
    nAM,qz (by omega)]
 have hPb:P0[2*tj]'(by omega)=C[2*j.val+1]'(by omega):=by
  dsimp [P0];rw [q9,hCg _ (by omega)];congr 1
  have h1:=ut (ni0.val+tj) r
  have h2:2*r*((ni0.val+tj) / r)=2*(r*((ni0.val+tj) / r)):=Nat.mul_assoc 2 r _
  rw [show 2*ni0.val+1+2*tj=(2*j.val+1)+2*r*((ni0.val+tj) / r) by omega,
    nAM,qz (by omega)]
 let A0:=P0.take (2*tj)
 let B0:=P0.drop (2*tj)
 have hAl:A0.length=2*tj:=by simp [A0,kg];omega
 have hBl:B0.length=2*r-1-2*tj:=by simp [B0,ke];omega
 have zbk:A0 ++ B0=P0:=tAD _ _
 have hAD:∀ u∈A0,u∉B0:=fun u hu1 hu2 =>
  (k9.mp (zbk.symm▸hP0p.1)).2.2 u hu1 u hu2 rfl
 have hzP:z∉P0:=fun h=>hzC ((kr (2*ni0.val+1) z).mp (kz h))
 have hw0P:C[2*ni0.val]'(by omega)∉P0:=fun h=>by
  have hmem:Cr[2*r-1]'(by omega)∈P0:=zbg.symm▸h
  have heq:P0 ++ [Cr[2*r-1]'(by omega)]=Cr:=by
   conv_rhs=>rw [← tAD (2*r-1) Cr]
   congr 1;apply List.ext_getElem (by simp [ke];omega)
   intro m hm1 hm2;simp at hm1
   subst hm1;simp [ko]
  exact (k9.mp (heq▸zbl.2.1)).2.2 _ hmem _ (by simp) rfl
 let P:=(A0 ++ [z,C[2*ni0.val]'(by omega)]) ++ B0
 have hPl:P.length=2*r+1:=by simp [P,hAl,hBl];omega
 have hPp:IP G P:=by
  have hA0p:IP G A0:=uq hP0p _
  have hB0p:IP G B0:=y4 hP0p _
  have hmid:IP G [z,C[2*ni0.val]'(by omega)]:=
   ⟨by simp [(hne_AB _ hw0A _ hzB).symm],fun m hm=>match m with
   |0=>aS hw0z
   |_+1=>by simp only [k8,y7] at hm;omega⟩
  have h1p:IP G (A0 ++ [z,C[2*ni0.val]'(by omega)]):=
   w3 hA0p hmid
    (fun u hu hm=>by
     simp at hm
     rcases hm with rfl|rfl
     · exact hzP (kz hu)
     · exact hw0P (kz hu))
    (fun _ _=>by rw [kq];simp only [hAl];dsimp [A0];rw [q9,hPj];exact hwjz)
  exact w3 h1p hB0p
   (fun u hu hm=>by
    simp at hu
    rcases hu with hu'|rfl|rfl
    · exact hAD u hu' hm
    · exact hzP (kx hm)
    · exact hw0P (kx hm))
   (fun _ _=>by rw [ui _ (by simp),uh (by simp),gLS,ku];dsimp [B0];rw [ko];simp only [Nat.add_zero,hPb];exact hwcb j)
 have hP0:P[0]'(by omega)=C[2*ni0.val+1]'(by omega):=by
  dsimp [P];rw [q7 (by simp [hAl])];rw [q7 (by omega)]
  dsimp [A0,P0];rw [q9,q9,hCg 0 (by omega)];simp [qz (show 2*ni0.val+1<2*r by omega)]
 have zbi:P[2*r]'(by omega)=C[2*i0.val+1]'(by omega):=by
  dsimp [P];rw [kn (by simp [hAl];omega)]
  have zbj:2*r-(A0 ++ [z,C[2*ni0.val]'(by omega)]).length=2*r-2-2*tj:=by
   simp [hAl];omega
  simp only [zbj,B0,ko]
  convert zbh using 2;omega
 have hPr:∀ (m:ℕ) (hm:m<P.length),(m % 2=0→P[m]'(hm)∈B)∧(m % 2=1→P[m]'(hm)∈A):=by
  intro m hm;dsimp [P]
  by_cases h1:m<2*tj
  · rw [q7 (by simp [hAl];omega),q7 (by omega)]
    dsimp [A0,P0];rw [q9,q9];exact hCrp m (by omega)
  · by_cases h2:m<2*tj+2
    · rw [q7 (by simp [hAl];omega),kn (by omega)]
      rcases (show m-A0.length=0∨m-A0.length=1 by omega) with h|h <;>
       simp [h,hzB,hw0A] <;> omega
    · rw [kn (by simp [hAl];omega)]
      have zbj:m-(A0 ++ [z,C[2*ni0.val]'(by omega)]).length=m-2*tj-2:=by simp [hAl];omega
      simp only [zbj,B0,P0,ko,q9]
      have:=hCrp (2*tj+(m-2*tj-2)) (by omega)
      exact ⟨fun hp=>this.1 (by omega),fun hp=>this.2 (by omega)⟩
 let t1:=(i1.val+r-ni0.val) % r
 have zbm:(ni0.val+t1)%r=i1.val:=by
  dsimp [t1]
  by_cases hle : ni0.val ≤ i1.val
  · rw [show i1.val+r-ni0.val=(i1.val-ni0.val)+r by omega,kj,qz (show i1.val-ni0.val<r by omega),
     show ni0.val+(i1.val-ni0.val)=i1.val by omega,qz hi1]
  · rw [qz (show i1.val+r-ni0.val<r by omega),show ni0.val+(i1.val+r-ni0.val)=i1.val+r by omega,kj,qz hi1]
 have ht1_lt:t1<r-1:=by
  have hlt:=nLt (i1.val+r-ni0.val) (show 0<r by omega)
  have hne:t1≠r-1:=by
   intro heq;apply hi10;ext
   have hs:=zbm;rw [heq] at hs
   have hpr:(ni0.val+(r-1)) % r=i0.val:=by
    dsimp [ni0]
    by_cases hw:i0.val+1=r
    · rw [hw,kh,Nat.zero_add,qz (by omega)];omega
    · rw [show (i0.val+1) % r=i0.val+1 from qz (by omega),
      show i0.val+1+(r-1)=i0.val+r by omega,kj,qz hi0]
   rw [hpr] at hs;exact hs.symm
  omega
 have zbf:P0[2*t1]'(by omega)=C[2*i1.val+1]'(by omega):=by
  dsimp [P0];rw [q9,hCg _ (by omega)];congr 1
  have h1:=ut (ni0.val+t1) r
  have h2:2*r*((ni0.val+t1) / r)=2*(r*((ni0.val+t1) / r)):=Nat.mul_assoc 2 r _
  rw [show 2*ni0.val+1+2*t1=(2*i1.val+1)+2*r*((ni0.val+t1) / r) by omega,
    nAM,qz (by omega)]
 have zbe:P0[2*t1+1]'(by omega)=C[2*ni1.val]'(by omega):=by
  dsimp [P0];rw [q9,hCg _ (by omega)];congr 1
  have hsum2:(ni0.val+t1+1) % r=ni1.val:=by
   dsimp [ni1];rw [Nat.add_mod (ni0.val+t1) 1 r,zbm,qz (show 1<r by omega)]
  have h1:=ut (ni0.val+t1+1) r
  have h2:2*r*((ni0.val+t1+1) / r)=2*(r*((ni0.val+t1+1) / r)):=Nat.mul_assoc 2 r _
  rw [show 2*ni0.val+1+(2*t1+1)=2*ni1.val+2*r*((ni0.val+t1+1) / r) by omega,
    nAM,qz (by omega)]
 have hloc:∃ (k1:ℕ) (_:k1<r),
   P[2*k1]'(by omega)=C[2*i1.val+1]'(by omega)∧
   P[2*k1+1]'(by omega)=C[2*ni1.val]'(by omega):=by
  by_cases hlt:t1<tj
  · refine ⟨t1,by omega,?_,?_⟩
    · dsimp [P];rw [q7 (by simp [hAl];omega),q7 (by omega)];dsimp [A0];rw [q9,zbf]
    · dsimp [P];rw [q7 (by simp [hAl];omega),q7 (by omega)];dsimp [A0];rw [q9,zbe]
  · refine ⟨t1+1,by omega,?_,?_⟩
    · dsimp [P];rw [kn (by simp [hAl];omega)]
      have zbj:2*(t1+1)-(A0 ++ [z,C[2*ni0.val]'(by omega)]).length=2*t1-2*tj:=by
       simp [hAl];omega
      simp only [zbj,B0,ko];convert zbf using 2;omega
    · dsimp [P];rw [kn (by simp [hAl];omega)]
      have zbj:2*(t1+1)+1-(A0 ++ [z,C[2*ni0.val]'(by omega)]).length=2*t1+1-2*tj:=by
       simp [hAl];omega
      simp only [zbj,B0,ko];convert zbe using 2;omega
 obtain ⟨k1,hk1_lt,hbi,hP_succ_wni1⟩:=hloc
 let P1:=P.take (2*k1+1)
 let P2:=P.drop (2*k1+1)
 have h1l:P1.length=2*k1+1:=by simp [P1,kg];omega
 have h2l:P2.length=2*r-2*k1:=by simp [P2,ke];omega
 have hPeq:P1 ++ P2=P:=tAD _ _
 have hxnp:x∉P:=fun h=>by
  dsimp [P] at h;simp at h
  rcases h with h'|hz'|hw'|h'
  · exact hxC ((kr (2*ni0.val+1) x).mp (kz (kz h')))
  · exact hne_AB x hxA z hzB hz'
  · exact hxC (hw'▸gM _)
  · exact hxC ((kr (2*ni0.val+1) x).mp (kz (kx h')))
 have hC'_p:IP G (x :: (P2.reverse ++ P1)):=
  k2 (w3 (iPR (y4 hPp _)) (uq hPp _)
   (fun u hu1 hu2=>(k9.mp (hPeq.symm▸hPp.1)).2.2 u hu2 u (w9.mp hu1) rfl)
   (fun _ _=>by
    rw [kq,ku];simp only [y9,k3,h2l]
    have h1:P2[2*r-2*k1-1-(2*r-2*k1-1)]'(by omega)=C[2*ni1.val]'(by omega):=by
     dsimp [P2];rw [ko];convert hP_succ_wni1 using 2;omega
    have h2:P1[0]'(by omega)=C[2*ni0.val+1]'(by omega):=by dsimp [P1];rw [q9,hP0]
    rw [h1,h2];exact hwn1_cb ni0))
   (fun h=>by
    simp at h
    rcases h with h'|h'
    · exact hxnp (kx h')
    · exact hxnp (kz h'))
   (fun _=>by
    rw [ku,q7 (by simp [h2l];omega),k3];simp only [h2l]
    dsimp [P2];rw [ko]
    have:P[2*k1+1+(2*r-2*k1-1)]'(by omega)=C[2*i0.val+1]'(by omega):=by
     convert zbi using 2;omega
    rw [this];exact hxb0)
 have hC'l:(x :: (P2.reverse ++ P1)).length=2*(r+1):=by simp [h1l,h2l];omega
 refine ⟨x :: (P2.reverse ++ P1),w4 hC'_p (by omega) ?_,hC'l,?_⟩
 · have hLt:(x :: (P2.reverse ++ P1))[(x :: (P2.reverse ++ P1)).length-1]'(by omega)=C[2*i1.val+1]'(by omega):=by
    rw [← kq (by simp),uh (by intro h;have:=congrArg List.length h;simp [h1l,h2l] at this),ui _ (by intro h;simp [h] at h1l),kq]
    simp only [h1l,P1,q9];convert hbi using 2;omega
   rw [hLt];exact aS hxb1
 · intro u hu
   cases u with
 |zero=>exact ⟨fun _=>hxA,by simp⟩
 |succ u' =>
   by_cases h1:u'<P2.length
   · rw [ud,q7 (by simp [y9];omega),k3]
     dsimp [P2];rw [ko]
     have:=hPr (2*k1+1+(P2.length-1-u')) (by omega)
     exact ⟨fun hp=>this.2 (by omega),fun hp=>this.1 (by omega)⟩
   · rw [ud,kn (by simp [y9];omega)];simp only [y9]
     dsimp [P1];rw [q9]
     have:=hPr (u'-P2.length) (by omega)
     exact ⟨fun hp=>this.2 (by omega),fun hp=>this.1 (by omega)⟩
lemma cSE {V:Type*} [Fintype V] [DecidableEq V] (G:sG V)
  (A B:Finset V) (r k l:ℕ) (hr:2≤r) (hrk:r<k) (hkl:k≤l)
  (hAc:A.card=k) (hdisj:Disjoint A B)
  (hdg:∀ a∈A,l≤dIn G B a)
  (hmx:∀ C':List V,IC G C'→(∃ m:ℕ,C'.length=2*m)→
   (∀ i (hi:i<C'.length),(i % 2=0→C'[i]∈A)∧(i % 2=1→C'[i]∈B))→C'.length≤2*r)
  (CA:Finset V) (hCAs:CA⊆A) (hCA:CA.card=r)
  (x z0:V) (Z1 Z2:Finset V)
  (hxA:x∈A) (hxCA:x∉CA)
  (hz0B:z0∈B) (hZ1c:Z1.card=l-1) (hZ2c:Z2.card=l-1)
  (hZd_:Disjoint Z1 Z2) (hz01:z0∉Z1) (hz02:z0∉Z2) (hZeq:insert z0 (Z1∪Z2)=B)
  (hxN:B.filter (G.Adj x)=insert z0 Z2)
  (hCN:∀ a∈CA,B.filter (G.Adj a)=insert z0 Z1) :
  CSt G A B l:=by
 let X1:=A.filter fun a=>B.filter (G.Adj a)=insert z0 Z1
 let X2:=A.filter fun a=>B.filter (G.Adj a)=insert z0 Z2
 have h12n:insert z0 Z1≠insert z0 Z2:=by
  intro heq
  obtain ⟨z1,hz1⟩:=kf.mp (by omega:0<Z1.card)
  have hm:z1∈insert z0 Z2:=heq▸q2 hz1
  rcases kd.mp hm with rfl|hz2
  · exact hz01 hz1
  · exact dL.mp hZd_ hz1 hz2
 have hXdisj:Disjoint X1 X2:=dL.mpr fun a ha1 ha2=>h12n ((fM ha1).2.symm.trans (fM ha2).2)
 have h1e:X1.Nonempty:=by
  obtain ⟨a,ha⟩:=kf.mp (by omega:0<CA.card)
  exact ⟨a,mF.mpr ⟨hCAs ha,hCN a ha⟩⟩
 have h2e:X2.Nonempty:=⟨x,mF.mpr ⟨hxA,hxN⟩⟩
 have hXe:X1∪X2=A:=um (w8 (ki _ _) (ki _ _)) (fun a haA=>by
  by_cases haCA:a∈CA
  · exact q3 _ (mF.mpr ⟨haA,hCN a haCA⟩)
  · by_cases hax:a=x
    · subst hax;exact q5 _ (mF.mpr ⟨hxA,hxN⟩)
    · have hr_le:r+2≤k:=by
       have hsub:insert a (insert x CA)⊆A:=iSb haA (iSb hxA hCAs)
       have hcd:(insert a (insert x CA)).card=r+2:=by
        rw [kw (by simp [hax,haCA]),kw hxCA,hCA]
       have:=kk hsub;omega
      by_cases h1:(Z1.filter (G.Adj a)).Nonempty
      · by_cases h2:(Z2.filter (G.Adj a)).Nonempty
        · exfalso
          obtain ⟨z1,hz1f⟩:=h1;obtain ⟨z2,hz2f⟩:=h2
          obtain ⟨hz1Z,ha_z1⟩:=fM hz1f;obtain ⟨hz2Z,ha_z2⟩:=fM hz2f
          have hz1B:z1∈B:=hZeq▸q2 (q3 _ hz1Z)
          have hz2B:z2∈B:=hZeq▸q2 (q5 _ hz2Z)
          have hxz:G.Adj x z2:=(fM (hxN.symm▸q2 hz2Z:z2∈B.filter (G.Adj x))).2
          have hxz0:G.Adj x z0:=(fM (hxN.symm▸kl z0 Z2:z0∈B.filter (G.Adj x))).2
          obtain ⟨U1,hU1s,hU1c⟩:=kv (show r-1≤(Z1.erase z1).card by rw [cEr hz1Z];omega)
          let L1:=CA.toList
          let L2:=U1.toList ++ [z1]
          have hL1:L1.length=r:=by simp [L1,q4,hCA]
          have hL2l:L2.length=r:=by simp [L2,kt,q4,hU1c];omega
          have h1n:L1.Nodup:=km CA
          have h2nd:L2.Nodup:=k9.mpr ⟨km U1,nSg z1,fun u hu1 v hv2 he=>by
           rw [mLSg] at hv2;exact (eM (hU1s (tM hu1))).1 (he.trans hv2)⟩
          have h2Z:∀ u∈L2,u∈Z1:=fun u hu=>by
           simp [L2] at hu;rcases hu with h|rfl
           · exact fE (hU1s h)
           · exact hz1Z
          have zbx:∀ u∈A,∀ v∈B,u≠v:=fun u hu v hv he=>dL.mp hdisj hu (he▸hv)
          let Palt:=List.ofFn fun t:Fin (2*r) =>
           if h:t.val % 2=0 then L1[t.val / 2]'(by omega) else L2[t.val / 2]'(by omega)
          have hPa:IP G Palt:=by
           refine ⟨nOF.mpr fun p q hpq=>?_,fun t ht=>?_⟩
           · ext
             by_cases hp:p.val % 2=0 <;> by_cases hq:q.val % 2=0 <;>
              simp only [hp,hq,↓reduceDIte] at hpq
             · have:=congrArg Fin.val (nIF (n:=r) h1n (a:=⟨p.val / 2,by omega⟩) (b:=⟨q.val / 2,by omega⟩) (by omega) (by omega) hpq);dsimp at this;omega
             · exact absurd hpq (zbx _ (hCAs (tM (gM _))) _ (hZeq▸q2 (q3 _ (h2Z _ (gM _)))))
             · exact absurd hpq.symm (zbx _ (hCAs (tM (gM _))) _ (hZeq▸q2 (q3 _ (h2Z _ (gM _)))))
             · have:=congrArg Fin.val (nIF (n:=r) h2nd (a:=⟨p.val / 2,by omega⟩) (b:=⟨q.val / 2,by omega⟩) (by omega) (by omega) hpq);dsimp at this;omega
           · simp only [Palt,lFn] at ht;rw [ul,ul]
             by_cases he:t % 2=0
             · have hne:¬ ((t+1) % 2=0):=by omega
               simp only [he,hne,↓reduceDIte]
               exact (fM ((hCN _ (tM (gM _))).symm▸q2 (h2Z _ (gM _)))).2
             · have he':(t+1) % 2=0:=by omega
               simp only [he,he',↓reduceDIte]
               exact aS (fM ((hCN _ (tM (gM _))).symm▸q2 (h2Z _ (gM _)))).2
          have hPlt:Palt.length=2*r:=by simp [Palt]
          have hP0_:Palt[0]'(by omega)∈CA:=by dsimp [Palt];rw [ul];simp;exact tM (gM _)
          have hPl_:Palt[2*r-1]'(by omega)=z1:=by
           dsimp [Palt];rw [ul];simp [show (2*r-1) % 2=1 by omega]
           dsimp [L2];rw [kn (by simp [q4,hU1c];omega)];simp [q4,hU1c]
          have hPm_:∀ u∈Palt,u∈CA∨u∈Z1:=fun u hu=>by
           obtain ⟨t,rfl⟩:=mFn.mp hu
           split_ifs
           · exact Or.inl (tM (gM _))
           · exact Or.inr (h2Z _ (gM _))
          have h4nd:([a,z2,x,z0]:List V).Nodup:=by
           have hz20:z2≠z0:=fun h=>hz02 (h▸hz2Z)
           simp [zbx a haA z2 hz2B,hax,zbx a haA z0 hz0B,
              (zbx x hxA z2 hz2B).symm,hz20,zbx x hxA z0 hz0B]
          have h4p:IP G [a,z2,x,z0]:=⟨h4nd,fun t ht=>match t with
          |0=>ha_z2|1=>aS hxz|2=>hxz0|_+3=>by simp only [k8,y7] at ht;omega⟩
          have hCp:IP G ([a,z2,x,z0] ++ Palt):=
           w3 h4p hPa
            (fun u hu1 hu2=>by
             rcases hPm_ u hu2 with huCA|huZ1
             · simp at hu1;rcases hu1 with h|h|h|h
               · exact haCA (h▸huCA)
               · exact zbx _ (hCAs huCA) z2 hz2B h
               · exact hxCA (h▸huCA)
               · exact zbx _ (hCAs huCA) z0 hz0B h
             · simp at hu1;rcases hu1 with h|h|h|h
               · exact zbx a haA u (hZeq▸q2 (q3 _ huZ1)) h.symm
               · exact dL.mp hZd_ huZ1 (h▸hz2Z)
               · exact zbx x hxA u (hZeq▸q2 (q3 _ huZ1)) h.symm
               · exact hz01 (h▸huZ1))
            (fun _ _=>by
             rw [kq,ku]
             exact aS (fM ((hCN _ hP0_).symm▸kl z0 Z1)).2)
          let C':=[a,z2,x,z0] ++ Palt
          have hC'l:C'.length=2*(r+2):=by simp [C',hPlt];omega
          have hC'c:IC G C':=w4 hCp (by omega) (by
           have hl:C'[C'.length-1]'(by omega)=z1:=
            calc C'[C'.length-1]'(by omega)=C'[(2*r-1)+4]'(by omega):=by congr 1;omega
            _=Palt[2*r-1]'(by omega):=rfl
            _=z1:=hPl_
           rw [hl];exact aS ha_z1)
          have hC'par:∀ (t:ℕ) (ht:t<C'.length),(t % 2=0→C'[t]∈A)∧(t % 2=1→C'[t]∈B):=by
           intro t ht
           by_cases hlt:t<4
           · rcases (show t=0∨t=1∨t=2∨t=3 by omega) with rfl|rfl|rfl|rfl <;>
              simp [C',haA,hz2B,hxA,hz0B]
           · have hCt:C'[t]'ht=Palt[t-4]'(by omega):=by
              obtain ⟨s,rfl⟩:∃ s,t=s+4:=⟨t-4,by omega⟩;rfl
             rw [hCt];dsimp [Palt];rw [ul];dsimp only
             constructor
             · intro hp;have he:(t-4) % 2=0:=by omega
               simp only [he,↓reduceDIte];exact hCAs (tM (gM _))
             · intro hp;have hne:¬ ((t-4) % 2=0):=by omega
               simp only [hne,↓reduceDIte];exact hZeq▸q2 (q3 _ (h2Z _ (gM _)))
          have:=hmx C' hC'c ⟨r+2,hC'l⟩ hC'par;omega
        · have hsub:B.filter (G.Adj a)⊆insert z0 Z1:=fun v hv=>by
           obtain ⟨hvB,hva⟩:=fM hv
           rw [← hZeq] at hvB;rcases kd.mp hvB with hz'|hv12
           · rw [hz'];exact kl z0 Z1
           · rcases mU.mp hv12 with hv1|hv2
             · exact q2 hv1
             · exact absurd ⟨v,mF.mpr ⟨hv2,hva⟩⟩ h2
          have hc:(insert z0 Z1).card=l:=by rw [kw hz01,hZ1c];omega
          have hd':=hdg a haA;dsimp [dIn] at hd'
          exact q3 _ (mF.mpr ⟨haA,eSC hsub (by omega)⟩)
      · have hsub:B.filter (G.Adj a)⊆insert z0 Z2:=fun v hv=>by
         obtain ⟨hvB,hva⟩:=fM hv
         rw [← hZeq] at hvB;rcases kd.mp hvB with hz'|hv12
         · rw [hz'];exact kl z0 Z2
         · rcases mU.mp hv12 with hv1|hv2
           · exact absurd ⟨v,mF.mpr ⟨hv1,hva⟩⟩ h1
           · exact q2 hv2
        have hc:(insert z0 Z2).card=l:=by rw [kw hz02,hZ2c];omega
        have hd':=hdg a haA;dsimp [dIn] at hd'
        exact q5 _ (mF.mpr ⟨haA,eSC hsub (by omega)⟩))
 exact ⟨z0,Z1,Z2,X1,X2,hz0B,hZ1c,hZ2c,hZd_,hz01,hz02,hZeq,
  h1e,h2e,hXdisj,hXe,fun a ha=>(fM ha).2,fun a ha=>(fM ha).2⟩
set_option maxHeartbeats 800000 in
lemma jBD {V:Type*} [Fintype V] [DecidableEq V] (G:sG V)
  (A B:Finset V) (k l:ℕ) (e:Disjoint A B)
  (hk:2≤k) (hkl:k≤l) (hAc:A.card=k) (hBc:B.card≤2*l-1) (h3:3≤k∨B.card≤2*l-2)
  (q:∀ a∈A,l≤dIn G B a) :
  (∃ C:List V,IC G C∧C.length=2*k∧
   ∀ (i:ℕ) (hi:i<C.length),(i % 2=0→C[i]∈A)∧(i % 2=1→C[i]∈B))∨
  CSt G A B l∨
  CMt G A B k l:=by
 let za:List V→Prop:=fun C =>
  IC G C ∧ ∃ m:ℕ, 2 ≤ m ∧ C.length = 2*m ∧
   ∀ (i:ℕ) (hi:i<C.length),(i%2=0→C[i]∈A)∧(i%2=1→C[i]∈B)
 have zb:∀ a∈A,∀ b∈B,a≠b:=fun a ha b hb he=>dL.mp e ha (he▸hb)
 have zc:∀ C,za C→C.length / 2≤A.card:=fun C ⟨hC,m,_,hml,hma⟩=>by
  let img:=(univ:Finset (Fin m)).image fun j=>C[2*j.val]'(by omega)
  have hc:img.card=m:=by
   rw [w6]
   · simp
   · intro a b hab;have:=q6 ((nI hC.2.1) (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨2*b.val,by omega⟩) hab);dsimp at this;ext;omega
  have zd:img⊆A:=fun x hx=>by obtain ⟨j,_,rfl⟩:=mI.mp hx;exact (hma _ (by omega)).1 (by omega)
  have:=kk zd;omega
 have ze:∃ C,za C:=by
  by_contra hno
  obtain ⟨a1,ha1⟩:=kf.mp (by omega:0<A.card)
  obtain ⟨a2,ha2e⟩:=kf.mp (by rw [cEr ha1];omega:0<(A.erase a1).card)
  have ha2:=fE ha2e;have h12:a1≠a2:=(eM ha2e).1.symm
  have hle1:∀ u∈A,∀ v∈A,u≠v→(B.filter fun b=>G.Adj u b∧G.Adj v b).card≤1:=by
   intro u hu v hv huv;by_contra hc
   obtain ⟨b1,hb1,b2,hb2,hbne⟩:=oLC.mp (by omega:1<(B.filter fun b=>G.Adj u b∧G.Adj v b).card)
   have ⟨hb1B,hu1,hv1⟩:=fM hb1;have ⟨hb2B,hu2,hv2⟩:=fM hb2
   exact hno ⟨[u,b1,v,b2],⟨by simp,by simp [huv,hbne,zb _ hu _ hb1B,zb _ hu _ hb2B,zb _ hv _ hb1B,zb _ hv _ hb2B,(zb _ hv _ hb1B).symm],
    fun i hi=>match i with |0=>hu1|1=>aS hv1|2=>hv2|3=>by simpa using aS hu2|_+4=>by simp only [k8,y7] at hi;omega⟩,
    2,le_rfl,rfl,fun i hi=>match i with
     |0=>⟨fun _=>hu,by simp⟩|1=>⟨by simp,fun _=>hb1B⟩
     |2=>⟨fun _=>hv,by simp⟩|3=>⟨by simp,fun _=>hb2B⟩|_+4=>by simp only [k8,y7] at hi;omega⟩
  have h12c:=y5 (B.filter (G.Adj a1)) (B.filter (G.Adj a2))
  have h12i:B.filter (G.Adj a1)∩B.filter (G.Adj a2)=B.filter fun b=>G.Adj a1 b∧G.Adj a2 b:=by ext z;simp only [ks,mF];tauto
  have h12u:=kk (w8 (ki _ _) (ki _ _):B.filter (G.Adj a1)∪B.filter (G.Adj a2)⊆B)
  have :=hle1 a1 ha1 a2 ha2 h12;rw [h12i] at h12c;have :=q a1 ha1;have :=q a2 ha2;dsimp [dIn] at *
  have hk3:3≤k:=by rcases h3 with h|h <;> [exact h;omega]
  obtain ⟨a3,ha3e⟩:=kf.mp (by rw [cEr (mE.mpr ⟨Ne.symm h12,ha2⟩),cEr ha1];omega:0<((A.erase a1).erase a2).card)
  have ha3:=fE (fE ha3e);have h23:a2≠a3:=(eM ha3e).1.symm;have h13:a1≠a3:=(eM (fE ha3e)).1.symm
  have hun:B.filter (G.Adj a1)∪B.filter (G.Adj a2)=B:=eSC (w8 (ki _ _) (ki _ _)) (by omega)
  have hs3:B.filter (G.Adj a3)⊆(B.filter fun b=>G.Adj a3 b∧G.Adj a1 b)∪(B.filter fun b=>G.Adj a3 b∧G.Adj a2 b):=fun b hb=>by
   obtain ⟨hbB,ha3b⟩:=fM hb
   rcases mU.mp (hun.symm▸hbB) with h1|h2
   · exact q3 _ (mF.mpr ⟨hbB,ha3b,(fM h1).2⟩)
   · exact q5 _ (mF.mpr ⟨hbB,ha3b,(fM h2).2⟩)
  have hc3:=(kk hs3).trans (cUL _ _)
  have :=hle1 a3 ha3 a1 ha1 h13.symm;have :=hle1 a3 ha3 a2 ha2 h23.symm;have :=q a3 ha3;dsimp [dIn] at *;omega

 let zg:=(Finset.Icc 2 A.card).filter fun r=>∃ C,za C∧C.length=2*r
 obtain ⟨C0,hC0⟩:=ze;obtain ⟨r0,hr0_ge,hC0l,_⟩:=hC0.2
 have zh:zg.Nonempty:=⟨r0,mF.mpr ⟨mIc.mpr ⟨hr0_ge,by have:=zc C0 hC0;omega⟩,C0,hC0,hC0l⟩⟩
 let r:=zg.max' zh
 obtain ⟨hrI,C,hC,hClen⟩:=fM (Finset.max'_mem zg zh)
 change C.length=2*r at hClen
 have zi:2≤r:=(mIc.mp hrI).1;have zj:r≤A.card:=(mIc.mp hrI).2
 have zk:∀ i (hi:i<C.length),(i % 2=0→C[i]∈A)∧(i % 2=1→C[i]∈B):=by obtain ⟨_,_,_,ha⟩:=hC.2;exact ha
 by_cases hdone:r=k
 · exact Or.inl ⟨C,hC.1,by omega,zk⟩
 have zl:∀ C',za C'→C'.length≤2*r:=fun C' hC'=>by
  obtain ⟨m,ye,hml,_⟩:=hC'.2
  have:=Finset.le_max' zg m (mF.mpr ⟨mIc.mpr ⟨ye,by have:=zc C' hC';omega⟩,C',hC',hml⟩);omega
 have hmx:∀ C':List V,IC G C'→(∃ m:ℕ,C'.length=2*m)→
   (∀ i (hi:i<C'.length),(i % 2=0→C'[i]∈A)∧(i % 2=1→C'[i]∈B))→C'.length≤2*r:=fun C' hC' ⟨m,hm⟩ hma=>by
  by_cases hm2 : (2 : ℕ) ≤ m
  · exact zl C' ⟨hC',m,hm2,hm,hma⟩
  · omega
 let w:Fin r→V:=fun i=>C[2*i.val]'(by omega)
 let b:Fin r→V:=fun i=>C[2*i.val+1]'(by omega)
 have zm:∀ i,w i∈A:=fun i=>(zk _ (by omega)).1 (by omega)
 have zn:∀ i,b i∈B:=fun i=>(zk _ (by omega)).2 (by omega)
 have zo:=nI hC.1.2.1;let CA:Finset V:=univ.image w;let CB:Finset V:=univ.image b
 have zp:CA.card=r:=by
  rw [w6]
  · simp
  · intro i j he;ext;have:=q6 (zo (a₁:=⟨2*i.val,by omega⟩) (a₂:=⟨2*j.val,by omega⟩) he);dsimp at this;omega
 have zq:CB.card=r:=by
  rw [w6]
  · simp
  · intro i j he;ext;have:=q6 (zo (a₁:=⟨2*i.val+1,by omega⟩) (a₂:=⟨2*j.val+1,by omega⟩) he);dsimp at this;omega
 have hCAs:CA⊆A:=fun a ha=>by obtain ⟨i,_,rfl⟩:=mI.mp ha;exact zm i
 have hBs:CB⊆B:=fun v hv=>by obtain ⟨i,_,rfl⟩:=mI.mp hv;exact zn i
 obtain ⟨x,hx⟩:=kf.mp (by have:=ky hCAs;omega:0<(A\CA).card)
 have ⟨hxA,hxCA⟩:=sM hx
 have zr:x∉C:=fun h=>by
  obtain ⟨i,hi,rfl⟩:=k0 h
  by_cases he:i % 2=0
  · exact hxCA (mI.mpr ⟨⟨i / 2,by omega⟩,mUv _,by simp [w];congr 1;omega⟩)
  · exact zb _ hxA _ ((zk i hi).2 (by omega)) rfl
 let B':=B\CB
 have zs:B'.card=B.card-r:=by rw [ky hBs,zq]
 have zt:∀ y∈B',y∉C:=fun y hy hm=>by
  obtain ⟨j,hj,he⟩:=k0 hm
  by_cases hp:j % 2=0
  · exact zb _ ((zk j hj).1 hp) y (sM hy).1 he
  · exact (sM hy).2 (mI.mpr ⟨⟨j / 2,by omega⟩,mUv _,by dsimp [b];rw [← he];congr 1;omega⟩)
 let Nx:=B'.filter (G.Adj x);let N:Fin r→Finset V:=fun i=>B'.filter (G.Adj (w i))
 let I:Finset (Fin r):=univ.filter fun i=>G.Adj x (b i)
 set s:=I.card
 let nxt:Fin r→Fin r:=fun i=>⟨(i.val+1) % r,nLt _ (by omega)⟩
 have hni:fI nxt:=fun a b hab=>by
  ext;have:=q6 hab;dsimp [nxt] at this
  by_cases ha:a.val+1=r <;> by_cases hb:b.val+1=r
  · omega
  · rw [ha,kh,qz (by omega)] at this;omega
  · rw [hb,kh,qz (by omega)] at this;omega
  · rw [qz (by omega),qz (by omega)] at this;omega
 have hNs:Nx.card+s=dIn G B x:=by
  have h1:B.filter (G.Adj x)=Nx∪I.image b:=by
   ext y;simp only [mU,mF,Nx,B',mS,I,mI,mUv,true_and]
   constructor
   · rintro ⟨hyB,ha⟩
     by_cases hc:y∈CB
     · obtain ⟨i,_,rfl⟩:=mI.mp hc;exact Or.inr ⟨i,ha,rfl⟩
     · exact Or.inl ⟨⟨hyB,hc⟩,ha⟩
   · rintro (⟨⟨hyB,_⟩,ha⟩|⟨i,ha,rfl⟩)
     · exact ⟨hyB,ha⟩
     · exact ⟨zn i,ha⟩
  have h2:Disjoint Nx (I.image b):=dL.mpr fun y hy1 hy2=>by
   obtain ⟨i,_,rfl⟩:=mI.mp hy2;exact (sM (fM hy1).1).2 (mI.mpr ⟨i,mUv _,rfl⟩)
  have h3:(I.image b).card=s:=by
   rw [w6];intro a b hab;ext
   have:=q6 (zo (a₁:=⟨2*a.val+1,by omega⟩) (a₂:=⟨2*b.val+1,by omega⟩) hab);dsimp at this;omega
  dsimp [dIn];rw [h1,k6 h2,h3]
 have zu:l-s≤Nx.card:=by have:=q x hxA;omega
 have zv:∀ i:Fin r,l-r≤(N i).card:=fun i=>by
  have h1:=dDG G B CB (w i);rw [zq] at h1;have h2:=q (w i) (zm i);dsimp [N,B',dIn] at h1 h2 ⊢;omega
 have hcE:∀ i:Fin r,(N i).card=l-r→∀ t:Fin r,G.Adj (w i) (b t):=fun i hcard t=>by
  have hsub:B.filter (G.Adj (w i))⊆N i∪CB.filter (G.Adj (w i)):=fun v hv=>by
   obtain ⟨hvB,hva⟩:=fM hv
   by_cases hvC:v∈CB
   · exact q5 _ (mF.mpr ⟨hvC,hva⟩)
   · exact q3 _ (mF.mpr ⟨mS.mpr ⟨hvB,hvC⟩,hva⟩)
  have hc:=(kk hsub).trans (cUL _ _);have:=q (w i) (zm i);dsimp [dIn] at this
  have heq:CB.filter (G.Adj (w i))=CB:=eSC (ki _ _) (by rw [zq];omega)
  exact (fM (heq.symm▸mI.mpr ⟨t,mUv _,rfl⟩:b t∈CB.filter (G.Adj (w i)))).2
 have zw:∀ (C0:List V) (y:V),IC G C0→∀ (hC0l:C0.length=2*r),(∀ z,z∈C0↔z∈C)→
   (∀ t (ht:t<C0.length),(t % 2=0→C0[t]∈B)∧(t % 2=1→C0[t]∈A))→
   y∈B'→G.Adj x y→G.Adj x (C0[0]'(by omega))→G.Adj (C0[2*r-1]'(by omega)) y→False:=by
  intro C0 y hC0 hC0l hC0m hC0a xg hxy hx0 hly
  let C':=x :: (C0 ++ [y])
  have zx:IP G C':=k2
   (iPN (by simpa using kp hC0 le_rfl) (fun h=>zt y xg ((hC0m y).mp h))
    (fun _=>by rw [kq];simpa [hC0l] using hly))
   (fun h=>by
     simp at h
     rcases h with h'|h'
     · exact zr ((hC0m x).mp h')
     · exact zb _ hxA y (sM xg).1 h')
   (fun _=>by rw [ku,q7 (by omega)];exact hx0)
  have zy:C'.length=2*(r+1):=by simp [C',hC0l];omega
  have:=zl C' ⟨w4 zx (by omega) (by
   have hl:C'[C'.length-1]'(by omega)=y:=by dsimp [C'];simp [hC0l]
   rw [hl];exact aS hxy),r+1,by omega,zy,fun t ht=>by
   cases t with
  |zero=>exact ⟨fun _=>hxA,by simp⟩
  |succ t' =>
    dsimp [C'];by_cases hlt:t'<C0.length
    · rw [q7 hlt];exact ⟨fun hp=>(hC0a t' hlt).2 (by omega),fun hp=>(hC0a t' hlt).1 (by omega)⟩
    · rw [kn (by omega)];simp [show t'-C0.length=0 by omega,gCZ]
      exact ⟨fun hp=>by omega,fun _=>(sM xg).1⟩⟩;omega
 have zz:∀ (rot:ℕ) (rv:Bool),
   let xa:=C.drop (rot % C.length) ++ C.take (rot % C.length);let Cr:=if rv then xa.reverse else xa;
   IC G Cr∧Cr.length=2*r∧(∀ z,z∈Cr↔z∈C)∧
   (rot % 2=1→ rv=false→∀ t (ht:t<Cr.length),(t % 2=0→Cr[t]∈B)∧(t % 2=1→Cr[t]∈A))∧
   (rot % 2=0→ rv=true→∀ t (ht:t<Cr.length),(t % 2=0→Cr[t]∈B)∧(t % 2=1→Cr[t]∈A)):=by
  intro rot rv xa Cr
  have xb:IC G xa:=uc hC.1 rot
  have xc:xa.length=2*r:=by dsimp [xa];simp [kt,ke,kg];omega
  refine ⟨by dsimp [Cr];split_ifs <;> [exact iCRv xb;exact xb],
   by dsimp [Cr];split_ifs <;> simp [xc],
   fun z=>by dsimp [Cr];split_ifs <;> [exact w9.trans (kr rot z);exact kr rot z],
   fun hp hr t ht=>by
    subst hr;dsimp [Cr,xa] at ht ⊢;have xd:t<C.length:=by rw [hClen,← xc];exact ht
    rw [kc rot t (by omega) xd];simp only [hClen]
    have xe:((rot+t) % (2*r)) % 2=(rot+t) % 2:=uu _ (dvd_mul_right 2 r)
    have xf:(rot+t) % (2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
    exact ⟨fun he=>(zk _ xf).2 (by omega),fun ho=>(zk _ xf).1 (by omega)⟩,
   fun hp hr t ht=>by
    subst hr;dsimp [Cr] at ht ⊢;rw [y9] at ht;simp only [k3,xc];dsimp [xa]
    rw [kc rot (2*r-1-t) (by omega) (by omega)];simp only [hClen]
    have xe:((rot+(2*r-1-t)) % (2*r)) % 2=(rot+(2*r-1-t)) % 2:=uu _ (dvd_mul_right 2 r)
    have xf:(rot+(2*r-1-t)) % (2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
    exact ⟨fun he=>(zk _ xf).2 (by omega),fun ho=>(zk _ xf).1 (by omega)⟩⟩
 by_cases hs0:s=0
 · have h0ne:∀ (i0:Fin r) (y z:V),
    y∈Nx∩N i0→z∈Nx∩N (nxt i0)→y≠z→False:=fun i0 y z hy hz hne=>by
    let i1:=nxt i0
    have ⟨hyNx,hyN0⟩:=ks.mp hy;have ⟨hzNx,hzN1⟩:=ks.mp hz
    have xg:=(fM hyNx).1;have xh:=(fM hzNx).1
    let Cr:=C.drop ((2*i1.val) % C.length) ++ C.take ((2*i1.val) % C.length)
    have xi:IC G Cr:=uc hC.1 (2*i1.val);have xj:Cr.length=2*r:=by dsimp [Cr];simp [kt,ke,kg];omega
    let xk:=Cr.take (2*r-1);have xl:xk.length=2*r-1:=by simp [xk,kg];omega
    have h0:xk[0]'(by omega)=w i1:=by
     dsimp [xk,Cr,w];rw [q9,kc _ _ (by omega) (by omega)];simp only [hClen,uv]
     congr 1;exact qz (by omega)
    have hl:xk[2*r-2]'(by omega)=w i0:=by
     dsimp [xk,Cr,w,i1,nxt];rw [q9,kc _ _ (by omega) (by omega)];simp only [hClen]
     congr 1;by_cases hwr:i0.val+1=r
     · rw [hwr,kh];simp only [Nat.mul_zero,Nat.zero_add];rw [qz (show 2*r-2<2*r by omega)];omega
     · have hi0:=i0.isLt
       rw [qz (show i0.val+1<r by omega),show 2*(i0.val+1)+(2*r-2)=2*i0.val+2*r by omega,kj,qz (show 2*i0.val<2*r by omega)]
    have xm:IP G [y,x,z]:=⟨by simp [(zb _ hxA y (sM xg).1).symm,zb _ hxA z (sM xh).1,hne],
     fun j hj=>match j with |0=>aS (fM hyNx).2|1=>(fM hzNx).2|_+2=>by simp only [k8,y7] at hj;omega⟩
    let C':=xk ++ [y,x,z]
    have zx:IP G C':=w3 (kp xi (by omega)) xm
     (fun u hu ht=>by
      have hm:=(kr (2*i1.val) u).mp (kz hu);simp at ht
      rcases ht with rfl|rfl|rfl <;> [exact zt u xg hm;exact zr hm;exact zt u xh hm])
     (fun _ _=>by rw [kq];simp [xl,show 2*r-1-1=2*r-2 by omega,hl,List.head_cons];exact (fM hyN0).2)
    have zy:C'.length=2*(r+1):=by simp [C',xl];omega
    have:=zl C' ⟨w4 zx (by omega) (by
     rw [show C'[C'.length-1]'(by omega)=z by rw [← kq (by simp [C'])];simp [C'],q7 (by omega),h0]
     exact aS (fM hzN1).2),r+1,by omega,zy,fun t ht=>by
     dsimp [C'];by_cases h1:t<xk.length
     · rw [q7 h1];dsimp [xk,Cr];rw [q9,kc _ _ (by omega) (by omega)]
       have xe:((2*i1.val+t) % C.length) % 2=(2*i1.val+t) % 2:=uu _ (hClen ▸ dvd_mul_right 2 r)
       have xf:(2*i1.val+t) % C.length<C.length:=nLt _ (by omega)
       exact ⟨fun hp=>(zk _ xf).1 (by omega),fun hp=>(zk _ xf).2 (by omega)⟩
     · rw [kn (by omega)]
       rcases (show t-xk.length=0∨t-xk.length=1∨t-xk.length=2 by omega) with h|h|h <;>
        simp [h,hxA,(sM xg).1,(sM xh).1] <;> omega⟩;omega
   have hge1:∀ i:Fin r,1≤(Nx∩N i).card:=fun i=>by
    have h1:=y5 Nx (N i);have h2:=kk (w8 (ki _ _) (ki _ _):Nx∪N i⊆B');have:=zv i;omega
   have hux:∀ i:Fin r,∃ z:V,Nx∩N i={z}:=fun i=>by
    by_cases h2:2≤(Nx∩N i).card
    · exfalso
      obtain ⟨y1,hy1,y2,hy2,hne12⟩:=oLC.mp (show 1<(Nx∩N i).card by omega)
      let ip:Fin r:=⟨(i.val+r-1) % r,nLt _ (by omega)⟩
      have zcz:nxt ip=i:=Fin.ext (fPN zi i)
      obtain ⟨y0,hy0⟩:=kf.mp (hge1 ip)
      by_cases he:y0=y1
      · exact h0ne ip y0 y2 hy0 (zcz▸hy2) (he▸hne12)
      · exact h0ne ip y0 y1 hy0 (zcz▸hy1) he
    · obtain ⟨z,hz⟩:=kf.mp (hge1 i)
      refine ⟨z,(eSC (uz.mpr hz) (by rw [cSg];omega)).symm⟩
   have hBe:B.card=2*l-1:=by have i0:Fin r:=⟨0,by omega⟩;obtain ⟨z,hz⟩:=hux i0;have h1:=y5 Nx (N i0);have h2:=kk (w8 (ki _ _) (ki _ _):Nx∪N i0⊆B');rw [hz,cSg] at h1;have :=zv i0;omega
   have hNc:Nx.card=l:=by
    have i0:Fin r:=⟨0,by omega⟩
    obtain ⟨z,hz⟩:=hux i0
    have h1:=y5 Nx (N i0);have h2:=kk (w8 (ki _ _) (ki _ _):Nx∪N i0⊆B')
    rw [hz,cSg] at h1;have:=zv i0;omega
   have hNd:∀ i:Fin r,(N i).card=l-r:=fun i=>by
    obtain ⟨z,hz⟩:=hux i
    have h1:=y5 Nx (N i);have h2:=kk (w8 (ki _ _) (ki _ _):Nx∪N i⊆B')
    rw [hz,cSg] at h1;have:=zv i;omega
   have hNi:∀ i:Fin r,∃ z∈Nx,Nx∩N i={z}∧N i=insert z (B'\Nx):=fun i=>by
    obtain ⟨z,hz⟩:=hux i
    have hzm:z∈Nx∩N i:=hz.symm▸w0.mpr rfl
    refine ⟨z,(ks.mp hzm).1,hz,?_⟩
    have hun:Nx∪N i=B':=eSC (w8 (ki _ _) (ki _ _)) (by
     have h1:=y5 Nx (N i);rw [hz,cSg,hNc,hNd i] at h1;omega)
    have hsub:insert z (B'\Nx)⊆N i:=iSb (ks.mp hzm).2 fun u hu=>by
     obtain ⟨huB',huNx⟩:=sM hu
     rcases mU.mp (hun.symm▸huB') with h|h <;> [exact absurd h huNx;exact h]
    have zcy:z∉B'\Nx:=fun h=>(sM h).2 (ks.mp hzm).1
    exact (eSC hsub (by rw [kw zcy,ky (ki _ _),zs,hBe,hNc,hNd i];omega)).symm
   obtain ⟨z0,hzN,h0q,_⟩:=hNi ⟨0,by omega⟩
   have zcw:∀ m:ℕ,(hm:m<r)→Nx∩N ⟨m,hm⟩={z0}:=by
    intro m;induction m with
   |zero=>intro hm;exact h0q
   |succ m ih =>
     intro hm
     have zch:=ih (by omega)
     obtain ⟨z',_,hzq,_⟩:=hNi ⟨m+1,hm⟩
     have hnxt:nxt ⟨m,by omega⟩=⟨m+1,hm⟩:=by ext;dsimp [nxt];exact qz hm
     by_cases he:z0=z'
     · rw [← he] at hzq;exact hzq
     · exfalso
       exact h0ne ⟨m,by omega⟩ z0 z' (zch.symm▸w0.mpr rfl)
        (hnxt▸hzq.symm▸w0.mpr rfl) he
   have hz0B:z0∈B:=(sM (fM hzN).1).1
   let Z1:=CB∪(B'\Nx)
   let Z2:=Nx.erase z0
   have hCBd:Disjoint CB (B'\Nx):=dL.mpr fun v hv1 hv2=>(sM (sM hv2).1).2 hv1
   have hZ1c:Z1.card=l-1:=by
    dsimp [Z1];rw [k6 hCBd,zq,ky (ki _ _),zs,hBe,hNc];omega
   have hZ2c:Z2.card=l-1:=by dsimp [Z2];rw [cEr hzN,hNc]
   have hZd_:Disjoint Z1 Z2:=dL.mpr fun v hv1 hv2=>by
    have hvNx:=fE hv2
    rcases mU.mp hv1 with h|h
    · exact (sM (fM hvNx).1).2 h
    · exact (sM h).2 hvNx
   have hz01:z0∉Z1:=fun h=>by
    rcases mU.mp h with h1|h2
    · exact (sM (fM hzN).1).2 h1
    · exact (sM h2).2 hzN
   have hz02:z0∉Z2:=nME z0 Nx
   have hZeq:insert z0 (Z1∪Z2)=B:=by
    ext v;simp only [kd,mU,Z1,Z2,mE,mS,B']
    constructor
    · rintro (rfl|(hvC|⟨⟨hvB,_⟩,_⟩)|⟨_,hvNx⟩)
      · exact hz0B
      · exact hBs hvC
      · exact hvB
      · exact (sM (fM hvNx).1).1
    · intro hvB
      by_cases hvz:v=z0
      · exact Or.inl hvz
      · by_cases hvC:v∈CB
        · exact Or.inr (Or.inl (Or.inl hvC))
        · by_cases hvNx:v∈Nx
          · exact Or.inr (Or.inr ⟨hvz,hvNx⟩)
          · exact Or.inr (Or.inl (Or.inr ⟨⟨hvB,hvC⟩,hvNx⟩))
   have hxN:B.filter (G.Adj x)=insert z0 Z2:=by
    have hNx_eq':B.filter (G.Adj x)=Nx:=by
     have:=hNs;rw [hs0,uv] at this;dsimp [dIn] at this
     have hsub:Nx⊆B.filter (G.Adj x):=fun v hv=>mF.mpr ⟨(sM (fM hv).1).1,(fM hv).2⟩
     exact (eSC hsub (by omega)).symm
    rw [hNx_eq'];dsimp [Z2];rw [Finset.insert_erase hzN]
   have hCN:∀ a∈CA,B.filter (G.Adj a)=insert z0 Z1:=fun a ha=>by
    obtain ⟨i,_,rfl⟩:=mI.mp ha
    obtain ⟨z',_,hzeq,hNieq⟩:=hNi i
    have hzz:z'=z0:=w0.mp (zcw i.val i.isLt▸hzeq.symm▸w0.mpr rfl)
    subst hzz
    have hca:=hcE i (hNd i)
    ext v;simp only [mF,kd,mU,Z1,mS,B']
    constructor
    · rintro ⟨hvB,hva⟩
      by_cases hvC:v∈CB
      · exact Or.inr (Or.inl hvC)
      · have hvNi:v∈N i:=mF.mpr ⟨mS.mpr ⟨hvB,hvC⟩,hva⟩
        rw [hNieq] at hvNi;rcases kd.mp hvNi with rfl|hv'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by simpa [B',mS] using hv'))
    · rintro (rfl|hvC|⟨⟨hvB,hvC⟩,hvNx⟩)
      · exact ⟨hz0B,(fM (ks.mp (hzeq.symm▸w0.mpr rfl)).2).2⟩
      · obtain ⟨t,_,rfl⟩:=mI.mp hvC;exact ⟨zn t,hca t⟩
      · exact ⟨hvB,(fM (hNieq.symm▸q2 (mS.mpr ⟨mS.mpr ⟨hvB,hvC⟩,hvNx⟩):v∈N i)).2⟩
   exact Or.inr (Or.inl (cSE G A B r k l zi (by omega) hkl hAc e q hmx
    CA hCAs zp x z0 Z1 Z2 hxA hxCA hz0B hZ1c hZ2c hZd_ hz01 hz02 hZeq hxN hCN))
 ·
  have xn:∀ i∈I,Disjoint Nx (N i)∧Disjoint Nx (N (nxt i)):=fun i hi=>by
    have xo:G.Adj x (b i):=(fM hi).2
    constructor <;> refine dL.mpr fun y hyNx hyN=>?_
    · obtain ⟨hC0,hC0l,hC0m,hC0a,_⟩:=zz (2*i.val+1) false
      refine zw _ y hC0 hC0l hC0m (hC0a (by omega) rfl) (fM hyNx).1 (fM hyNx).2 ?_ ?_
      · dsimp;rw [kc (2*i.val+1) 0 (by omega) (by omega)];simp only [hClen,uv,qz (show 2*i.val+1<2*r by omega)];exact xo
      · dsimp;rw [kc (2*i.val+1) (2*r-1) (by omega) (by omega)]
        simp only [hClen,show 2*i.val+1+(2*r-1)=2*i.val+2*r by omega,kj,qz (show 2*i.val<2*r by omega)]
        exact (fM hyN).2
    · obtain ⟨hC0,hC0l,hC0m,_,hC0a⟩:=zz (2*i.val+2) true
      refine zw _ y hC0 hC0l hC0m (hC0a (by omega) rfl) (fM hyNx).1 (fM hyNx).2 ?_ ?_
      · have xp:(C.drop ((2*i.val+2) % C.length) ++ C.take ((2*i.val+2) % C.length)).length=2*r:=by simp [kt,ke,kg];omega
        dsimp;simp only [k3,xp,Nat.sub_zero];rw [kc (2*i.val+2) (2*r-1) (by omega) (by omega)]
        simp only [hClen,show 2*i.val+2+(2*r-1)=2*i.val+1+2*r by omega,kj,qz (show 2*i.val+1<2*r by omega)]
        exact xo
      · have xp:(C.drop ((2*i.val+2) % C.length) ++ C.take ((2*i.val+2) % C.length)).length=2*r:=by simp [kt,ke,kg];omega
        dsimp;simp only [k3,xp,Nat.sub_self];rw [kc (2*i.val+2) 0 (by omega) (by omega)];simp only [hClen,uv]
        have:(2*i.val+2) % (2*r)=2*((i.val+1) % r):=by
         by_cases hl:i.val+1=r
         · rw [show 2*i.val+2=2*r by omega,kh,hl,kh]
         · rw [qz (by omega),qz (by omega)];omega
        simpa [w,nxt,this] using (fM hyN).2
  by_cases hs1:s=1
  · obtain ⟨i,hi⟩:=kf.mp (by omega:0<I.card)
    have hIeq:I={i}:=(eSC (uz.mpr hi) (by rw [cSg];omega)).symm
    have zci:=(xn i hi).1
    have zcg:=(xn i hi).2
    have hNxi:=kk (w8 (ki _ _) (ki _ _):Nx∪N i⊆B')
    rw [k6 zci] at hNxi
    have hNx:Nx.card=l-1:=by have:=zv i;omega
    have hBe:B.card=2*l-1:=by have:=zv i;omega
    have zcv:(N (nxt i)).card=l-r:=by
     have h1:=kk (w8 (ki _ _) (ki _ _):Nx∪N (nxt i)⊆B')
     rw [k6 zcg] at h1;have:=zv (nxt i);omega
    have zco:∀ j:Fin r,Disjoint Nx (N j)→(N j).card=l-r∧N j=B'\Nx:=fun j hd=>by
     have hsub:N j⊆B'\Nx:=fun v hv=>mS.mpr ⟨(fM hv).1,fun h=>dL.mp hd h hv⟩
     have hcd:(B'\Nx).card=l-r:=by rw [ky (ki _ _),zs,hBe,hNx];omega
     have:=zv j;have hc:=kk hsub
     exact ⟨by omega,eSC hsub (by omega)⟩
    have zct:∀ j:Fin r,(N j).card=l-r∧N j=B'\Nx:=fun j=>by
     by_cases hji:j=i
     · subst hji;exact zco j zci
     · by_cases hjn:j=nxt i
       · subst hjn;exact zco (nxt i) zcg
       · apply zco j
         refine dL.mpr fun y hyNx hyNj=>?_
         have hyB':=(fM hyNx).1
         have zck:G.Adj (w (nxt i)) (b j):=hcE (nxt i) zcv j
         obtain ⟨C',hC'c,hC'l,hC'a⟩:=jS1 G A B r zi C hC.1 hClen zk i j hji hjn x y hxA (sM hyB').1 zr (zt y hyB') e (fM hyNx).2 (fM hi).2 (fM hyNj).2 zck
         have:=zl C' ⟨hC'c,r+1,by omega,hC'l,hC'a⟩;omega
    let z0:=b i
    let Z1:=(CB.erase z0)∪(B'\Nx)
    let Z2:=Nx
    have zcs:z0∈CB:=mI.mpr ⟨i,mUv _,rfl⟩
    have hz0B:z0∈B:=zn i
    have hZ1c:Z1.card=l-1:=by
     dsimp [Z1];rw [k6 (dL.mpr fun v hv1 hv2=>(sM (sM hv2).1).2 (fE hv1)),cEr zcs,zq,ky (ki _ _),zs,hBe,hNx];omega
    have hZd_:Disjoint Z1 Z2:=dL.mpr fun v hv1 hv2=>by
     rcases mU.mp hv1 with h|h
     · exact (sM (fM hv2).1).2 (fE h)
     · exact (sM h).2 hv2
    have hz01:z0∉Z1:=fun h=>by
     rcases mU.mp h with h1|h2
     · exact nME z0 CB h1
     · exact (sM (sM h2).1).2 zcs
    have hz02:z0∉Z2:=fun h=>(sM (fM h).1).2 zcs
    have hZeq:insert z0 (Z1∪Z2)=B:=by
     ext v;simp only [kd,mU,Z1,Z2,mE,mS,B']
     constructor
     · rintro (rfl|(⟨_,hvC⟩|⟨⟨hvB,_⟩,_⟩)|hvNx)
       · exact hz0B
       · exact hBs hvC
       · exact hvB
       · exact (sM (fM hvNx).1).1
     · intro hvB
       by_cases hvz:v=z0
       · exact Or.inl hvz
       · by_cases hvC:v∈CB
         · exact Or.inr (Or.inl (Or.inl ⟨hvz,hvC⟩))
         · by_cases hvNx:v∈Nx
           · exact Or.inr (Or.inr hvNx)
           · exact Or.inr (Or.inl (Or.inr ⟨⟨hvB,hvC⟩,hvNx⟩))
    have hxN:B.filter (G.Adj x)=insert z0 Z2:=by
     ext v;simp only [mF,kd,Z2,Nx,B',mS]
     constructor
     · rintro ⟨hvB,hva⟩
       by_cases hvC:v∈CB
       · obtain ⟨t,_,rfl⟩:=mI.mp hvC
         have htI:t∈I:=mF.mpr ⟨mUv _,hva⟩
         rw [hIeq] at htI;left;exact congrArg b (w0.mp htI)
       · exact Or.inr ⟨⟨hvB,hvC⟩,hva⟩
     · rintro (rfl|⟨⟨hvB,_⟩,hva⟩)
       · exact ⟨hz0B,(fM hi).2⟩
       · exact ⟨hvB,hva⟩
    have hCN:∀ a∈CA,B.filter (G.Adj a)=insert z0 Z1:=fun a ha=>by
     obtain ⟨j,_,rfl⟩:=mI.mp ha
     obtain ⟨hNjc,hNjeq⟩:=zct j
     have hca:=hcE j hNjc
     ext v;simp only [mF,kd,mU,Z1,mE,mS,B']
     constructor
     · rintro ⟨hvB,hva⟩
       by_cases hvC:v∈CB
       · by_cases hvz:v=z0
         · exact Or.inl hvz
         · exact Or.inr (Or.inl ⟨hvz,hvC⟩)
       · have hvNj:v∈N j:=mF.mpr ⟨mS.mpr ⟨hvB,hvC⟩,hva⟩
         rw [hNjeq] at hvNj;exact Or.inr (Or.inr (by simpa [B',mS] using hvNj))
     · rintro (rfl|⟨_,hvC⟩|⟨⟨hvB,hvC⟩,hvNx⟩)
       · exact ⟨hz0B,hca i⟩
       · obtain ⟨t,_,rfl⟩:=mI.mp hvC;exact ⟨zn t,hca t⟩
       · exact ⟨hvB,(fM (hNjeq.symm▸mS.mpr ⟨mS.mpr ⟨hvB,hvC⟩,hvNx⟩:v∈N j)).2⟩
    exact Or.inr (Or.inl (cSE G A B r k l zi (by omega) hkl hAc e q hmx
     CA hCAs zp x z0 Z1 Z2 hxA hxCA hz0B hZ1c hNx hZd_ hz01 hz02 hZeq hxN hCN))
  ·
   have xr:∀ i∈I,∀ j∈I,i≠j→Disjoint (N (nxt i)) (N (nxt j)):=fun i hi j hj hij =>
    dL.mpr fun z hz1 hz2=>by
     have xh:=(fM hz1).1;let d:=(j.val+r-i.val) % r
     have xs:d<r:=nLt _ (by omega)
     have xt:(i.val+d) % r=j.val:=by
      by_cases xq:i.val≤j.val
      · have:d=j.val-i.val:=by dsimp [d];rw [show j.val+r-i.val=(j.val-i.val)+r by omega,kj,qz (by omega)]
        rw [this,show i.val+(j.val-i.val)=j.val by omega,qz j.isLt]
      · have:d=j.val+r-i.val:=qz (by omega)
        rw [this,show i.val+(j.val+r-i.val)=j.val+r by omega,kj,qz j.isLt]
     have xu:1≤d:=by
      by_contra hc;have h0:d=0:=by omega
      exact hij (Fin.ext (by rw [h0,uv,qz i.isLt] at xt;exact xt))
     let xa:=C.drop ((2*i.val+2) % C.length) ++ C.take ((2*i.val+2) % C.length);let xv:=xa.reverse
     have xw:IC G xv:=iCRv (uc hC.1 (2*i.val+2));have xx:xv.length=2*r:=by simp [xv,xa,kt,ke,kg];omega
     have xy:∀ t (ht:t<2*r),xv[t]'(by omega)=C[(2*i.val+1+2*r-t) % (2*r)]'(by rw [hClen];exact nLt _ (by omega)):=fun t ht=>by
      have xz:xa.length=2*r:=by simp [xa,kt,ke,kg];omega
      dsimp [xv];simp only [k3,xz];dsimp [xa];rw [kc (2*i.val+2) (2*r-1-t) (by omega) (by omega)];simp only [hClen];congr 1;congr 1;omega
     let s1:=xv.take (2*(r-d));let s2:=xv.drop (2*(r-d))
     have ya:s1.length=2*(r-d):=by simp [s1,kg];omega
     have yb:s2.length=2*d:=by simp [s2,ke];omega
     have yc:s1[0]'(by omega)=b i:=by
      dsimp [s1];rw [q9,xy 0 (by omega)];dsimp [b];congr 1;rw [kj,qz (by omega)]
     have yd:s1[2*(r-d)-1]'(by omega)=w (nxt j):=by
      dsimp [s1];rw [q9,xy _ (by omega)];dsimp [w,nxt];congr 1
      have h1:=ut (i.val+d) r;have ye:2*r*((i.val+d) / r)=2*(r*((i.val+d) / r)):=Nat.mul_assoc 2 r _
      rw [show 2*i.val+1+2*r-(2*(r-d)-1)=2*(j.val+1)+2*r*((i.val+d) / r) by omega,nAM,Nat.mul_mod_mul_left]
     have yf:s2[0]'(by omega)=b j:=by
      dsimp [s2];rw [ko,xy _ (by omega)];dsimp [b];congr 1
      have h1:=ut (i.val+d) r;have ye:2*r*((i.val+d) / r)=2*(r*((i.val+d) / r)):=Nat.mul_assoc 2 r _
      rw [show 2*i.val+1+2*r-2*(r-d)=(2*j.val+1)+2*r*((i.val+d) / r) by omega,nAM,qz (by omega)]
     have yg:s2[2*d-1]'(by omega)=w (nxt i):=by
      dsimp [s2];rw [ko,xy _ (by omega)];dsimp [w,nxt];congr 1
      rw [show 2*i.val+1+2*r-(2*(r-d)+(2*d-1))=2*(i.val+1) by omega]
      by_cases hl:i.val+1=r
      · rw [hl,kh,kh]
      · rw [qz (by omega),qz (by omega)]
     have yh:∀ u∈s1,u∉s2:=fun u h1 h2=>by
      have hn:(xv.take (2*(r-d)) ++ xv.drop (2*(r-d))).Nodup:=by simpa [tAD] using xw.2.1
      exact (k9.mp hn).2.2 u h1 u h2 rfl
     have yi:z∉xv:=fun h=>zt z xh ((kr _ z).mp (w9.mp h))
     have yj:x∉xv:=fun h=>zr ((kr _ x).mp (w9.mp h))
     let C':=x :: ((s1 ++ [z]) ++ s2.reverse)
     have zx:IP G C':=k2
      (w3 (iPN (kp xw (by omega)) (fun h=>yi (kz h))
       (fun _=>by rw [kq];simp [ya,yd];exact (fM hz2).2))
       (iPR (y4 (by simpa using kp xw le_rfl) _))
       (fun u h1 h2=>by simp at h1;rcases h1 with h1'|rfl <;> [exact yh u h1' (w9.mp h2);exact yi (kx (w9.mp h2))])
       (fun _ h2=>by rw [ui _ (by simp),gLS,ku,k3];simp [yb,yg];exact aS (fM hz1).2))
      (fun h=>by simp at h;rcases h with h1|h1|h2 <;> [exact yj (kz h1);exact zb _ hxA z (sM xh).1 h1;exact yj (kx h2)])
      (fun _=>by rw [ku,q7 (by simp [ya]),q7 (by omega),yc];exact (fM hi).2)
     have zy:C'.length=2*(r+1):=by simp [C',ya,yb];omega
     have:=zl C' ⟨w4 zx (by omega) (by
      have hl:C'[C'.length-1]'(by omega)=b j:=by
       have yk:s2≠[]:=by intro h;simp [h] at yb;omega
       rw [← kq (by simp [C'])];dsimp [C']
       rw [uh (by simp : (s1 ++ [z]) ++ s2.reverse ≠ []),ui _ (by simpa using yk),List.getLast_reverse,ku,yf]
      rw [hl];exact aS (fM hj).2),r+1,by omega,zy,fun t ht=>by
      cases t with
      |zero=>exact ⟨fun _=>hxA,by simp⟩
      |succ t' =>
       dsimp [C'];by_cases h1:t'<s1.length
       · rw [q7 (by simp;omega),q7 h1];dsimp [s1];rw [q9,xy t' (by omega)]
         have xe:((2*i.val+1+2*r-t') % (2*r)) % 2=(2*i.val+1+2*r-t') % 2:=uu _ (dvd_mul_right 2 r)
         have xf:(2*i.val+1+2*r-t') % (2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
         exact ⟨fun hp=>(zk _ xf).1 (by omega),fun hp=>(zk _ xf).2 (by omega)⟩
       · by_cases h2:t'=s1.length
         · rw [q7 (by simp;omega),kn (by omega)];simp [h2,gCZ]
           exact ⟨fun hp=>by omega,fun _=>(sM xh).1⟩
         · rw [kn (by simp;omega),k3];dsimp [s2]
           rw [ko,xy _ (by simp [ya] at ht ⊢;omega)]
           simp [ya,xx,show 2*r-2*(r-d)=2*d by omega] at ht ⊢
           set yl:=2*i.val+1+2*r-(2*(r-d)+(2*d-1-(t'-(2*(r-d)+1))))
           have xe:(yl % (2*r)) % 2=yl % 2:=uu _ (dvd_mul_right 2 r)
           have xf:yl % (2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
           exact ⟨fun hp=>(zk _ xf).1 (by omega),fun hp=>(zk _ xf).2 (by omega)⟩⟩;omega
   have zcm:Disjoint Nx (I.biUnion fun i=>N (nxt i)):=
    dL.mpr fun z hz1 hz2=>by obtain ⟨i,hi,hzi⟩:=mBU.mp hz2;exact dL.mp (xn i hi).2 hz1 hzi
   have zcr:Nx∪I.biUnion (fun i=>N (nxt i))⊆B':=w8 (ki _ _) (biUnion_subset.mpr fun _ _=>ki _ _)
   have ym:Nx.card+∑ i∈I,(N (nxt i)).card≤B'.card:=by
    have yn:=kk zcr;rw [k6 zcm,cBU xr] at yn;exact yn
   have yo:s*(l-r)≤∑ i∈I,(N (nxt i)).card:=by
    calc s*(l-r)=∑ _i∈I,(l-r):=by simp [s]
     _≤∑ i∈I,(N (nxt i)).card:=sLS fun i _=>zv (nxt i)
   have yr:s*(l-r)=(l-r)+(s-1)*(l-r):=by
    conv_lhs=>rw [show s=1+(s-1) by omega]
    rw [Nat.add_mul,Nat.one_mul]
   have hr_eq:r=l-1:=by
    by_contra hne
    have hlr2:2≤l-r:=by omega
    have yq:2*(s-1)≤(s-1)*(l-r):=by rw [Nat.mul_comm 2];exact Nat.mul_le_mul_left _ hlr2
    omega
   have hke:k=l:=by omega
   have hrk1:r=k-1:=by omega
   have hlr1:l-r=1:=by omega
   have yo1:s≤∑ i∈I,(N (nxt i)).card:=by rw [hlr1,Nat.mul_one] at yo;exact yo
   have hNx_eq:Nx.card=k-s:=by omega
   have hsum_eq:∑ i∈I,(N (nxt i)).card=s:=by omega
   have hNe:∀ i∈I,(N (nxt i)).card=1:=fun i hi=>by
    by_contra hne
    have hge2:2≤(N (nxt i)).card:=by have:=zv (nxt i);omega
    have:=aSE (s:=I) (f:=fun j=>(N (nxt j)).card) hi
    have hrest:s-1≤∑ j∈I.erase i,(N (nxt j)).card:=by
     calc s-1=(I.erase i).card:=by rw [cEr hi]
      _=∑ _j∈I.erase i,1:=by simp
      _≤∑ j∈I.erase i,(N (nxt j)).card:=sLS fun j _=>by have:=zv (nxt j);omega
    omega
   have hU_eq_B':Nx∪I.biUnion (fun i=>N (nxt i))=B':=eSC zcr (by rw [k6 zcm,cBU xr];omega)
   have hI_le:s≤r:=by have:=kk (ug I);simpa [uf] using this
   by_cases hsr:s<r
   · exfalso
     have zcx:(I.image nxt).card=s:=w6 _ hni
     obtain ⟨j,hj_not⟩:=kf.mp (by rw [ky (ug _),uj,uf,zcx];omega:0<(univ\I.image nxt).card)
     have zcj:j∉I.image nxt:=(sM hj_not).2
     by_cases hNxj:(Nx∩N j).Nonempty
     · obtain ⟨y,hy⟩:=hNxj
       have ⟨hyNx,hyNj⟩:=ks.mp hy;have hyB':=(fM hyNx).1
       have zcq:0<(I.erase j).card:=by
        by_cases hjI:j∈I
        · rw [cEr hjI];omega
        · rw [u3 hjI];omega
       obtain ⟨i,hi_ej⟩:=kf.mp zcq
       have hji:j≠i:=(eM hi_ej).1.symm;have hiI:=fE hi_ej
       have hjn:j≠nxt i:=fun he=>zcj (mI.mpr ⟨i,hiI,he.symm⟩)
       have zck:G.Adj (w (nxt i)) (b j):=hcE (nxt i) (by have:=hNe i hiI;omega) j
       obtain ⟨C',hC'c,hC'l,hC'a⟩:=jS1 G A B r zi C hC.1 hClen zk i j hji hjn x y hxA (sM hyB').1 zr (zt y hyB') e (fM hyNx).2 (fM hiI).2 (fM hyNj).2 zck
       have:=zl C' ⟨hC'c,r+1,by omega,hC'l,hC'a⟩;omega
     · obtain ⟨z,hzNj⟩:=kf.mp (by have:=zv j;omega:0<(N j).card)
       have hzB':z∈B':=(fM hzNj).1
       have zcp:z∉Nx:=fun h=>hNxj ⟨z,ks.mpr ⟨h,hzNj⟩⟩
       have zcl:z∈I.biUnion (fun i=>N (nxt i)):=by
        rcases mU.mp (hU_eq_B'.symm▸hzB') with h|h <;> [exact absurd h zcp;exact h]
       obtain ⟨i0,hi0I,hzi0⟩:=mBU.mp zcl
       obtain ⟨i1,hi1e⟩:=kf.mp (by rw [cEr hi0I];omega:0<(I.erase i0).card)
       have hi1I:=fE hi1e;have hi10:i1≠i0:=(eM hi1e).1
       have hj0:j≠nxt i0:=fun he=>zcj (mI.mpr ⟨i0,hi0I,he.symm⟩)
       have hj1:j≠nxt i1:=fun he=>zcj (mI.mpr ⟨i1,hi1I,he.symm⟩)
       obtain ⟨C',hC'c,hC'l,hC'a⟩:=jS2 G A B r zi C hC.1 hClen zk i0 i1 j hi10 hj0 hj1 x z hxA (sM hzB').1 zr (zt z hzB') e (fM hi0I).2 (fM hi1I).2 (fM hzNj).2 (fM hzi0).2 (hcE (nxt i0) (by have:=hNe i0 hi0I;omega)) (hcE (nxt i1) (by have:=hNe i1 hi1I;omega))
       have:=zl C' ⟨hC'c,r+1,by omega,hC'l,hC'a⟩;omega
   · have hsr_eq:s=r:=by omega
     have hIu:I=univ:=eSC (ug I) (by rw [uj,uf];omega)
     have zcu:insert x CA=A:=eSC (iSb hxA hCAs) (by rw [kw hxCA,zp];omega)
     have hB'_c:B'.card=k:=by rw [zs];omega
     have hdSP:Disjoint CB B':=dL.mpr fun v hv1 hv2=>(sM hv2).2 hv1
     have hSe:CB∪B'=B:=uSd hBs
     have zch:∀ j:Fin r,nxt ⟨(j.val+r-1) % r,nLt _ (by omega)⟩=j:=
      fun j=>Fin.ext (fPN zi j)
     have zcn:∀ a∈A,∃ p0:V,B'.filter (G.Adj a)={p0}:=fun a ha=>by
      rw [← zcu] at ha;rcases kd.mp ha with rfl|haCA
      · obtain ⟨p0,hp0⟩:=kf.mp (by omega:0<Nx.card)
        exact ⟨p0,(eSC (uz.mpr hp0) (by rw [cSg];omega)).symm⟩
      · obtain ⟨j,_,rfl⟩:=mI.mp haCA
        let i:Fin r:=⟨(j.val+r-1) % r,nLt _ (by omega)⟩
        have hNj1:(N j).card=1:=zch j▸hNe i (hIu.symm▸mUv i)
        obtain ⟨p0,hp0⟩:=kf.mp (by omega:0<(N j).card)
        exact ⟨p0,(eSC (uz.mpr hp0) (by rw [cSg];omega)).symm⟩
     let p:V→V:=fun a=>if h:a∈A then (zcn a h).choose else x
     have hSp:∀ a∈A,B'.filter (G.Adj a)={p a}:=fun a ha=>by
      dsimp [p];rw [dif_pos ha];exact (zcn a ha).choose_spec
     have hp_mem:∀ a∈A,p a∈B':=fun a ha=>(fM ((hSp a ha).symm▸w0.mpr rfl:p a∈B'.filter (G.Adj a))).1
     have hp_inj:∀ a∈A,∀ b'∈A,p a=p b'→a=b':=by
      intro a ha b' hb' heq
      have hpa:=(fM ((hSp a ha).symm▸w0.mpr rfl:p a∈B'.filter (G.Adj a))).2
      have hpb:=heq▸(fM ((hSp b' hb').symm▸w0.mpr rfl:p b'∈B'.filter (G.Adj b'))).2
      have hpaB':=hp_mem a ha
      rw [← zcu] at ha hb'
      rcases kd.mp ha with rfl|haC <;> rcases kd.mp hb' with rfl|hbC
      · rfl
      · obtain ⟨j,_,rfl⟩:=mI.mp hbC
        let i:Fin r:=⟨(j.val+r-1) % r,nLt _ (by omega)⟩
        exfalso;exact dL.mp (xn i (hIu.symm▸mUv i)).2 (mF.mpr ⟨hpaB',hpa⟩) (by rw [zch j];exact mF.mpr ⟨hpaB',hpb⟩)
      · obtain ⟨j,_,rfl⟩:=mI.mp haC
        let i:Fin r:=⟨(j.val+r-1) % r,nLt _ (by omega)⟩
        exfalso;exact dL.mp (xn i (hIu.symm▸mUv i)).2 (mF.mpr ⟨hpaB',hpb⟩) (by rw [zch j];exact mF.mpr ⟨hpaB',hpa⟩)
      · obtain ⟨ja,_,rfl⟩:=mI.mp haC;obtain ⟨jb,_,rfl⟩:=mI.mp hbC
        let ia:Fin r:=⟨(ja.val+r-1) % r,nLt _ (by omega)⟩
        let ib:Fin r:=⟨(jb.val+r-1) % r,nLt _ (by omega)⟩
        have hiab:ia=ib:=by
         by_contra hne
         exact dL.mp (xr ia (hIu.symm▸mUv ia) ib (hIu.symm▸mUv ib) hne)
          (by have:=zch ja;change nxt ia=ja at this;rw [this];exact mF.mpr ⟨hpaB',hpa⟩)
          (by have:=zch jb;change nxt ib=jb at this;rw [this];exact mF.mpr ⟨hpaB',hpb⟩)
        have hjab:ja=jb:=by
         have h1:=zch ja;have h2:=zch jb
         have h3:nxt ia=nxt ib:=congrArg nxt hiab
         rwa [h1,h2] at h3
        exact congrArg w hjab
     have hp_filt:∀ a∈A,B.filter (G.Adj a)=insert (p a) CB:=fun a ha=>by
      have hcb_a:∀ t:Fin r,G.Adj a (b t):=by
       rw [← zcu] at ha;rcases kd.mp ha with rfl|haC
       · exact fun t=>(fM (hIu.symm▸mUv t:t∈I)).2
       · obtain ⟨j,_,rfl⟩:=mI.mp haC
         let i:Fin r:=⟨(j.val+r-1) % r,nLt _ (by omega)⟩
         exact hcE j (by have:=hNe i (hIu.symm▸mUv i);rw [zch j] at this;omega)
      ext v;simp only [mF,kd]
      constructor
      · rintro ⟨hvB,hva⟩
        by_cases hvC:v∈CB
        · exact Or.inr hvC
        · left;exact w0.mp (hSp a ha▸mF.mpr ⟨mS.mpr ⟨hvB,hvC⟩,hva⟩)
      · rintro (rfl|hvC)
        · exact ⟨(sM (hp_mem a ha)).1,(fM ((hSp a ha).symm▸w0.mpr rfl:p a∈B'.filter (G.Adj a))).2⟩
        · obtain ⟨t,_,rfl⟩:=mI.mp hvC;exact ⟨zn t,hcb_a t⟩
     exact Or.inr (Or.inr ⟨hke,CB,B',p,by omega,hB'_c,hdSP,hSe,hp_mem,hp_inj,hp_filt⟩)
lemma jBF {V:Type*} [Fintype V] [DecidableEq V] (G:sG V)
  (A B:Finset V) (k l:ℕ) (e:Disjoint A B)
  (hk:3≤k) (hkl:k≤l) (hAc:A.card=k) (hBc:B.card=2*l-1)
  (q:∀ a∈A,l≤dIn G B a)
  (a0:V) (ha0:a0∈A) (qa0:l+1≤dIn G B a0) :
  ∃ C:List V,IC G C∧C.length=2*k∧
   ∀ (i:ℕ) (hi:i<C.length),(i % 2=0→C[i]∈A)∧(i % 2=1→C[i]∈B):=by
 rcases jBD G A B k l e (by omega) hkl hAc (le_of_eq hBc) (Or.inl hk) q with hC|hcut|hcr
 · exact hC
 · obtain ⟨z0,Z1,Z2,X1,X2,_,hZ1c,hZ2c,_,hz01,hz02,_,_,_,_,hXe,hX1,hX2⟩:=hcut
   exfalso;rcases mU.mp (hXe.symm▸ha0) with h1|h2
   · have:=hX1 a0 h1;dsimp [dIn] at qa0;rw [this,kw hz01,hZ1c] at qa0;omega
   · have:=hX2 a0 h2;dsimp [dIn] at qa0;rw [this,kw hz02,hZ2c] at qa0;omega
 · obtain ⟨hke,S,P,p,hSc,_,hdS,_,hpm,_,hpf⟩:=hcr
   exfalso;have:=hpf a0 ha0;dsimp [dIn] at qa0
   have hnot:p a0∉S:=fun h=>dL.mp hdS h (hpm a0 ha0)
   rw [this,kw hnot,hSc] at qa0;omega

lemma jBC {V:Type*} [Fintype V] [DecidableEq V] (G:sG V) (A B:Finset V) (k:ℕ) (e:Disjoint A B)
 (f:2≤A.card) (g:A.card≤k) (o:B.card≤2*k-2) (q:∀ a∈A,k≤dIn G B a):
 ∃ C:List V,IC G C∧C.length=2*A.card∧
  (∀ (i:ℕ) (hi:i<C.length),(i%2=0→C[i]∈A)∧(i%2=1→C[i]∈B)):=by
 rcases jBD G A B A.card k e f g rfl (by omega) (Or.inr o) q with hC|hcut|hcr
 · exact hC
 · obtain ⟨z0,Z1,Z2,_,_,_,hZ1,hZ2,h12,h01,h02,hZe,_⟩:=hcut
   exfalso;have h1:B.card=2*k-1:=by rw [←hZe,kw (fun h=>by rcases mU.mp h with h|h <;> [exact h01 h;exact h02 h]),k6 h12,hZ1,hZ2];omega
   omega
 · obtain ⟨_,S,P,_,hSc,hPc,hdS,hSPe,_⟩:=hcr
   exfalso;have h1:B.card=2*k-1:=by rw [←hSPe,k6 hdS,hSc,hPc];omega
   omega

lemma rC4 {V:Type*} [Fintype V] (G:sG V) (hN:6≤ fCd V):
  (∃ C:List V,IC G C∧C.length=4)∨(∃ C:List V,IC Gᶜ C∧C.length=4):=by
 obtain ⟨W,_,hWcard⟩:=kv (show 6≤(univ:Finset V).card by simpa using hN)
 obtain ⟨v,hv⟩:=kf.mp (by omega:0<W.card)
 have e:∀ (H:sG V),3≤ dIn H (W.erase v) v→
    (∃ C:List V,IC H C∧C.length=4)∨(∃ C:List V,IC Hᶜ C∧C.length=4):=by
   intro H hdv
   let S:=(W.erase v).filter (H.Adj v);have f:v∉S:=fun h=>(eM (fM h).1).1 rfl
   by_cases hred_pair:∃ u∈S,∃ w∈S,u≠w∧∃ z∈W.erase v,z≠u∧z≠w∧H.Adj u z∧H.Adj w z
   · obtain ⟨u,hu,w,hw,huw,z,zf,hzu,hzw,huz,hwz⟩:=hred_pair
     have g:z≠v:=(eM zf).1
     left;refine ⟨[v,u,z,w],⟨by simp,by
      simp [show v≠u from fun h=>f (h▸hu),g.symm,
       show v≠w from fun h=>f (h▸hw),hzu.symm,huw,hzw],fun i hi=>by
       match i with
       | 0=>exact (fM hu).2
       | 1=>exact huz
       | 2=>exact aS hwz
       | 3=>simpa using aS (fM hw).2
       | i+4=>simp only [k8,y7] at hi;omega⟩,rfl⟩
   · push Not at hred_pair
     by_cases hS4:4≤S.card
     · obtain ⟨S4,hS4sub,hS4card⟩:=kv hS4
       let l:=S4.toList
       have m:l.length=4:=by simp [l,hS4card]
       have o:=nI (show l.Nodup from km S4);have q:∀ x y:Fin 4,x≠y→ l[x.val]'(by omega)≠l[y.val]'(by omega):=fun x y h he=>
        h (Fin.ext (by simpa using q6 (o (a₁:=⟨x.val,by omega⟩) (a₂:=⟨y.val,by omega⟩) he)))
       have r:∀ i j k:Fin 4,i≠j→ j≠k→ i≠k→H.Adj (l[i.val]'(by omega)) (l[j.val]'(by omega))→
         ¬ H.Adj (l[k.val]'(by omega)) (l[j.val]'(by omega)):=fun i j k hij hjk hik h1 h2=>
        hred_pair _ (hS4sub (tM (gM _))) _ (hS4sub (tM (gM _))) (q i k hik)
         _ (fM (hS4sub (tM (gM _)))).1 (q j i hij.symm) (q j k hjk) h1 h2
       have za:∀ a b c d:Fin 4,a≠b→ a≠c→ a≠d→ b≠c→ b≠d→ c≠d→
         ¬ H.Adj (l[a.val]'(by omega)) (l[b.val]'(by omega))→
         ¬ H.Adj (l[b.val]'(by omega)) (l[c.val]'(by omega))→
         ¬ H.Adj (l[c.val]'(by omega)) (l[d.val]'(by omega))→
         ¬ H.Adj (l[d.val]'(by omega)) (l[a.val]'(by omega))→
         ∃ C:List V,IC Hᶜ C∧C.length=4:=fun a b c d hab hac had hbc hbd hcd h1 h2 h3 h4=>
        ⟨[l[a.val]'(by omega),l[b.val]'(by omega),l[c.val]'(by omega),l[d.val]'(by omega)],
         ⟨by simp,by simp [q a b hab,q a c hac,q a d had,q b c hbc,q b d hbd,q c d hcd],
          fun i hi=>by
           match i with
           | 0=>exact ⟨q a b hab,h1⟩
           | 1=>exact ⟨q b c hbc,h2⟩
           | 2=>exact ⟨q c d hcd,h3⟩
           | 3=>simpa using (⟨q d a had.symm,h4⟩:Hᶜ.Adj _ _)
           | i+4=>simp only [k8,y7] at hi;omega⟩,rfl⟩
       right
       by_cases e01:H.Adj (l[0]'(by omega)) (l[1]'(by omega))
       · exact za 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun h=>r 1 0 2 (by decide) (by decide) (by decide) (aS e01) (aS h))
          (fun h=>r 0 1 2 (by decide) (by decide) (by decide) e01 h)
          (fun h=>r 0 1 3 (by decide) (by decide) (by decide) e01 (aS h))
          (fun h=>r 1 0 3 (by decide) (by decide) (by decide) (aS e01) h)
       · by_cases e23:H.Adj (l[2]'(by omega)) (l[3]'(by omega))
         · exact za 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (fun h=>r 3 2 0 (by decide) (by decide) (by decide) (aS e23) h)
            (fun h=>r 3 2 1 (by decide) (by decide) (by decide) (aS e23) (aS h))
            (fun h=>r 2 3 1 (by decide) (by decide) (by decide) e23 h)
            (fun h=>r 2 3 0 (by decide) (by decide) (by decide) e23 (aS h))
         · by_cases e02:H.Adj (l[0]'(by omega)) (l[2]'(by omega))
           · exact za 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              e01 (fun h=>r 0 2 1 (by decide) (by decide) (by decide) e02 h) e23
              (fun h=>r 2 0 3 (by decide) (by decide) (by decide) (aS e02) h)
           · by_cases e13:H.Adj (l[1]'(by omega)) (l[3]'(by omega))
             · exact za 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                e01 (fun h=>r 3 1 2 (by decide) (by decide) (by decide) (aS e13) (aS h)) e23
                (fun h=>r 1 3 0 (by decide) (by decide) (by decide) e13 (aS h))
             · exact za 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                e01 e13 (fun h=>e23 (aS h)) (fun h=>e02 (aS h))
     · have zb:S.card=3:=by dsimp [dIn] at hdv;dsimp [S] at hS4 ⊢;omega
       let T:=(W.erase v) \ S
       have zc:T.card=2:=by
        have:=ky (ki (H.Adj v) (W.erase v));rw [cEr hv,hWcard,zb] at this;omega
       obtain ⟨x,hx,y,hy,hxy⟩:=oLC.mp (by omega:1<T.card)
       let U:=insert v S
       have zd:U.card=4:=by rw [kw f,zb]
       have ze:∀ z∈T,3≤ dIn Hᶜ U z:=fun z hz=>by
        have zf:z∈W.erase v:=(sM hz).1;have zg:z∉S:=(sM hz).2;have g:z≠v:=(eM zf).1;have zh:z∉U:=fun h=>(kd.mp h).elim g zg
        have zi:dIn H U z≤1:=by
         by_contra hc;obtain ⟨u,hu,w,hw,huw⟩:=oLC.mp (by dsimp [dIn] at hc;omega:1<(U.filter (H.Adj z)).card)
         have zj:∀ a∈U,H.Adj z a→ a∈S:=fun a ha hza=>by
          rcases kd.mp ha with rfl|haS
          · exact absurd (aS hza|>fun h=>mF.mpr ⟨zf,h⟩) zg
          · exact haS
         have zk:=zj u (fM hu).1 (fM hu).2;have zl:=zj w (fM hw).1 (fM hw).2;exact hred_pair u zk w zl huw z zf (fun h=>zg (h▸zk)) (fun h=>zg (h▸zl))
          (aS (fM hu).2) (aS (fM hw).2)
        have zm:=dCN H U zh;omega
       have zn:=cNG Hᶜ U x y
       have zo:dIn Hᶜ U x+dIn Hᶜ U y-U.card≤(U.filter fun a=>Hᶜ.Adj x a∧Hᶜ.Adj y a).card:=by convert zn
       have:=ze x hx;have:=ze y hy;rw [zd] at zo
       obtain ⟨u,hu,w,hw,huw⟩:=oLC.mp (by omega:1<(U.filter fun a=>Hᶜ.Adj x a∧Hᶜ.Adj y a).card)
       have ⟨huU,hxu,hyu⟩:=fM hu
       have ⟨hwU,hxw,hyw⟩:=fM hw
       have zp:∀ z∈T,∀ a∈U,z≠a:=fun z hz a ha he=>by
        rcases kd.mp (he▸ha) with h|h
        · exact (eM (sM hz).1).1 h
        · exact (sM hz).2 h
       right;refine ⟨[x,u,y,w],⟨by simp,by
        simp [zp x hx u huU,hxy,zp x hx w hwU,(zp y hy u huU).symm,huw,zp y hy w hwU],
        fun i hi=>by
         match i with
         | 0=>exact hxu
         | 1=>exact aS hyu
         | 2=>exact hyw
         | 3=>simpa using aS hxw
         | i+4=>simp only [k8,y7] at hi;omega⟩,rfl⟩
 have zm:=dCM G W hv
 by_cases h:3≤ dIn G W v
 · exact e G (by
   have zq:dIn G (W.erase v) v=dIn G W v:=by
    dsimp [dIn];congr 1;ext w;simp [mF,mE];exact fun ha _ he=>G.loopless.irrefl v (he▸ha)
   omega)
 · have h':=e Gᶜ (by
    have zq:dIn Gᶜ (W.erase v) v=dIn Gᶜ W v:=by
     dsimp [dIn];congr 1;ext w;simp [mF,mE];exact fun q _ _ he=>q he.symm
    omega)
   rw [ux] at h';exact h'.symm
lemma mCE {p:ℕ} (hp:3≤ p) {V:Type*} (G:sG V)
  {t:ℕ} (ht:2*p≤ t)
  (hc:(∃ C:List V,IC G C∧C.length=t)∨(∃ C:List V,IC Gᶜ C∧C.length=t)):
  (∃ C:List V,IC G C∧C.length=2*p)∨(∃ C:List V,IC Gᶜ C∧C.length=2*p):=by
 have e:∀ (H:sG V) (C:List V) (q:ℕ),p≤ q→IC H C→C.length=2*q+1→
   (∃ C':List V,IC H C'∧C'.length=2*q)∨(∃ C':List V,IC Hᶜ C'∧C'.length=2*q):=by
  intro H C q hq hC hClen
  by_cases h2:∃ (i:ℕ) (hi:i<2*q+1),H.Adj (C[i]) (C[(i+2)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega)))
  · obtain ⟨i,hi,hadj⟩:=h2
    let Cr:=C.drop ((i+2)%C.length)++C.take ((i+2)%C.length);have g:IC H Cr:=uc hC (i+2);have k:Cr.length=2*q+1:=by dsimp [Cr];simp [kt,ke,kg];omega
    let P:=Cr.take (2*q);have m:P.length=2*q:=by simp [P,kg];omega
    have h0:P[0]=C[(i+2)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega)):=by
     dsimp [P,Cr];rw [q9,kc (i+2) 0 (by omega) (by omega)];simp only [hClen,uv]
    have hl:P[2*q-1]=C[i]:=by
     dsimp [P,Cr];rw [q9,kc (i+2) (2*q-1) (by omega) (by omega)];simp only [hClen]
     congr 1;rw [show i+2+(2*q-1)=i+(2*q+1) by omega,kj,qz hi]
    left;exact ⟨P,w4 (kp g (by omega)) (by omega) (by simp only [m,hl,h0];exact hadj),m⟩
  · push Not at h2
    have o:∀ i (hi:i<2*q+1),Hᶜ.Adj (C[i]) (C[(i+2)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega))):=fun i hi=>
     ⟨fun he=>by
      have:=q6 ((nI hC.2.1) (a₁:=⟨i,by omega⟩)
       (a₂:=⟨(i+2)%(2*q+1),by rw [hClen];exact nLt _ (by omega)⟩) he);dsimp at this
      by_cases hlt:i+2<2*q+1
      · rw [qz hlt] at this;omega
      · rw [show i+2=(i+2-(2*q+1))+(2*q+1) by omega,kj,qz (by omega)] at this;omega,h2 i hi⟩
    by_cases h4:∃ (i:ℕ) (hi:i<2*q+1),Hᶜ.Adj (C[i]) (C[(i+4)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega)))
    · obtain ⟨i,hi,hadj⟩:=h4
      let f:Fin (2*q)→V:=fun j=>C[(i+4+2*j.val)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega))
      have r:fI f:=fun a b hab=>by
       have:=q6 ((nI hC.2.1)
        (a₁:=⟨(i+4+2*a.val)%(2*q+1),by rw [hClen];exact nLt _ (by omega)⟩)
        (a₂:=⟨(i+4+2*b.val)%(2*q+1),by rw [hClen];exact nLt _ (by omega)⟩) hab);dsimp at this
       ext
       set ka:=(i+4+2*a.val) / (2*q+1) with hka_e;set kb:=(i+4+2*b.val) / (2*q+1) with hkb_e
       have h1:=ut (i+4+2*a.val) (2*q+1);rw [← hka_e] at h1;have u:=ut (i+4+2*b.val) (2*q+1);rw [← hkb_e] at u
       have v:ka<3:=Nat.div_lt_of_lt_mul (by omega)
       have w:kb<3:=Nat.div_lt_of_lt_mul (by omega)
       interval_cases ka<;>interval_cases kb<;>omega
      right;refine ⟨List.ofFn f,iCF (by omega) f r fun j hj=>?_,by simp⟩
      dsimp [f];by_cases hl:j+1<2*q
      · simp only [qz hl]
        have h:=o ((i+4+2*j)%(2*q+1)) (nLt _ (by omega))
        have x:((i+4+2*j)%(2*q+1)+2)%(2*q+1)=(i+4+2*(j+1))%(2*q+1):=by rw [nMM,show i+4+2*j+2=i+4+2*(j+1) by omega]
        simpa [x] using h
      · have y:j=2*q-1:=by omega
        simp only [show (j+1)%(2*q)=0 by rw [show j+1=2*q by omega,kh]]
        have z:(i+4+2*j)%(2*q+1)=i:=by
         rw [show i+4+2*j=i+2*(2*q+1) by omega,Nat.add_mul_mod_self_right,qz hi]
        have za:(i+4+2*0)%(2*q+1)=(i+4)%(2*q+1):=by simp
        simp only [z,za];exact hadj
    · push Not at h4
      have zb:∀ i (hi:i<2*q+1),H.Adj (C[i]) (C[(i+4)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega))):=fun i hi=>by
       by_contra hc;exact h4 i hi ⟨fun he=>by
        have:=q6 ((nI hC.2.1)
         (a₁:=⟨i,by omega⟩) (a₂:=⟨(i+4)%(2*q+1),by rw [hClen];exact nLt _ (by omega)⟩) he);dsimp at this
        by_cases hlt:i+4<2*q+1
        · rw [qz hlt] at this;omega
        · rw [show i+4=(i+4-(2*q+1))+(2*q+1) by omega,kj,qz (by omega)] at this;omega,hc⟩
      let zc:ℕ→ℕ:=fun j=>
       if j=0 then 0 else if j=1 then 1 else if j=2 then 2*q-2 else if j=3 then 2*q-1 else j-2
      let f:Fin (2*q)→V:=fun j=>C[zc j.val]'(by dsimp [zc];split_ifs<;>omega)
      have r:fI f:=fun a b hab=>by
       have:=q6 ((nI hC.2.1)
        (a₁:=⟨zc a.val,by dsimp [zc];split_ifs<;>omega⟩)
        (a₂:=⟨zc b.val,by dsimp [zc];split_ifs<;>omega⟩) hab);dsimp [zc] at this
       ext;split_ifs at this<;>omega
      left;refine ⟨List.ofFn f,iCF (by omega) f r fun j hj=>?_,by simp⟩
      dsimp [f];by_cases h0:j=0
      · subst h0;simpa [zc,qz (by omega:1<2*q),hClen,qz (by omega:1<2*q+1)] using hC.2.2 0 (by omega)
      · by_cases h1:j=1
        · subst h1;simpa [zc,qz (by omega:2<2*q),
          show (2*q-2+4)%(2*q+1)=1 by rw [show 2*q-2+4=1+(2*q+1) by omega,kj,qz (by omega)]]
          using aS (zb (2*q-2) (by omega))
        · by_cases u:j=2
          · subst u;have h:=hC.2.2 (2*q-2) (by omega);simp only [hClen,show 2*q-2+1=2*q-1 by omega,qz (show 2*q-1<2*q+1 by omega)] at h;simpa [zc,qz (by omega:3<2*q)] using h
          · by_cases h3:j=3
            · subst h3;simpa [zc,qz (by omega:4<2*q),
              show (2*q-1+4)%(2*q+1)=2 by rw [show 2*q-1+4=2+(2*q+1) by omega,kj,qz (by omega)]]
              using zb (2*q-1) (by omega)
            · by_cases hl:j+1<2*q
              · have:=hC.2.2 (j-2) (by omega)
                simp only [hClen,qz (by omega:j-2+1<2*q+1)] at this
                simpa [zc,h0,h1,u,h3,qz hl,
                 show ¬ j+1=0 by omega,show ¬ j+1=1 by omega,show ¬ j+1=2 by omega,show ¬ j+1=3 by omega,
                 show j+1-2=j-2+1 by omega] using this
              · have y:j=2*q-1:=by omega
                have:=zb (2*q-3) (by omega)
                simp only [show (2*q-3+4)%(2*q+1)=0 by rw [show 2*q-3+4=2*q+1 by omega,kh]] at this
                simpa [zc,y,show 2*q-1≠0 by omega,show 2*q-1≠1 by omega,
                 show 2*q-1≠2 by omega,show 2*q-1≠3 by omega,
                 show (2*q-1+1)%(2*q)=0 by rw [show 2*q-1+1=2*q by omega,kh],
                 show 2*q-1-2=2*q-3 by omega] using this
 have zd:∀ (H:sG V) (C:List V) (q:ℕ),p+1≤ q→IC H C→C.length=2*q→
   (∃ C':List V,IC H C'∧C'.length=2*q-1)∨
   (∃ C':List V,IC H C'∧C'.length=2*q-2)∨
   (∃ C':List V,IC Hᶜ C'∧C'.length=2*p):=by
  intro H C q hq hC hClen
  by_cases h2:∃ (i:ℕ) (hi:i<2*q),H.Adj (C[i]) (C[(i+2)%(2*q)]'(by rw [hClen];exact nLt _ (by omega)))
  · obtain ⟨i,hi,hadj⟩:=h2
    let Cr:=C.drop ((i+2)%C.length)++C.take ((i+2)%C.length);have g:IC H Cr:=uc hC (i+2);have k:Cr.length=2*q:=by dsimp [Cr];simp [kt,ke,kg];omega
    let P:=Cr.take (2*q-1);have m:P.length=2*q-1:=by simp [P,kg];omega
    have h0:P[0]=C[(i+2)%(2*q)]'(by rw [hClen];exact nLt _ (by omega)):=by
     dsimp [P,Cr];rw [q9,kc (i+2) 0 (by omega) (by omega)];simp only [hClen,uv]
    have hl:P[2*q-2]=C[i]:=by
     dsimp [P,Cr];rw [q9,kc (i+2) (2*q-2) (by omega) (by omega)];simp only [hClen]
     congr 1;rw [show i+2+(2*q-2)=i+2*q by omega,kj,qz hi]
    left;exact ⟨P,w4 (kp g (by omega)) (by omega) (by simp only [m,show 2*q-1-1=2*q-2 by omega,hl,h0];exact hadj),m⟩
  · push Not at h2
    by_cases h3:∃ (i:ℕ) (hi:i<2*q),H.Adj (C[i]) (C[(i+3)%(2*q)]'(by rw [hClen];exact nLt _ (by omega)))
    · obtain ⟨i,hi,hadj⟩:=h3
      let Cr:=C.drop ((i+3)%C.length)++C.take ((i+3)%C.length);have g:IC H Cr:=uc hC (i+3);have k:Cr.length=2*q:=by dsimp [Cr];simp [kt,ke,kg];omega
      let P:=Cr.take (2*q-2);have m:P.length=2*q-2:=by simp [P,kg];omega
      have h0:P[0]=C[(i+3)%(2*q)]'(by rw [hClen];exact nLt _ (by omega)):=by
       dsimp [P,Cr];rw [q9,kc (i+3) 0 (by omega) (by omega)];simp only [hClen,uv]
      have hl:P[2*q-3]=C[i]:=by
       dsimp [P,Cr];rw [q9,kc (i+3) (2*q-3) (by omega) (by omega)];simp only [hClen]
       congr 1;rw [show i+3+(2*q-3)=i+2*q by omega,kj,qz hi]
      right;left;exact ⟨P,w4 (kp g (by omega)) (by omega) (by simp only [m,show 2*q-2-1=2*q-3 by omega,hl,h0];exact hadj),m⟩
    · push Not at h3
      let zc:ℕ→ℕ:=fun j=>if j< p then 2*j else 2*(2*p-1-j)+3
      let f:Fin (2*p)→V:=fun j=>C[zc j.val]'(by dsimp [zc];split_ifs<;>omega)
      have r:fI f:=fun a b hab=>by
       have:=q6 ((nI hC.2.1)
        (a₁:=⟨zc a.val,by dsimp [zc];split_ifs<;>omega⟩)
        (a₂:=⟨zc b.val,by dsimp [zc];split_ifs<;>omega⟩) hab);dsimp [zc] at this
       ext;split_ifs at this<;>omega
      right;right;refine ⟨List.ofFn f,iCF (by omega) f r fun j hj=>?_,by simp⟩
      dsimp [f];have ze:∀ a b:ℕ,(ha:a<2*q)→(hb:b<2*q)→ a≠b→C[a]≠C[b]:=
       fun a b ha hb h he=>h (q6 ((nI hC.2.1)
        (a₁:=⟨a,by omega⟩) (a₂:=⟨b,by omega⟩) he))
      by_cases h1:j+1< p
      · refine ⟨ze _ _ (by dsimp [zc];split_ifs<;>omega) (by dsimp [zc];split_ifs<;>omega) (by simp [zc,h1,qz (by omega:j+1<2*p),show j< p by omega]),?_⟩
        simpa [zc,show j< p by omega,qz (by omega:j+1<2*p),h1,
         qz (by omega:2*j+2<2*q),show 2*(j+1)=2*j+2 by omega] using h2 (2*j) (by omega)
      · by_cases u:j=p-1
        · subst u
          refine ⟨ze _ _ (by dsimp [zc];split_ifs<;>omega) (by dsimp [zc];split_ifs<;>omega) (by simp [zc,show p-1< p by omega,qz (by omega:p-1+1<2*p),show ¬ p-1+1< p by omega];omega),?_⟩
          simpa [zc,show p-1< p by omega,qz (by omega:p-1+1<2*p),
           show ¬ p-1+1< p by omega,qz (by omega:2*(p-1)+3<2*q),
           show 2*(2*p-1-(p-1+1))+3=2*(p-1)+3 by omega] using h3 (2*(p-1)) (by omega)
        · by_cases hl:j+1<2*p
          · refine ⟨ze _ _ (by dsimp [zc];split_ifs<;>omega) (by dsimp [zc];split_ifs<;>omega) (by simp [zc,show ¬ j< p by omega,qz hl,show ¬ j+1< p by omega];omega),?_⟩
            have:=h2 (2*(2*p-1-(j+1))+3) (by omega)
            simp only [qz (by omega:2*(2*p-1-(j+1))+3+2<2*q)] at this
            have zf:2*(2*p-1-(j+1))+3+2=2*(2*p-1-j)+3:=by omega
            simp only [zf] at this;simpa [zc,show ¬ j< p by omega,qz hl,show ¬ j+1< p by omega] using fun hh=>this (aS hh)
          · have y:j=2*p-1:=by omega
            subst y;refine ⟨ze _ _ (by dsimp [zc];split_ifs<;>omega) (by dsimp [zc];split_ifs<;>omega) (by simp [zc,show 0< p by omega,show ¬ 2*p-1< p by omega,show (2*p-1+1)%(2*p)=0 by rw [show 2*p-1+1=2*p by omega,kh]] <;> omega),?_⟩
            have:=h3 0 (by omega)
            simp only [qz (by omega:0+3<2*q)] at this
            simpa [zc,show 0< p by omega,show ¬ 2*p-1< p by omega,show (2*p-1+1)%(2*p)=0 by rw [show 2*p-1+1=2*p by omega,kh]] using fun hh=>this (aS hh)
 induction hd:t-2*p using Nat.strong_induction_on generalizing t with
 | h d ih=>
  by_cases zf:t=2*p
  · subst zf;exact hc
  · by_cases hp_par:t%2=1
    · let q:=t / 2
      have hq:p≤ q:=by omega
      have zg:t=2*q+1:=by omega
      have zh:(∃ C':List V,IC G C'∧C'.length=2*q)∨(∃ C':List V,IC Gᶜ C'∧C'.length=2*q):=match hc with
       | Or.inl ⟨C,hC,hCl⟩=>e G C q hq hC (by omega)
       | Or.inr ⟨C,hC,hCl⟩=>Or.symm ((e Gᶜ C q hq hC (by omega)).imp (fun h=>h)
         (fun ⟨C',hC',hCl'⟩=>(⟨C',by rwa [ux] at hC',hCl'⟩:∃ C':List V,IC G C'∧C'.length=2*q)))
      exact ih (2*q-2*p) (by omega) (by omega) zh rfl
    · let q:=t / 2
      have hq:p+1≤ q:=by omega
      have zg:t=2*q:=by omega
      rcases hc with ⟨C,hC,hCl⟩|⟨C,hC,hCl⟩
      · rcases zd G C q hq hC (by omega) with h1|h2|h3
        · exact ih (2*q-1-2*p) (by omega) (by omega) (Or.inl h1) rfl
        · exact ih (2*q-2-2*p) (by omega) (by omega) (Or.inl h2) rfl
        · exact Or.inr h3
      · rcases zd Gᶜ C q hq hC (by omega) with h1|h2|h3
        · exact ih (2*q-1-2*p) (by omega) (by omega) (Or.inr h1) rfl
        · exact ih (2*q-2-2*p) (by omega) (by omega) (Or.inr h2) rfl
        · rw [ux] at h3;exact Or.inl h3
lemma bSA {V:Type*} (cs:List V) (d:cs.Nodup) (hk:2≤ cs.length)
  (e:V) (f:e∉cs):
  let slots:=(cs.drop 1)++[e,cs[0]]
  slots.length=cs.length+1∧slots.Nodup∧
  slots[0]'(by simp [slots])≠cs[0]∧
  (∀ (r:ℕ) (hr:r+1< cs.length),
   slots[r+1]'(by simp [slots];omega)≠cs[r]∧
   slots[r+1]'(by simp [slots];omega)≠cs[r+1]'hr)∧
  slots[cs.length]'(by simp [slots];omega)≠cs[cs.length-1]:=by
 intro slots
 have g:slots.length=cs.length+1:=by simp [slots,ke];omega
 have k:=nI d
 have m:slots.Nodup:=by
  have o:(cs.drop 1).Nodup:=d.sublist (dSb 1 cs);have q:cs[0]∉cs.drop 1:=fun h=>by
   obtain ⟨j,hj,heq⟩:=k0 h;rw [ko] at heq
   have:=q6 (k (a₁:=⟨1+j,by simp [ke] at hj;omega⟩) (a₂:=⟨0,by omega⟩) heq);dsimp at this;omega
  have u:e≠cs[0]:=fun h=>f (h▸gM _)
  refine k9.mpr ⟨o,by simp [u],fun a ha b hb=>?_⟩
  simp at hb;rcases hb with rfl|rfl
  · exact fun he=>f (he▸kx ha)
  · exact fun he=>q (he▸ha)
 have v:∀ i j (hi:i< cs.length) (hj:j< cs.length),i≠j→ cs[i]'hi≠cs[j]'hj:=
  fun i j hi hj h he=>h (q6 (k (a₁:=⟨i,hi⟩) (a₂:=⟨j,hj⟩) he))
 refine ⟨g,m,?_,?_,?_⟩
 · dsimp [slots];rw [q7 (by simp [ke];omega),ko]
   exact v 1 0 (by omega) (by omega) (by omega)
 · intro r hr
   by_cases hlt:r+1< cs.length-1
   · dsimp [slots];rw [q7 (by simp [ke];omega),ko]
     exact ⟨v (1+(r+1)) r (by omega) (by omega) (by omega),
         v (1+(r+1)) (r+1) (by omega) hr (by omega)⟩
   · have w:r=cs.length-2:=by omega
     dsimp [slots];rw [kn (by simp [ke];omega)]
     simp [ke,show r+1-(cs.length-1)=0 by omega,gCZ]
     exact ⟨fun h=>f (h▸gM _),fun h=>f (h▸gM _)⟩
 · dsimp [slots];rw [kn (by simp [ke])]
   simp [ke,show cs.length-(cs.length-1)=1 by omega,ud,gCZ]
   exact v 0 (cs.length-1) (by omega) (by omega) (by omega)
noncomputable def swH {V:Type*} (l:List V) (c:Option V) (d:Bool):List V:=
 match l with
 | a::b::r=>if c=some (if d then b else a) then b::a::r else a::b::r
 | _=>l
lemma sHN {V:Type*} {l:List V} (h:l.Nodup) (c:Option V) (s:Bool):
  (swH l c s).Nodup:=by
 cases l with
 | nil=>exact h
 | cons a t=>cases t with
  | nil=>exact h
  | cons b r=>
   dsimp only [swH];by_cases h1:c=some (if s then b else a)
   · rw [if_pos h1];simp only [k7] at h ⊢
     exact ⟨fun hm=>by simp at hm;exact hm.elim (fun he=>h.1 (by simp [he])) h.2.1,fun hm=>h.1 (by simp [hm]),h.2.2⟩
   · rw [if_neg h1];exact h
lemma sHM {V:Type*} (l:List V) (c:Option V) (s:Bool) (x:V):
  x∈swH l c s↔x∈l:=by
 cases l with
 | nil=>rfl
 | cons a t=>cases t with
  | nil=>rfl
  | cons b r=>dsimp only [swH];split_ifs<;>simp [y3]<;>tauto
lemma sHF {V:Type*} {l:List V} (h:l.Nodup) (c:Option V) (s:Bool)
  (h2:2≤(swH l c s).length):
  c≠some ((swH l c s)[if s then 1 else 0]'(by cases s<;>simp<;>omega)):=by
 cases l with
 | nil=>simp [swH] at h2
 | cons a t=>cases t with
  | nil=>simp [swH] at h2
  | cons b r=>
   have d:a≠b:=fun he=>(k7.mp h).1 (by simp [he])
   dsimp only [swH] at h2 ⊢
   cases s<;>dsimp
   · by_cases hf:c=some a<;>simp [hf]
     first|exact d|exact fun he=>d he.symm
   · by_cases hf:c=some b<;>simp [hf]
     first|exact d|exact fun he=>d he.symm
def bB {V:Type*} (blk:V→List V):List V→List V→List V→List V × List V
 | [],_,s::_=>([],[s])
 | [c],ws,s0::s1::_=>
  let b:=blk c
  (b,s0::ws.take (b.length-1)++[s1])
 | c::c' ::rest,ws,s0::irest=>
  let b:=blk c
  let m:=b.length-1;let (ds',us'):=bB blk (c' ::rest) (ws.drop m) irest
  (b++ds',s0::(ws.take m++us'))
 | _,_,_=>([],[])
lemma sAS {V:Type*} (U:Finset V) (D:Finset V) (f:V→Option V)
  (e:Option V)
  (hcard:D.card+1=U.card) (g:3≤U.card)
  (j:∀ u∈U,(D.filter fun y=>f y=some u).card<D.card):
  ∃ (ds us:List V),ds.Nodup∧us.Nodup∧ds.length=D.card∧us.length=U.card∧
   (∀ d∈ds,d∈D)∧(∀ u∈us,u∈U)∧
   (∀ h0:0< us.length,e≠some (us[0]'h0))∧
   (∀ (i:ℕ) (hi:i< ds.length) (hui:i< us.length),f ds[i]≠some (us[i]'hui))∧
   (∀ (i:ℕ) (hi:i< ds.length) (hui:i+1< us.length),f ds[i]≠some (us[i+1]'hui)):=by
 let k:Finset V:=U.filter fun u=>∃ y∈D,f y=some u
 let cs:=swH k.toList e true
 have m:cs.Nodup:=sHN (km k) e true
 have o:∀ x,x∈cs↔x∈k:=fun x=>(sHM _ _ _ x).trans mTL
 have q:∀ (h2:2≤ cs.length),e≠some (cs[1]'(by omega)):=fun h2=>by
  simpa using sHF (km k) e true h2
 let v:=swH (U \ k).toList e false
 have z:v.Nodup:=sHN (km _) e false
 have za:∀ x,x∈v↔x∈U \ k:=fun x=>(sHM _ _ _ x).trans mTL
 have zb:∀ (h2:2≤ v.length),e≠some (v[0]'(by omega)):=fun h2=>by
  simpa using sHF (km _) e false h2
 have zc:∀ a∈cs,a∉v:=fun a ha hu=>
  (sM ((za a).mp hu)).2 ((o a).mp ha)
 have zd:cs.length=k.card:=by
  rw [← uk m];congr 1;ext x;exact by simpa using o x
 have ze:v.length=(U \ k).card:=by
  rw [← uk z];congr 1;ext x;exact by simpa using za x
 have zf:cs.length+v.length=U.card:=by
  have zg:k⊆U:=ki _ U
  rw [zd,ze,ky zg];have:k.card≤U.card:=kk zg;omega
 let blk:V→List V:=fun c=>(D.filter fun y=>f y=some c).toList
 let zh:List V:=(D.filter fun y=>f y∉k.image some).toList
 have zi:∀ c,(blk c).Nodup:=fun c=>km _
 have zj:∀ c∈cs,0<(blk c).length:=fun c hc=>by
  obtain ⟨y,hyD,hyf⟩:=(fM ((o c).mp hc)).2
  have:0<(D.filter fun y=>f y=some c).card:=kf.mpr ⟨y,mF.mpr ⟨hyD,hyf⟩⟩
  simpa [blk] using this
 have zk:(cs.flatMap blk).length+zh.length=D.card:=by
  have h1:(cs.flatMap blk).length=∑ c∈k,(D.filter fun y=>f y=some c).card:=by
   have:∀ (l:List V),l.Nodup→(l.flatMap blk).length=∑ c∈l.toFinset,(D.filter fun y=>f y=some c).card:=by
    intro l;induction l with
    | nil=>intro _;simp
    | cons c l ih=>
     intro hnd;rw [fMC,kt,List.toFinset_cons,
      sum_insert (by simpa using (k7.mp hnd).1),ih (k7.mp hnd).2]
     simp [blk]
   have zl:cs.toFinset=k:=by ext x;simpa using o x
   rw [← zl];exact this cs m
  rw [h1];have h2:∑ c∈k,(D.filter fun y=>f y=some c).card=(D.filter fun y=>f y∈k.image some).card:=by
   have zm:k.biUnion (fun c=>D.filter fun y=>f y=some c)=D.filter fun y=>f y∈k.image some:=by
    ext y;simp [mBU,mF,mI];tauto
   rw [← zm,cBU]
   intro a _ b _ hab;exact dL.mpr fun y h1 h2=>
    hab (w5 ((fM h1).2.symm.trans (fM h2).2))
  rw [h2];simp only [zh,q4];have zn:Disjoint (D.filter fun y=>f y∈k.image some) (D.filter fun y=>f y∉k.image some):=
   dL.mpr fun y h1 h2=>(fM h2).2 (fM h1).2
  rw [← k6 zn];congr 1;ext y;simp only [mU,mF];tauto
 have zo:(cs.flatMap blk++zh).Nodup:=by
  have zp:(cs.flatMap blk).Nodup:=by
   have:∀ (l:List V),l.Nodup→(l.flatMap blk).Nodup:=fun l=>by
    induction l with
    | nil=>intro _;simp
    | cons c l ih=>
     intro hnd;rw [fMC]
     refine k9.mpr ⟨zi c,ih (k7.mp hnd).2,fun a ha b hb he=>?_⟩
     subst he;obtain ⟨c',hc',hbc'⟩:=mem_flatMap.mp hb
     have h1:=(fM (tM ha)).2;have h2:=(fM (tM hbc')).2;exact (k7.mp hnd).1 ((w5 (h1.symm.trans h2))▸hc')
   exact this cs m
  refine k9.mpr ⟨zp,km _,fun a ha b hb he=>?_⟩
  subst he;obtain ⟨c,hc,hac⟩:=mem_flatMap.mp ha
  exact (fM (tM hb)).2
   (mI.mpr ⟨c,(o c).mp hc,(fM (tM hac)).2.symm⟩)
 have zq:∀ (xs:List V) (ws inter:List V),
   xs.Nodup→(∀ c∈xs,0<(blk c).length)→
   (xs.flatMap blk).length-xs.length≤ ws.length→
   ∀ (hilen:inter.length=xs.length+1),
   (∀ c∈xs,∀ w∈ws,w≠c)→
   (∀ (r:ℕ) (hr:r< xs.length),inter[r]'(by omega)≠xs[r]'hr∧inter[r+1]'(by omega)≠xs[r]'hr)→
   ws.Nodup→ inter.Nodup→(∀ w∈ws,w∉inter)→
   let (ds,us):=bB blk xs ws inter
   ds=xs.flatMap blk∧us.length=ds.length+1∧us.Nodup∧
   (∀ u∈us,u∈ws∨u∈inter)∧
   (∀ (i:ℕ) (hi:i< ds.length) (hu0:i< us.length) (hu1:i+1< us.length),f ds[i]≠some (us[i]'hu0)∧f ds[i]≠some (us[i+1]'hu1)):=by
  intro xs
  induction xs with
  | nil=>
   intro ws inter _ _ _ hilen _ _ _ _ _
   cases inter with
   | nil=>simp at hilen
   | cons s ir=>
    have zr:ir=[]:=by simpa using hilen
    subst zr;simp [bB]
  | cons c rest ih=>
   intro ws inter hnd hpos hwl hilen hwne hne hwn hind hwi
   cases rest with
   | nil=>
    match inter with
    | []=>simp at hilen
    | [_]=>simp at hilen
    | s0::s1::ir=>
     have zr:ir=[]:=by simpa using hilen
     subst zr;have zs:0<(blk c).length:=hpos c (by simp)
     have zt:(blk c).length-1≤ ws.length:=by simp at hwl;omega
     have zu:(ws.take ((blk c).length-1)).length=(blk c).length-1:=by simp [kg,mEqL zt]
     have zv:(s0::ws.take ((blk c).length-1)++[s1]).Nodup:=by
      have zw:s0≠s1:=fun he=>(k7.mp hind).1 (by simp [he])
      have zx:s0∉ws.take ((blk c).length-1):=fun h=>hwi s0 (kz h) (by simp)
      have zy:s1∉ws.take ((blk c).length-1):=fun h=>hwi s1 (kz h) (by simp)
      refine k9.mpr ⟨k7.mpr ⟨zx,hwn.sublist (tSb _ _)⟩,
       nSg s1,fun a ha b hb he=>by simp at hb;subst hb;simp at ha;rcases ha with rfl|h<;>[exact zw he;exact zy (he▸h)]⟩
     refine ⟨by simp [bB],by simp [bB,zu];omega,zv,
      fun u hu=>by simp [bB] at hu;rcases hu with rfl|h|rfl<;>[exact Or.inr (by simp);exact Or.inl (kz h);exact Or.inr (by simp)],
      fun i hi _ _=>by
       simp [bB,List.append_nil] at hi ⊢;have hf:f ((blk c)[i]'hi)=some c:=(fM (tM (gM hi))).2;rw [hf];constructor<;>intro he<;>have zz:=w5 he
       · cases i with
         | zero=>simp at zz;exact (hne 0 (by simp)).1 zz.symm
         | succ i'=>
          have:(s0::(ws.take ((blk c).length-1)++[s1]))[i' +1]'(by simp [zu];omega)=ws[i']'(by omega):=by
           rw [ud,q7 (by simp [zu];omega),q9]
          rw [this] at zz;exact hwne c (by simp) _ (gM _) zz.symm
       · by_cases hl:i+1<(blk c).length
         · rw [q7 (by simp [zu];omega),q9] at zz;exact hwne c (by simp) _ (gM _) zz.symm
         · have:i=(blk c).length-1:=by omega
           rw [kn (by simp [zu];omega)] at zz;simp [zu,this] at zz
           exact (hne 0 (by simp)).2 zz.symm⟩
   | cons c' rest'=>
    match inter with
    | []=>simp at hilen
    | s0::irest=>
     have zs:0<(blk c).length:=hpos c (by simp)
     have xa:∀ x∈c' ::rest',0<(blk x).length:=fun x hx=>hpos x (by simp [hx])
     have xb:((c::c' ::rest').flatMap blk).length=(blk c).length+((c' ::rest').flatMap blk).length:=by simp
     have zt:(blk c).length-1≤ ws.length:=by
      have xc:(c' ::rest').length≤((c' ::rest').flatMap blk).length:=by
       have:∀ (ys:List V),(∀ x∈ys,0<(blk x).length)→ ys.length≤(ys.flatMap blk).length:=fun ys=>by
        induction ys with
        | nil=>intro _;simp
        | cons a as iha=>intro hp';simp only [fMC,kt,k8];have:=hp' a (by simp);have:=iha (fun x hx=>hp' x (by simp [hx]));omega
       exact this (c' ::rest') xa
      have xd:(c::c' ::rest').length=(c' ::rest').length+1:=rfl
      omega
     have xe:=ih (ws.drop ((blk c).length-1)) irest (k7.mp hnd).2 xa
      (by rw [ke];have xd:(c::c' ::rest').length=(c' ::rest').length+1:=rfl;omega) (by simp at hilen ⊢;omega)
      (fun x hx w hw=>hwne x (by simp [hx]) w (kx hw))
      (fun r hr=>by have:=hne (r+1) (by simp at hr ⊢;omega);simpa using this)
      (hwn.sublist (dSb _ _)) (k7.mp hind).2
      (fun w hw hmem=>hwi w (kx hw) (by simp [hmem]))
     obtain ⟨hds',hus'l,hus'n,hus'm,hus'a⟩:=xe
     have zu:(ws.take ((blk c).length-1)).length=(blk c).length-1:=by simp [kg,mEqL zt]
     have zv:(s0::(ws.take ((blk c).length-1)++(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2)).Nodup:=by
      have xf:∀ a∈ws.take ((blk c).length-1),a∉(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2:=by
       intro a ha hb
       rcases hus'm a hb with hw|hi
       · have xg:(ws.take ((blk c).length-1)++ws.drop ((blk c).length-1)).Nodup:=by simpa [tAD] using hwn
         exact (k9.mp xg).2.2 a ha a hw rfl
       · exact hwi a (kz ha) (by simp [hi])
      have xh:s0∉ws.take ((blk c).length-1)++(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2:=fun h=>by
       rcases y6.mp h with h1|h2
       · exact hwi s0 (kz h1) (by simp)
       · rcases hus'm s0 h2 with hw|hi
         · exact hwi s0 (kx hw) (by simp)
         · exact (k7.mp hind).1 hi
      exact k7.mpr ⟨xh,k9.mpr ⟨hwn.sublist (tSb _ _),hus'n,fun a ha b hb he=>xf a ha (he▸hb)⟩⟩
     have xi:∀ (hne':irest≠[]),(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2[0]'(by omega)=irest.head hne':=by
      intro hne';cases rest' with
      | nil=>
       match irest with
       | []=>exact absurd rfl hne'
       | [_]=>simp at hilen
       | t0::t1::_=>simp [bB]
      | cons c'' r''=>
       match irest with
       | []=>exact absurd rfl hne'
       | t0::_=>simp [bB]
     have xj:irest≠[]:=by intro h;simp [h] at hilen
     refine ⟨by simp [bB,hds'],by simp [bB,hus'l,zu,hds'];omega,zv,
      fun u hu=>by
       simp [bB] at hu;rcases hu with rfl|h1|h2
       · exact Or.inr (by simp)
       · exact Or.inl (kz h1)
       · rcases hus'm u h2 with hw|hi
         · exact Or.inl (kx hw)
         · exact Or.inr (by simp [hi]),
      fun i hi _ _=>by
       simp [bB,fMC] at hi ⊢;by_cases hlt:i<(blk c).length
       · rw [q7 hlt]
         have hf:f ((blk c)[i]'hlt)=some c:=(fM (tM (gM hlt))).2;rw [hf];constructor<;>intro he<;>have zz:=w5 he
         · cases i with
           | zero=>simp at zz;exact (hne 0 (by simp)).1 zz.symm
           | succ i'=>
            have:(s0::(ws.take ((blk c).length-1)++(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2))[i' +1]'(by simp [zu,hus'l,hds'];omega)=ws[i']'(by omega):=by
             rw [ud,q7 (by omega),q9]
            rw [this] at zz;exact hwne c (by simp) _ (gM _) zz.symm
         · by_cases hl:i+1<(blk c).length
           · rw [q7 (by simp [zu];omega),q9] at zz;exact hwne c (by simp) _ (gM _) zz.symm
           · have xk:i=(blk c).length-1:=by omega
             rw [kn (by simp [zu];omega)] at zz
             have xl:(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2[i-(ws.take ((blk c).length-1)).length]'(by rw [zu,hus'l,hds'];omega)=irest.head xj:=by
              simp [zu,xk,Nat.sub_self];exact xi xj
             rw [xl,ku] at zz;exact (hne 0 (by simp)).2 zz.symm
       · rw [kn (by omega)];rw [hds'] at hi
         have ha:=hus'a (i-(blk c).length) (by rw [hds'];omega) (by rw [hus'l,hds'];omega) (by rw [hus'l,hds'];omega)
         have h1:(s0::(ws.take ((blk c).length-1)++(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2))[i]'(by simp only [k8,kt,zu,hus'l,hds'];omega)=
           (bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2[i-(blk c).length]'(by rw [hus'l,hds'];omega):=by
          have xm:0< i:=by omega
          cases i with
          | zero=>omega
          | succ i'=>
           rw [ud,kn (by omega)];congr 1;omega
         have h2:(ws.take ((blk c).length-1)++(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2)[i]'(by simp only [kt,zu,hus'l,hds'];omega)=
           (bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2[i-(blk c).length+1]'(by rw [hus'l,hds'];omega):=by
          rw [kn (by omega)];congr 1;omega
         simpa [hds',h1,h2] using ha⟩
 have xn:∀ y∈cs.flatMap blk++zh,y∈D:=fun y hy=>by
  rcases y6.mp hy with h1|h2
  · obtain ⟨c,_,hc⟩:=mem_flatMap.mp h1;exact (fM (tM hc)).1
  · exact (fM (tM h2)).1
 have xo:∀ y∈zh,∀ u∈U,f y≠some u:=fun y hy u hu he=>
  (fM (tM hy)).2
   (mI.mpr ⟨u,mF.mpr ⟨hu,y,(fM (tM hy)).1,he⟩,he.symm⟩)
 have xp:∀ c∈cs,c∈U:=fun c hc=>(fM ((o c).mp hc)).1
 have xq:∀ u∈v,u∈U:=fun u hu=>(sM ((za u).mp hu)).1
 by_cases hk0:cs.length=0
 · have xr:cs=[]:=eNL hk0
   refine ⟨zh,v,km _,z,
    by simpa [xr] using zk,by omega,
    fun y hy=>(fM (tM hy)).1,xq,
    fun _=>zb (by omega),
    fun i hi _=>xo _ (gM _) _ (xq _ (gM _)),
    fun i hi _=>xo _ (gM _) _ (xq _ (gM _))⟩
 · by_cases hk1:cs.length=1
   · obtain ⟨c1,hc1_eq⟩:=length_eq_one_iff.mp hk1
     have xt:c1∈cs:=by simp [hc1_eq]
     have xu:c1∈U:=xp c1 xt
     have xv:0< zh.length:=by
      by_contra hc;have xw:zh.length=0:=by omega
      have zs:(blk c1).length=D.card:=by simpa [hc1_eq,xw] using zk
      have:=j c1 xu;simp [blk,q4] at zs;omega
     have xx:v.length=D.card:=by omega
     have xy:(blk c1).length+zh.length=D.card:=by simpa [hc1_eq] using zk
     let ds:=blk c1++zh
     let us:=v++[c1];refine ⟨ds,us,by simpa [hc1_eq] using zo,
      k9.mpr ⟨z,nSg c1,fun a ha b hb=>by simp at hb;subst hb;exact fun he=>zc b xt (he▸ha)⟩,
      by simpa [ds,hc1_eq] using zk,by simp [us,xx,hcard],
      fun y hy=>xn y (by rw [hc1_eq,fMC,List.flatMap_nil,List.append_nil];exact hy),
      fun u hu=>by simp [us] at hu;rcases hu with h|rfl<;>[exact xq u h;exact xu],
      fun _=>by dsimp [us];rw [q7 (by omega)];exact zb (by omega),
      fun i hi _=>by
       dsimp [ds,us] at hi ⊢;rw [kt] at hi;by_cases h1:i<(blk c1).length
       · rw [q7 h1,q7 (by omega)]
         rw [(fM (tM (gM h1))).2];exact fun he=>zc c1 xt (w5 he▸gM _)
       · rw [kn (by omega),q7 (by omega)]
         exact xo _ (gM _) _ (xq _ (gM _)),
      fun i hi _=>by
       dsimp [ds,us] at hi ⊢;rw [kt] at hi;by_cases h1:i<(blk c1).length
       · rw [q7 h1,q7 (by omega)]
         rw [(fM (tM (gM h1))).2];exact fun he=>zc c1 xt (w5 he▸gM _)
       · rw [kn (by omega)]
         by_cases hl:i+1< v.length
         · rw [q7 hl];exact xo _ (gM _) _ (xq _ (gM _))
         · have:i+1-v.length=0:=by omega
           rw [kn (by omega)];simp [this,gCZ]
           exact xo _ (gM _) c1 xu⟩
   ·
     have xz:2≤ cs.length:=by omega
     have ya:cs.length≤(cs.flatMap blk).length:=by
      have:∀ (ys:List V),(∀ x∈ys,0<(blk x).length)→ ys.length≤(ys.flatMap blk).length:=fun ys=>by
       induction ys with
       | nil=>intro _;simp
       | cons a as iha=>intro hp';simp only [fMC,kt,k8];have:=hp' a (by simp);have:=iha (fun x hx=>hp' x (by simp [hx]));omega
      exact this cs zj
     have yb:(cs.flatMap blk).length≤D.card:=by omega
     have yc:(cs.flatMap blk).length-cs.length+1≤ v.length:=by omega
     obtain ⟨uStar,ws,hws_eq⟩:=eCN (by intro h;simp [h] at yc:v≠[])
     have yd:uStar∉cs:=fun h=>zc uStar h (by simp [hws_eq])
     have ⟨hslen,hsnod,hs0,hs_mid,hslast⟩:=bSA cs m xz uStar yd
     let ye:=(cs.drop 1)++[uStar,cs[0]'(by omega)]
     have yf:ye.length=cs.length+1:=hslen
     have yg:ws.Nodup:=(k7.mp (hws_eq▸z)).2;have yh:∀ c∈cs,∀ w∈ws,w≠c:=fun c hc w hw he=>
      zc c hc (he▸by simp [hws_eq,hw])
     have yi:∀ w∈ws,w∉ye:=fun w hw hs=>by
      simp [ye,y6,y3,nMN,or_false] at hs;rcases hs with h1|rfl|rfl
      · exact yh w (up h1) w hw rfl
      · exact (k7.mp (hws_eq▸z)).1 hw
      · exact yh _ (gM _) _ hw rfl
     have yj:∀ (r:ℕ) (hr:r< cs.length),ye[r]'(by omega)≠cs[r]'hr∧ye[r+1]'(by omega)≠cs[r]'hr:=by
      intro r hr
      constructor
      · cases r with
        | zero=>exact hs0
        | succ r'=>exact (hs_mid r' hr).2
      · by_cases hl:r+1< cs.length
        · exact (hs_mid r hl).1
        · have yk:r=cs.length-1:=by omega
          subst yk;have he:ye[cs.length-1+1]'(by omega)=ye[cs.length]'(by omega):=by congr 1;omega
          rw [he];exact hslast
     have ⟨hds1,hus1_l,hus1_n,hus1_m,hus1_a⟩:=zq cs ws ye m zj
      (by rw [hws_eq,k8] at yc;omega) hslen yh yj yg hsnod yi
     let yl:=(bB blk cs ws ye).1;let ym:=(bB blk cs ws ye).2;have yn:yl=cs.flatMap blk:=hds1;have yo:ym.length=yl.length+1:=hus1_l
     have yp:(U \ ym.toFinset).card=zh.length:=by
      have zg:ym.toFinset⊆U:=fun u hu=>by
       rcases hus1_m u (q8.mp hu) with hw|hs
       · exact xq u (by simp [hws_eq,hw])
       · simp [ye,y6,y3,nMN,or_false] at hs
         rcases hs with h1|rfl|rfl<;>[exact xp _ (up h1);exact xq u (by simp [hws_eq]);exact xp _ (gM _)]
      rw [ky zg,uk hus1_n,yo,yn];omega
     let yq:=(U \ ym.toFinset).toList
     let ds:=yl++zh
     let us:=ym++yq
     refine ⟨ds,us,by dsimp [ds,yl];rwa [hds1],
      k9.mpr ⟨hus1_n,km _,fun a ha b hb he=>
       (sM (tM (he▸hb))).2 (tP ha)⟩,
      by simp only [ds,kt,yn];exact zk,
      by simp only [us,yq,kt,q4,yo,yp,yn];omega,
      fun y hy=>xn y (by dsimp [ds,yl] at hy;rwa [← hds1]),
      fun u hu=>by
       rcases y6.mp hu with h1|h2
       · rcases hus1_m u h1 with hw|hs
         · exact xq u (by simp [hws_eq,hw])
         · simp [ye,y6,y3,nMN,or_false] at hs
           rcases hs with h'|rfl|rfl<;>[exact xp _ (up h');exact xq u (by simp [hws_eq]);exact xp _ (gM _)]
       · exact (sM (tM h2)).1,
      fun _=>by
       have yr:ym[0]'(by omega)=cs[1]'(by omega):=by
        obtain ⟨a,t,hcs_e⟩:=eCN (by intro h;simp [h] at xz:cs≠[])
        obtain ⟨b,rest,hcs_t⟩:=eCN (by intro h;simp [hcs_e,h] at xz:t≠[])
        dsimp [ym];simp [bB,ye,hcs_e,hcs_t]
       dsimp [us];rw [q7 (by omega),yr];exact q xz,
      fun i hi _=>by
       dsimp [ds,us] at hi ⊢;by_cases h1:i< yl.length
       · rw [q7 h1,q7 (by omega)]
         exact (hus1_a i h1 (by rw [yo];omega) (by rw [yo];omega)).1
       · rw [kn (by omega)]
         exact xo _ (gM _) _ (by
          by_cases h2:i< ym.length
          · rw [q7 h2]
            rcases hus1_m _ (gM h2) with hw|hs
            · exact xq _ (by simp [hws_eq,hw])
            · simp [ye,y6,y3,nMN,or_false] at hs
              rcases hs with h'|he|he<;>[exact xp _ (up h');exact he▸xq _ (by simp [hws_eq]);exact he▸xp _ (gM _)]
          · rw [kn (by omega)];exact (sM (tM (gM _))).1),
      fun i hi _=>by
       dsimp [ds,us] at hi ⊢;by_cases h1:i< yl.length
       · rw [q7 h1,q7 (by omega)]
         exact (hus1_a i h1 (by rw [yo];omega) (by rw [yo];omega)).2
       · rw [kn (by omega)]
         exact xo _ (gM _) _ (by
          by_cases h2:i+1< ym.length
          · rw [q7 h2]
            rcases hus1_m _ (gM h2) with hw|hs
            · exact xq _ (by simp [hws_eq,hw])
            · simp [ye,y6,y3,nMN,or_false] at hs
              rcases hs with h'|he|he<;>[exact xp _ (up h');exact he▸xq _ (by simp [hws_eq]);exact he▸xp _ (gM _)]
          · rw [kn (by omega)];exact (sM (tM (gM _))).1)⟩
lemma cFF {V:Type*} (G:sG V) {x:V} {U X':Finset V}
  (d:Disjoint (insert x X') U) (e:x∉X') (k:3≤U.card) (m:X'.card=U.card+1)
  (f:V→Option V) (o:∀ y∈X',∀ u∈U,f y≠some u→G.Adj y u)
  (q:∀ u∈U,G.Adj x u)
  (r:∀ u∈U,(X'.filter fun y=>f y=some u).card≤U.card-1):
  ∃ C:List V,IC G C∧C.length=2*U.card:=by
 obtain ⟨a,ha⟩:=kf.mp (by omega:0<X'.card)
 have v:∃ b∈X'.erase a,∀ u∈U,¬ (f a=some u∧f b=some u):=by
  cases hfa:f a with
  | none=>
   obtain ⟨b,hb⟩:=kf.mp (by rw [cEr ha];omega:0<(X'.erase a).card)
   exact ⟨b,hb,fun u _ ⟨h,_⟩=>by simp at h⟩
  | some u0=>
   by_cases hu0:u0∈U
   · have w:0<(X' \ (X'.filter fun y=>f y=some u0)).card:=by
      have:=ky (ki (fun y=>f y=some u0) X');have:=r u0 hu0;omega
     obtain ⟨b,hb⟩:=kf.mp w
     have ⟨hbX,hbf⟩:=sM hb
     exact ⟨b,mE.mpr ⟨fun he=>by subst he;exact hbf (mF.mpr ⟨ha,hfa⟩),hbX⟩,
      fun u _ ⟨h1,h2⟩=>hbf (mF.mpr ⟨hbX,by rw [w5 h1];exact h2⟩)⟩
   · obtain ⟨b,hb⟩:=kf.mp (by rw [cEr ha];omega:0<(X'.erase a).card)
     exact ⟨b,hb,fun u hu ⟨h,_⟩=>hu0 (w5 h▸hu)⟩
 obtain ⟨b,hb,hab_ne⟩:=v
 obtain ⟨E,hEsub,hEcard⟩:=kv (show U.card-3≤((X'.erase a).erase b).card by
  rw [cEr hb,cEr ha];omega)
 let D:=insert a (insert b E)
 have z:D⊆X':=fun y hy=>by
  simp [D] at hy;rcases hy with rfl|rfl|h'
  · exact ha
  · exact fE hb
  · exact fE (fE (hEsub h'))
 have za:a∉insert b E:=fun h=>by
  rcases kd.mp h with rfl|h'
  · exact (eM hb).1 rfl
  · exact (eM (fE (hEsub h'))).1 rfl
 have zb:b∉E:=fun h=>(eM (hEsub h)).1 rfl
 have zc:D.card=U.card-1:=by
  rw [kw za,kw zb,hEcard];omega
 have zd:∀ u∈U,(D.filter fun y=>f y=some u).card<D.card:=fun u hu=>by
  by_contra hc;have ze:=eSC (ki (fun y=>f y=some u) D) (by omega)
  have zf:=(fM (ze.symm▸(show a∈D from kl a (insert b E)))).2
  have zg:=(fM (ze.symm▸(show b∈D from q2 (kl b E)))).2;exact hab_ne u hu ⟨zf,zg⟩
 obtain ⟨ds,us,hdsn,husn,hdsl,husl,hdsD,husU,_,hav0,hav1⟩:=sAS U D f none (by omega) k zd
 let g:Fin (2*U.card)→V:=fun i=>
  if i.val=0 then x
  else if i.val%2=1 then us[i.val / 2]'(by omega)
  else ds[i.val / 2-1]'(by omega)
 have zh:fI g:=fun i j hij=>by
  ext;dsimp [g] at hij
  by_cases h1:i.val=0<;>by_cases h2:j.val=0
  · omega
  · simp [h1,h2] at hij;split_ifs at hij
    · exact absurd (hij▸husU _ (gM _)) (dL.mp d (kl x X'))
    · exact absurd (hij.symm▸z (hdsD _ (gM _))) e
  · simp [h1,h2] at hij;split_ifs at hij
    · exact absurd (hij.symm▸husU _ (gM _)) (dL.mp d (kl x X'))
    · exact absurd (hij▸z (hdsD _ (gM _))) e
  · simp [h1,h2] at hij
    by_cases p1:i.val%2=1<;>by_cases p2:j.val%2=1
    · simp [p1,p2] at hij
      have:=q6 ((nI husn) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij);dsimp at this;omega
    · simp [p1,p2] at hij
      exact absurd (hij▸husU _ (gM _)) (dL.mp d (q2 (z (hdsD _ (gM _)))))
    · simp [p1,p2] at hij
      exact absurd (hij.symm▸husU _ (gM _)) (dL.mp d (q2 (z (hdsD _ (gM _)))))
    · simp [p1,p2] at hij
      have:=q6 ((nI hdsn) (a₁:=⟨i.val / 2-1,by omega⟩) (a₂:=⟨j.val / 2-1,by omega⟩) hij);dsimp at this;omega
 refine ⟨List.ofFn g,iCF (by omega) g zh fun i hi=>?_,by simp⟩
 dsimp [g];by_cases h0:i=0
 · subst h0;simp [qz (by omega:1<2*U.card),q _ (husU _ (gM _))]
 · by_cases hl:i+1=2*U.card
   · simp [h0,show i%2=1 by omega,hl,kh]
     exact aS (q _ (husU _ (gM _)))
   · simp only [qz (by omega:i+1<2*U.card)]
     simp [h0,show i+1≠0 by omega]
     by_cases hp:i%2=1
     · simp [hp,show (i+1)%2≠1 by omega]
       exact aS (o _ (z (hdsD _ (gM _))) _ (husU _ (gM _))
        (by simpa [show (i+1) / 2-1=i / 2 by omega] using hav0 (i / 2) (by omega) (by omega)))
     · simp [hp,show (i+1)%2=1 by omega]
       exact o _ (z (hdsD _ (gM _))) _ (husU _ (gM _))
        (by simpa [show (i+1) / 2=i / 2-1+1 by omega] using hav1 (i / 2-1) (by omega) (by omega))
lemma pFF {V:Type*} (G:sG V) {x r1 r2:V} {U X':Finset V}
  (d:Disjoint (insert x (insert r1 (insert r2 X'))) U)
  (e:x≠r1) (g:x≠r2) (k:r1≠r2)
  (m:x∉X') (hr1X:r1∉X') (hr2X:r2∉X')
  (o:3≤U.card) (q:X'.card=U.card+1)
  (f:V→Option V) (r:∀ y∈insert r2 X',∀ u∈U,f y≠some u→G.Adj y u)
  (v:∀ u∈U,G.Adj x u) (w:G.Adj x r1) (za:G.Adj r1 r2)
  (zb:∀ u∈U,(X'.filter fun y=>f y=some u).card≤U.card):
  ∃ C:List V,IC G C∧C.length=2*U.card+2:=by
 obtain ⟨a,ha⟩:=kf.mp (by omega:0<X'.card)
 have zc:∃ b∈X'.erase a,∀ u∈U,¬ (f a=some u∧f b=some u):=by
  cases hfa:f a with
  | none=>
   obtain ⟨b,hb⟩:=kf.mp (by rw [cEr ha];omega:0<(X'.erase a).card)
   exact ⟨b,hb,fun u _ ⟨h,_⟩=>by simp at h⟩
  | some u0=>
   by_cases hu0:u0∈U
   · have zd:0<(X' \ (X'.filter fun y=>f y=some u0)).card:=by
      have:=ky (ki (fun y=>f y=some u0) X');have:=zb u0 hu0;omega
     obtain ⟨b,hb⟩:=kf.mp zd
     have ⟨hbX,hbf⟩:=sM hb
     exact ⟨b,mE.mpr ⟨fun he=>by subst he;exact hbf (mF.mpr ⟨ha,hfa⟩),hbX⟩,
      fun u _ ⟨h1,h2⟩=>hbf (mF.mpr ⟨hbX,by rw [w5 h1];exact h2⟩)⟩
   · obtain ⟨b,hb⟩:=kf.mp (by rw [cEr ha];omega:0<(X'.erase a).card)
     exact ⟨b,hb,fun u hu ⟨h,_⟩=>hu0 (w5 h▸hu)⟩
 obtain ⟨b,hb,hab_ne⟩:=zc
 obtain ⟨E,hEsub,hEcard⟩:=kv (show U.card-3≤((X'.erase a).erase b).card by
  rw [cEr hb,cEr ha];omega)
 let D:=insert a (insert b E)
 have ze:D⊆X':=fun y hy=>by
  simp [D] at hy;rcases hy with rfl|rfl|h'
  · exact ha
  · exact fE hb
  · exact fE (fE (hEsub h'))
 have zf:a∉insert b E:=fun h=>by
  rcases kd.mp h with rfl|h'
  · exact (eM hb).1 rfl
  · exact (eM (fE (hEsub h'))).1 rfl
 have zg:b∉E:=fun h=>(eM (hEsub h)).1 rfl
 have zh:D.card=U.card-1:=by
  rw [kw zf,kw zg,hEcard];omega
 have zi:∀ u∈U,(D.filter fun y=>f y=some u).card<D.card:=fun u hu=>by
  by_contra hc;have zj:=eSC (ki (fun y=>f y=some u) D) (by omega)
  have zk:a∈D.filter (fun y=>f y=some u):=zj.symm▸kl a (insert b E)
  have zl:b∈D.filter (fun y=>f y=some u):=zj.symm▸q2 (kl b E)
  exact hab_ne u hu ⟨(fM zk).2,(fM zl).2⟩
 obtain ⟨ds,us,hdsn,husn,hdsl,husl,hdsD,husU,hforb,hav0,hav1⟩:=
  sAS U D f (f r2) (by omega) o zi
 let rest:List V:=List.ofFn fun i:Fin (2*U.card-1)=>
  if h:i.val%2=0 then us[i.val / 2]'(by omega) else ds[i.val / 2]'(by omega)
 let C:List V:=x::r1::r2::rest
 have zm:rest.length=2*U.card-1:=by simp [rest]
 have zn:IP G rest:=iPF _
  (fun i j hij=>by
   ext;by_cases p1:i.val%2=0<;>by_cases p2:j.val%2=0
   · simp [p1,p2] at hij
     have:=q6 ((nI husn) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij);dsimp at this;omega
   · simp [p1,p2] at hij
     exact absurd (hij▸husU _ (gM _)) (dL.mp d (q2 (q2 (q2 (ze (hdsD _ (gM _)))))))
   · simp [p1,p2] at hij
     exact absurd (hij.symm▸husU _ (gM _)) (dL.mp d (q2 (q2 (q2 (ze (hdsD _ (gM _)))))))
   · simp [p1,p2] at hij
     have:=q6 ((nI hdsn) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij);dsimp at this;omega)
  (fun i hi=>by
   by_cases hp:i%2=0
   · simp [hp,show (i+1)%2≠0 by omega,show (i+1) / 2=i / 2 by omega]
     exact aS (r _ (q2 (ze (hdsD _ (gM _)))) _ (husU _ (gM _)) (hav0 (i / 2) (by omega) (by omega)))
   · simp [hp,show (i+1)%2=0 by omega]
     exact r _ (q2 (ze (hdsD _ (gM _)))) _ (husU _ (gM _)) (by simpa [show (i+1) / 2=i / 2+1 by omega] using hav1 (i / 2) (by omega) (by omega)))
 have zo:∀ z∈({x,r1,r2}:Finset V),z∉rest:=fun z hz hm=>by
  obtain ⟨i,rfl⟩:=mFn.mp hm
  simp [kd,w0] at hz
  split_ifs at hz
  · rcases hz with h|h|h
    · exact dL.mp d (kl x _) (h▸husU _ (gM _))
    · exact dL.mp d (q2 (kl r1 _)) (h▸husU _ (gM _))
    · exact dL.mp d (q2 (q2 (kl r2 _))) (h▸husU _ (gM _))
  · rcases hz with h|h|h
    · exact m (h▸ze (hdsD _ (gM _)))
    · exact hr1X (h▸ze (hdsD _ (gM _)))
    · exact hr2X (h▸ze (hdsD _ (gM _)))
 have zp:IP G C:=k2
  (k2 (k2 zn (zo r2 (by simp)) (fun _=>by
   rw [ku];simp [rest];exact r r2 (kl r2 X') _ (husU _ (gM _)) (hforb (by omega))))
   (fun h=>by simp at h;rcases h with rfl|h'<;>[exact k rfl;exact zo r1 (by simp) h'])
   (fun _=>za))
  (fun h=>by simp at h;rcases h with rfl|rfl|h'<;>[exact e rfl;exact g rfl;exact zo x (by simp) h'])
  (fun _=>w)
 have zq:C.length=2*U.card+2:=by simp [C,zm];omega
 refine ⟨C,w4 zp (by omega) (by
  have zr:C[C.length-1]'(by omega)=us[U.card-1]'(by omega):=by
   have he:C[C.length-1]'(by omega)=C[(2*U.card-2)+3]'(by omega):=by congr 1;omega
   rw [he];dsimp [C];simp [rest,show (2*U.card-2)%2=0 by omega,show (2*U.card-2) / 2=U.card-1 by omega]
  rw [zr];exact aS (v _ (husU _ (gM _)))),zq⟩
set_option maxHeartbeats 800000 in
lemma w7 {V:Type*} [Fintype V] {q L:ℕ} (e:3≤ q) (o:2*q-2≤L) (v:L≤2*q-1)
  (hN:fCd V=3*q+1) (H:sG V) (C:List V) (hC:IC H C) (za:C.length=L)
  (zb:∀ t,L< t→¬ ∃ C',IC H C'∧C'.length=t)
  (zc:∀ t,2*q≤ t→¬ ∃ C',IC Hᶜ C'∧C'.length=t):False:=by
 let zd:=C.toFinset
 have ze:zd.card=L:=by rw [uk hC.2.1,za]
 let X:=univ \ zd
 have zf:X.card=3*q+1-L:=by rw [ky (ug _),uj,hN,ze]
 have zg:∀ (C':List V) (xe:IC H C') (xf:C'.length=L),(∀ z,z∈C'↔z∈C)→
   ∀ y∈X,∀ i (hi:i<L),¬ (H.Adj y (C'[i]'(by omega))∧H.Adj y (C'[(i+1)%L]'(by rw [xf];exact nLt _ (by omega)))):=by
  intro C' xe xf xg y hy i hi ⟨h1,h2⟩
  obtain ⟨Cy,hCy,hCyl⟩:=cIA xe (iPS y) (by simp) (a:=(i+1)%L) (b:=i) (by rw [xf];exact nLt _ (by omega)) (by omega)
   (by intro he;exact (lt_or_eq_of_le (show i+1≤L by omega)).elim (fun h=>by rw [qz h] at he;omega) (fun h=>by rw [h,kh] at he;omega))
   (fun z hz hm=>by simp at hz;subst hz;exact (sM hy).2 (tP ((xg z).mp hm)))
   (aS h1) h2
  have hd:(i+C'.length-(i+1)%L)%C'.length=L-1:=by
   rw [xf];by_cases hl:i+1=L
   · rw [hl,kh,Nat.sub_zero,show i+L=(L-1)+L by omega,kj,qz (by omega)]
   · rw [qz (by omega:i+1<L),show i+L-(i+1)=L-1 by omega,qz (by omega)]
  exact zb (L+1) (by omega) ⟨Cy,hCy,by rw [hCyl,hd];simp;omega⟩
 have zh:∀ x∈X,dIn H zd x≤ q-1:=fun x hx=>by
  let zi:=(univ:Finset (Fin L)).filter fun i=>H.Adj x (C[i.val]'(by omega))
  have zj:dIn H zd x=zi.card:=by
   have zk:zi.image (fun i=>C[i.val]'(by omega))=zd.filter (H.Adj x):=by
    ext w;simp [zi,mI,mF,mUv,true_and,zd,q8]
    exact ⟨fun ⟨i,ha,he⟩=>he▸⟨gM _,ha⟩,fun ⟨hw,ha⟩=>by obtain ⟨i,hi,rfl⟩:=k0 hw;exact ⟨⟨i,by omega⟩,ha,rfl⟩⟩
   rw [dIn,← zk,w6];intro i j he;ext
   exact Fin.mk.inj ((nI hC.2.1) (a₁:=⟨i.val,by omega⟩) (a₂:=⟨j.val,by omega⟩) he)
  let sh:=zi.image fun i:Fin L=>(⟨(i.val+1)%L,nLt _ (by omega)⟩:Fin L)
  have hd:Disjoint zi sh:=dL.mpr fun j h1 h2=>by
   obtain ⟨i,hi,hji⟩:=mI.mp h2
   exact zg C hC za (fun _=>Iff.rfl) x hx i.val i.isLt ⟨(fM hi).2,by simpa [← q6 hji] using (fM h1).2⟩
  have zl:sh.card=zi.card:=w6 _ fun i j he=>by
   have hv:=q6 he;dsimp at hv;ext;by_cases hi:i.val+1<L<;>by_cases hj:j.val+1<L<;>[rw [qz hi,qz hj] at hv;rw [qz hi,show j.val+1=L by omega,kh] at hv;rw [show i.val+1=L by omega,kh,qz hj] at hv;rw [show i.val+1=L by omega,show j.val+1=L by omega] at hv]<;>omega
  have zm:(zi∪sh).card≤L:=by simpa using cLU (zi∪sh)
  rw [k6 hd,zl] at zm;omega
 have zn:∃ x∈X,dIn H zd x=q-1:=by
  by_contra hall;push Not at hall
  obtain ⟨A,hAs,hAc⟩:=kv (show q≤X.card by omega)
  obtain ⟨Cy,hCy,hCyl,_⟩:=jBC Hᶜ A zd (L-(q-2))
   (dL.mpr fun a ha hb=>(sM (hAs ha)).2 hb) (by omega) (by omega) (by omega)
   (fun a ha=>by have:=dCN H zd (fun h=>(sM (hAs ha)).2 h);have:=zh a (hAs ha);have:=hall a (hAs ha);omega)
  exact zc (2*q) le_rfl ⟨Cy,hCy,by omega⟩
 obtain ⟨x,hxX,hxd⟩:=zn
 have zo:x∉C:=fun h=>(sM hxX).2 (tP h)
 let I:Finset (Fin L):=univ.filter fun i=>H.Adj x (C[i.val]'(by omega))
 have zp:I.card=q-1:=by
  have zk:I.image (fun i=>C[i.val]'(by omega))=zd.filter (H.Adj x):=by
   ext w;simp [I,mI,mF,mUv,true_and,zd,q8]
   exact ⟨fun ⟨i,ha,he⟩=>he▸⟨gM _,ha⟩,fun ⟨hw,ha⟩=>by obtain ⟨i,hi,rfl⟩:=k0 hw;exact ⟨⟨i,by omega⟩,ha,rfl⟩⟩
  have hc:=hxd;rw [dIn,← zk,w6] at hc
  · exact hc
  · intro i j he;ext;exact Fin.mk.inj ((nI hC.2.1) (a₁:=⟨i.val,by omega⟩) (a₂:=⟨j.val,by omega⟩) he)
 let zq:Finset (Fin L):=I∪I.image fun i=>(⟨(i.val+1)%L,nLt _ (by omega)⟩:Fin L)
 have zr:zq.card=2*q-2:=by
  have hd:Disjoint I (I.image fun i:Fin L=>(⟨(i.val+1)%L,nLt _ (by omega)⟩:Fin L)):=
   dL.mpr fun j h1 h2=>by obtain ⟨i,hi,hji⟩:=mI.mp h2;exact zg C hC za (fun _=>Iff.rfl) x hxX i.val i.isLt ⟨(fM hi).2,by simpa [← q6 hji] using (fM h1).2⟩
  rw [k6 hd,w6];· omega
  · intro i j he;have hv:=q6 he;dsimp at hv;ext;by_cases hi:i.val+1<L<;>by_cases hj:j.val+1<L<;>[rw [qz hi,qz hj] at hv;rw [qz hi,show j.val+1=L by omega,kh] at hv;rw [show i.val+1=L by omega,kh,qz hj] at hv;rw [show i.val+1=L by omega,show j.val+1=L by omega] at hv]<;>omega
 have zs:∃ rot:ℕ,∀ j (hj:j< q-1),H.Adj x (C[(rot+2*j)%L]'(by rw [za];exact nLt _ (by omega))):=by
  have zt:∀ (r:ℕ),(∀ k (hk:k< q-1),(⟨(r+2*k)%L,nLt _ (by omega)⟩:Fin L)∈zq)→
    (⟨(r+L-1)%L,nLt _ (by omega)⟩:Fin L)∉I→
    ∀ k (hk:k< q-1),H.Adj x (C[(r+2*k)%L]'(by rw [za];exact nLt _ (by omega))):=fun r hmem hnlast k=>by
   have zu:∀ k (hk:k< q-1),H.Adj x (C[(r+2*k)%L]'(by rw [za];exact nLt _ (by omega)))∧¬ H.Adj x (C[(r+2*k+1)%L]'(by rw [za];exact nLt _ (by omega))):=by
    intro k;induction k with
    | zero=>
     intro _;have h0:H.Adj x (C[r%L]'(by rw [za];exact nLt _ (by omega))):=by
      have zv:(⟨r%L,nLt _ (by omega)⟩:Fin L)∈I∪I.image (fun i=>(⟨(i.val+1)%L,nLt _ (by omega)⟩:Fin L)):=by simpa [zq] using hmem 0 (by omega)
      rcases mU.mp zv with h1|h2
      · exact (fM h1).2
      · obtain ⟨i,hi,he⟩:=mI.mp h2;have hv:=q6 he;dsimp at hv
        have zw:(r+L-1)%L=(r%L+L-1)%L:=by rw [show r+L-1=r+(L-1) by omega,show r%L+L-1=r%L+(L-1) by omega,nMM]
        have zx:i.val=(r+L-1)%L:=by
         rw [zw];have zy:r%L<L:=nLt _ (by omega)
         by_cases hi1:i.val+1<L
         · rw [qz hi1] at hv
           by_cases hr0:r%L=0
           · rw [hr0] at hv ⊢;simp [qz (by omega:L-1<L)] at *
           · rw [show r%L+L-1=(r%L-1)+L by omega,kj,qz (by omega)];omega
         · rw [show i.val+1=L by omega,kh] at hv
           by_cases hr0:r%L=0
           · rw [hr0,Nat.zero_add,qz (by omega)];omega
           · rw [show r%L+L-1=(r%L-1)+L by omega,kj,qz (by omega)];omega
        have:i=⟨(r+L-1)%L,nLt _ (by omega)⟩:=Fin.ext zx
        exact absurd (this▸hi) hnlast
     exact ⟨by simpa using h0,fun h1=>zg C hC za (fun _=>Iff.rfl) x hxX (r%L) (nLt _ (by omega)) ⟨h0,by simpa [uo,un] using h1⟩⟩
    | succ k ihk=>
     intro hk;have ⟨_,hprev⟩:=ihk (by omega)
     have h0:H.Adj x (C[(r+2*(k+1))%L]'(by rw [za];exact nLt _ (by omega))):=by
      rcases mU.mp (show (⟨(r+2*(k+1))%L,nLt _ (by omega)⟩:Fin L)∈I∪I.image (fun i=>(⟨(i.val+1)%L,nLt _ (by omega)⟩:Fin L)) from hmem (k+1) hk) with h1|h2
      · exact (fM h1).2
      · obtain ⟨i,hi,he⟩:=mI.mp h2;have hv:=q6 he;dsimp at hv
        have h1:(r+2*(k+1))%L=((r+2*k+1)%L+1)%L:=by rw [nMM];exact congrArg (·%L) (by omega)
        rw [h1] at hv;have:i.val=(r+2*k+1)%L:=by have zy:(r+2*k+1)%L<L:=nLt _ (by omega);by_cases hi:i.val+1<L<;>by_cases hr:(r+2*k+1)%L+1<L<;>[rw [qz hi,qz hr] at hv;rw [qz hi,show (r+2*k+1)%L+1=L by omega,kh] at hv;rw [show i.val+1=L by omega,kh,qz hr] at hv;rw [show i.val+1=L by omega,show (r+2*k+1)%L+1=L by omega] at hv]<;>omega
        exact (hprev (by simpa only [this] using (fM hi).2)).elim
     exact ⟨h0,fun h1=>zg C hC za (fun _=>Iff.rfl) x hxX ((r+2*(k+1))%L) (nLt _ (by omega)) ⟨h0,by simpa [uo,un] using h1⟩⟩
   exact fun hk=>(zu k hk).1
  by_cases hLo:L=2*q-1
  · obtain ⟨s,hs⟩:=kf.mp (by have:=ky (ug zq);simp at this;omega:0<(univ \ zq).card)
    have zz:s∉zq:=(sM hs).2;refine ⟨s.val+1,zt (s.val+1) (fun k hk=>by
     by_contra hc;have xa:zq⊆(univ.erase s).erase ⟨(s.val+1+2*k)%L,nLt _ (by omega)⟩:=fun a ha=>
      mE.mpr ⟨fun h=>hc (h▸ha),mE.mpr ⟨fun h=>zz (h▸ha),mUv _⟩⟩
     have xb:(⟨(s.val+1+2*k)%L,nLt _ (by omega)⟩:Fin L)≠s:=fun h=>by
      have:=q6 h;dsimp at this;exact (lt_or_ge (s.val+1+2*k) L).elim (fun h1=>by rw [qz h1] at this;omega) (fun h1=>by rw [uw h1,qz (by omega)] at this;omega)
     have:=kk xa;rw [cEr (mE.mpr ⟨xb,mUv _⟩),cEr (mUv _)] at this;simp at this;omega)
     (fun h=>by have xc:(⟨(s.val+1+L-1)%L,nLt _ (by omega)⟩:Fin L)=s:=Fin.ext (by dsimp;rw [show s.val+1+L-1=s.val+L by omega,kj,qz s.isLt]);exact zz (q3 _ (xc▸h)))⟩
  · have xd:zq=univ:=eq_univ_of_card zq (by simp [zr];omega)
    obtain ⟨i0,hi0⟩:=kf.mp (by omega:0<I.card)
    exact ⟨i0.val,zt i0.val (fun _ _=>xd.symm▸mUv _) (fun hLt=>
     zg C hC za (fun _=>Iff.rfl) x hxX ((i0.val+L-1)%L) (nLt _ (by omega))
      ⟨(fM hLt).2,by simpa [show ((i0.val+L-1)%L+1)%L=i0.val by rw [nMM,show i0.val+L-1+1=i0.val+L by omega,kj,qz i0.isLt]] using (fM hi0).2⟩)⟩
 obtain ⟨rot,hrot⟩:=zs
 let C':=C.drop (rot%C.length)++C.take (rot%C.length);have xe:IC H C':=uc hC rot
 have xf:C'.length=L:=by dsimp [C'];simp [kt,ke,kg];omega
 have xg:=kr (l:=C) rot
 have xh:=nI xe.2.1;have xi:∀ j (hj:j< q-1),H.Adj x (C'[2*j]'(by omega)):=fun j hj=>by
  dsimp [C'];rw [kc _ _ (by omega) (by omega)];simpa only [za] using hrot j hj
 have xj:=zg C' xe xf xg
 have xk:∀ y∈X,y∉C':=fun y hy hm=>(sM hy).2 (tP ((xg y).mp hm))
 let U:Finset V:=(univ:Finset (Fin (q-1))).image fun j=>C'[2*j.val+1]'(by omega)
 have xl:U.card=q-1:=by
  rw [w6];· simp
  · intro a b he;ext;have:=q6 (xh (a₁:=⟨2*a.val+1,by omega⟩) (a₂:=⟨2*b.val+1,by omega⟩) he);dsimp at this;omega
 have xm:U⊆zd:=fun u hu=>by obtain ⟨j,_,rfl⟩:=mI.mp hu;exact tP ((xg _).mp (gM _))
 have xn:∀ a b (ha:a< q-1) (hb:b< q-1),a≠b→Hᶜ.Adj (C'[2*a+1]'(by omega)) (C'[2*b+1]'(by omega)):=by
  intro a b ha hb hab
  have xo:C'[2*a+1]'(by omega)≠C'[2*b+1]'(by omega):=fun h=>hab (by have:=q6 (xh (a₁:=⟨2*a+1,by omega⟩) (a₂:=⟨2*b+1,by omega⟩) h);dsimp at this;omega)
  refine ⟨xo,fun wa=>?_⟩
  have hc:∀ a' b' (wa:a'< q-1) (hb':b'< q-1),a'< b'→H.Adj (C'[2*a' +1]'(by omega)) (C'[2*b' +1]'(by omega))→False:=fun a' b' wa hb' hlt hadj=>by
   obtain ⟨Cy,hCy,hCyl⟩:=cCA (M:=[]) xe iPNl (a:=2*a') (b:=2*b') (by omega) (by omega)
    (xk x hxX) (by simp) (by simp) (xi a' wa) (xi b' hb')
    (fun _=>by simpa [xf,qz (by omega:2*b' +1<L)] using aS hadj)
    (fun h=>absurd rfl h) (fun h=>absurd rfl h)
   exact zb (L+1) (by omega) ⟨Cy,hCy,by simp [xf] at hCyl;exact hCyl⟩
  exact (Nat.lt_or_gt_of_ne hab).elim (fun h=>hc a b ha hb h wa) (fun h=>hc b a hb ha h (aS wa))
 have xp:∀ y∈X.erase x,∀ a b (ha:a< q-1) (hb:b< q-1),a≠b→¬ (H.Adj y (C'[2*a+1]'(by omega))∧H.Adj y (C'[2*b+1]'(by omega))):=by
  intro y hy a b ha hb hab ⟨h1,h2⟩
  have hc:∀ a' b' (wa:a'< q-1) (hb':b'< q-1),a'< b'→H.Adj y (C'[2*a' +1]'(by omega))→H.Adj y (C'[2*b' +1]'(by omega))→False:=fun a' b' wa hb' hlt ha1 hb1=>by
   obtain ⟨Cy,hCy,hCyl⟩:=cCA (M:=[y]) xe (iPS y) (a:=2*a') (b:=2*b') (by omega) (by omega)
    (xk x hxX) (by simp [(eM hy).1.symm])
    (fun z hz=>by simp at hz;subst hz;exact xk z (fE hy))
    (xi a' wa) (xi b' hb') (fun h=>by simp at h)
    (fun _=>by simpa [xf,qz (by omega:2*b' +1<L)] using aS hb1)
    (fun _=>by simpa using ha1)
   exact zb (L+2) (by omega) ⟨Cy,hCy,by simp [xf] at hCyl;omega⟩
  exact (Nat.lt_or_gt_of_ne hab).elim (fun h=>hc a b ha hb h h1 h2) (fun h=>hc b a hb ha h h2 h1)
 let f:V→Option V:=fun y=>if h:∃ u∈U,H.Adj y u then some h.choose else none
 have xq:∀ y∈X.erase x,∀ u∈U,f y≠some u→Hᶜ.Adj y u:=fun y hy u hu xo=>by
  refine ⟨fun he=>(sM (fE hy)).2 (he▸xm hu),fun ha=>?_⟩
  have xr:∃ u'∈U,H.Adj y u':=⟨u,hu,ha⟩
  have xc:xr.choose=u:=by
   obtain ⟨i,_,hi⟩:=mI.mp xr.choose_spec.1;obtain ⟨j,_,hj⟩:=mI.mp hu
   by_contra h';exact xp y hy i.val j.val i.isLt j.isLt (fun h=>h' (by rw [← hi,← hj];congr 1;omega)) ⟨hi.symm▸xr.choose_spec.2,hj.symm▸ha⟩
  exact xo (by simp [f,xr,xc])
 have xs:∀ u∈U,Hᶜ.Adj x u:=fun u hu=>by
  obtain ⟨j,_,rfl⟩:=mI.mp hu
  exact ⟨fun h=>zo ((xg x).mp (h▸gM _)),fun ha=>xj x hxX (2*j.val) (by omega) ⟨xi j.val j.isLt,by simpa only [qz (by omega:2*j.val+1<L)] using ha⟩⟩
 let XR:=(X.erase x).filter (Hᶜ.Adj x);let XB:=(X.erase x).filter (H.Adj x);have xt:XR∪XB=X.erase x:=by
  ext y;simp [XR,XB,mU,mF,cpAd]
  exact ⟨fun h=>h.elim And.left And.left,fun hy=>if ha:H.Adj x y then Or.inr ⟨hy,ha⟩ else Or.inl ⟨hy,Ne.symm hy.1,ha⟩⟩
 have xu:∀ y∈XB,∀ u∈U,Hᶜ.Adj y u:=fun y hy u hu=>by
  obtain ⟨vp,vq⟩:=fM hy;obtain ⟨j,_,rfl⟩:=mI.mp hu
  refine ⟨fun h=>(sM (fE vp)).2 (tP ((xg _).mp (h▸gM _))),fun wg=>?_⟩
  obtain ⟨Cy,hCy,hCyl⟩:=cIA xe (k2 (iPS y) (by simp [(eM vp).1.symm]) (fun _=>vq)) (by simp)
   (a:=2*j.val+1) (b:=2*j.val) (by omega) (by omega) (by omega)
   (fun z hz=>by simp at hz;rcases hz with rfl|rfl<;>[exact zo ∘ (xg _).mp;exact xk _ (fE vp)])
   (aS (xi j.val j.isLt)) wg
  have hd:(2*j.val+C'.length-(2*j.val+1))%C'.length=L-1:=by
   rw [xf,show 2*j.val+L-(2*j.val+1)=L-1 by omega,qz (by omega)]
  exact zb (L+2) (by omega) ⟨Cy,hCy,by rw [hCyl,hd];simp;omega⟩
 by_cases hLo:L=2*q-1
 · let T:=insert (C'[2*q-2]'(by omega)) U
   have xv:C'[2*q-2]'(by omega)∉U:=fun h=>by obtain ⟨j,_,he⟩:=mI.mp h;have:=q6 (xh (a₁:=⟨2*j.val+1,by omega⟩) (a₂:=⟨2*q-2,by omega⟩) he);dsimp at this;omega
   have xw:T.card=q:=by rw [kw xv,xl];omega
   have xx:T⊆zd:=iSb (tP ((xg _).mp (gM _))) xm
   have xy:∀ y∈X.erase x,∀ t1∈T,∀ t2∈T,t1≠t2→¬ (H.Adj y t1∧H.Adj y t2):=fun y hy t1 ht1 t2 ht2 xo ⟨h1,h2⟩=>by
    have xz:∀ a (ha:a< q-2),¬ (H.Adj y (C'[2*q-2]'(by omega))∧H.Adj y (C'[2*a+1]'(by omega))):=fun a ha ⟨ha1,ha2⟩=>by
     obtain ⟨Cy,hCy,hCyl⟩:=cCA (M:=[x]) xe (iPS x) (a:=2*a+1) (b:=2*q-2) (by omega) (by omega)
      (xk y (fE hy)) (by simp [(eM hy).1]) (fun z hz=>by simp at hz;subst hz;exact xk z hxX)
      ha2 ha1 (fun h=>by simp at h)
      (fun _=>by simpa [xf,show (2*q-2+1)%L=0 by rw [show 2*q-2+1=L by omega,kh]] using aS (xi 0 (by omega)))
      (fun _=>by simpa [show 2*(a+1)=2*a+2 by omega] using xi (a+1) (by omega))
     exact zb (L+2) (by omega) ⟨Cy,hCy,by simp [xf] at hCyl;omega⟩
    rcases kd.mp ht1 with rfl|h1U<;>rcases kd.mp ht2 with rfl|h2U
    · exact xo rfl
    · obtain ⟨a,_,rfl⟩:=mI.mp h2U
      by_cases hl:a.val=q-2
      · exact xj y (fE hy) (2*q-3) (by omega) ⟨by simpa [show 2*a.val+1=2*q-3 by omega] using h2,by simpa only [show 2*q-3+1=2*q-2 by omega,qz (by omega:2*q-2<L)] using h1⟩
      · exact xz a.val (by omega) ⟨h1,h2⟩
    · obtain ⟨a,_,rfl⟩:=mI.mp h1U
      by_cases hl:a.val=q-2
      · exact xj y (fE hy) (2*q-3) (by omega) ⟨by simpa [show 2*a.val+1=2*q-3 by omega] using h1,by simpa only [show 2*q-3+1=2*q-2 by omega,qz (by omega:2*q-2<L)] using h2⟩
      · exact xz a.val (by omega) ⟨h2,h1⟩
    · obtain ⟨a,_,rfl⟩:=mI.mp h1U;obtain ⟨b,_,rfl⟩:=mI.mp h2U
      exact xp y hy a.val b.val a.isLt b.isLt (fun h=>xo (by simp [h])) ⟨h1,h2⟩
   let fT:V→Option V:=fun y=>if h:∃ t∈T,H.Adj y t then some h.choose else none
   have ya:∀ y∈X.erase x,∀ t∈T,fT y≠some t→Hᶜ.Adj y t:=fun y hy t ht xo=>by
    refine ⟨fun he=>(sM (fE hy)).2 (he▸xx ht),fun ha=>?_⟩
    have xr:∃ t'∈T,H.Adj y t':=⟨t,ht,ha⟩
    have xc:xr.choose=t:=by by_contra h';exact xy y hy xr.choose xr.choose_spec.1 t ht h' ⟨xr.choose_spec.2,ha⟩
    exact xo (by simp [fT,xr,xc])
   have yb:∀ t∈T,Hᶜ.Adj x t:=fun t ht=>(kd.mp ht).elim
    (fun he=>he▸⟨fun h=>zo ((xg x).mp (h▸gM _)),fun ha=>xj x hxX (2*q-2) (by omega) ⟨ha,by simpa only [show (2*q-2+1)%L=0 by rw [show 2*q-2+1=L by omega,kh]] using xi 0 (by omega)⟩⟩)
    (xs t)
   by_cases hbig:∃ t0∈T,q≤((X.erase x).filter fun y=>fT y=some t0).card
   · obtain ⟨t0,ht0,hfib⟩:=hbig
     let F0:=(X.erase x).filter fun y=>fT y=some t0
     have yc:F0⊆XR:=fun y hy=>by
      have ⟨vp,hyf⟩:=fM hy
      refine mF.mpr ⟨vp,(eM vp).1.symm,fun vq=>?_⟩
      have xr:∃ t'∈T,H.Adj y t':=by by_contra hc;simp [fT,hc] at hyf
      have yd:H.Adj y t0:=by simp [fT,xr,Option.some.injEq] at hyf;rw [← hyf];exact xr.choose_spec.2
      rcases kd.mp ht0 with rfl|htU
      · obtain ⟨Cy,hCy,hCyl⟩:=cIA xe (k2 (iPS x) (by simp [(eM vp).1]) (fun _=>aS vq)) (by simp)
         (a:=0) (b:=2*q-2) (by omega) (by omega) (by omega)
         (fun z hz=>by simp at hz;rcases hz with rfl|rfl<;>[exact xk _ (fE vp);exact zo ∘ (xg _).mp])
         (aS yd) (xi 0 (by omega))
        have hd:(2*q-2+C'.length-0)%C'.length=L-1:=by rw [xf,Nat.sub_zero,show 2*q-2+L=(L-1)+L by omega,kj,qz (by omega)]
        exact zb (L+2) (by omega) ⟨Cy,hCy,by rw [hCyl,hd];simp;omega⟩
      · exact (xu y (mF.mpr ⟨vp,vq⟩) t0 htU).2 yd
     have ye:∃ tl∈T.erase t0,Hᶜ.Adj t0 tl:=by
      rcases kd.mp ht0 with rfl|htU
      · have xo:C'[2*q-2]'(by omega)≠C'[1]'(by omega):=fun h=>by have:=q6 (xh (a₁:=⟨2*q-2,by omega⟩) (a₂:=⟨1,by omega⟩) h);dsimp at this;omega
        refine ⟨C'[1]'(by omega),mE.mpr ⟨xo.symm,q2 (mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩)⟩,⟨xo,fun ha=>?_⟩⟩
        let yf:=(C'.drop 2).reverse
        have yg:yf.length=L-2:=by simp [yf,ke,xf]
        have yh:∀ k (hk:k<2),C'[k]'(by omega)∉yf:=fun k hk hm=>by
         obtain ⟨j,hj,he⟩:=k0 (w9.mp hm);rw [ko] at he
         have:=q6 (xh (a₁:=⟨2+j,by simp [ke] at hj;omega⟩) (a₂:=⟨k,by omega⟩) he);dsimp at this;omega
        let Cy:=x::C'[0]'(by omega)::C'[1]'(by omega)::yf
        have yi:IP H Cy:=k2
         (k2 (k2 (iPR (y4 (by simpa using kp xe le_rfl) 2))
          (yh 1 (by omega)) (fun _=>by rw [ku];dsimp [yf];rw [k3];simp [ke,ko,xf];exact aS (by convert ha using 2;congr 1;omega)))
          (fun h=>by simp at h;rcases h with he|hm<;>[exact absurd (q6 (xh (a₁:=⟨0,by omega⟩) (a₂:=⟨1,by omega⟩) he)) (by dsimp;omega);exact yh 0 (by omega) hm])
          (fun _=>by simpa [xf,qz (by omega:1<L)] using xe.2.2 0 (by omega)))
         (fun h=>by simp at h;rcases h with he|he|hm<;>[exact xk x hxX (he▸gM _);exact xk x hxX (he▸gM _);exact xk x hxX (kx (w9.mp hm))])
         (fun _=>xi 0 (by omega))
        exact zb (L+1) (by omega) ⟨Cy,w4 yi (by simp [Cy,yg]) (by
         rw [show Cy[Cy.length-1]'(by simp [Cy,yg])=C'[2]'(by omega) by
          have he:Cy[Cy.length-1]'(by simp [Cy,yg])=Cy[(L-3)+3]'(by simp [Cy,yg];omega):=by congr 1;simp [Cy,yg];omega
          rw [he];dsimp [Cy,yf];rw [k3];simp [ke,ko,xf];congr 1;omega]
         exact aS (xi 1 (by omega))),by simp [Cy,yg];omega⟩
      · obtain ⟨a,_,rfl⟩:=mI.mp htU
        let b:Fin (q-1):=⟨if a.val=0 then 1 else 0,by split_ifs<;>omega⟩
        have yj:=xn a.val b.val a.isLt b.isLt (by dsimp [b];split_ifs<;>omega)
        exact ⟨C'[2*b.val+1]'(by omega),mE.mpr ⟨yj.1.symm,q2 (mI.mpr ⟨b,mUv _,rfl⟩)⟩,yj⟩
     obtain ⟨tl,htl_m,ht0_tl⟩:=ye
     let yk:=(T.erase t0).erase tl
     have yl:yk.card=q-2:=by rw [cEr htl_m,cEr ht0,xw];omega
     obtain ⟨Rset,hRs,hRc⟩:=kv (show q-1≤F0.card by dsimp [F0];omega)
     let rL:=Rset.toList;let tL:=yk.toList
     have ym:rL.length=q-1:=by simp [rL,hRc]
     have yn:tL.length=q-2:=by simp [tL,yl]
     have yo:∀ r∈Rset,∀ t∈T.erase t0,Hᶜ.Adj r t:=fun r hr t ht=>
      ya r (fM (hRs hr)).1 t (fE ht) (by rw [(fM (hRs hr)).2];exact fun h=>(eM ht).1 (w5 h).symm)
     let g:Fin (2*q)→V:=fun i=>
      if h0:i.val=0 then t0 else if h1:i.val=1 then x else if hl:i.val=2*q-1 then tl
      else if he:i.val%2=0 then rL[i.val / 2-1]'(by omega) else tL[i.val / 2-1]'(by omega)
     have yp:∀ j (hj:j< q-1),rL[j]'(by omega)∈X.erase x:=fun j hj=>(fM (hRs (tM (gM _)))).1
     have yq:∀ j (hj:j< q-2),tL[j]'(by omega)∈yk:=fun j hj=>tM (gM _)
     have yr:∀ t∈T,∀ y∈X,t≠y:=fun t ht y hy he=>(sM hy).2 (he▸xx ht)
     have ys:fI g:=fun i j he=>by
      have hp:∀ a b:Fin (2*q),a.val< b.val→ g a=g b→False:=fun a b hlt he'=>by
       dsimp only [g] at he';split_ifs at he'<;>try omega
       · exact yr t0 ht0 x hxX he'
       · exact (eM htl_m).1 he'.symm
       · exact yr t0 ht0 _ (fE (yp _ (by omega))) he'
       · exact (eM (fE (yq _ (by omega)))).1 he'.symm
       · exact yr tl (fE htl_m) x hxX he'.symm
       · exact (eM (yp _ (by omega))).1 he'.symm
       · exact yr _ (fE (fE (yq _ (by omega)))) x hxX he'.symm
       · exact yr tl (fE htl_m) _ (fE (yp (a.val / 2-1) (by omega))) he'.symm
       · have:=q6 ((nI (show rL.Nodup from km Rset)) (a₁:=⟨a.val / 2-1,by omega⟩) (a₂:=⟨b.val / 2-1,by omega⟩) he');dsimp at this;omega
       · exact yr _ (fE (fE (yq _ (by omega)))) _ (fE (yp _ (by omega))) he'.symm
       · exact (eM (yq (a.val / 2-1) (by omega))).1 he'
       · exact yr _ (fE (fE (yq _ (by omega)))) _ (fE (yp _ (by omega))) he'
       · have:=q6 ((nI (show tL.Nodup from km yk)) (a₁:=⟨a.val / 2-1,by omega⟩) (a₂:=⟨b.val / 2-1,by omega⟩) he');dsimp at this;omega
      exact (lt_trichotomy i.val j.val).elim (fun h=>(hp i j h he).elim) (fun h=>h.elim Fin.ext (fun h'=>(hp j i h' he.symm).elim))
     exact zc (2*q) le_rfl ⟨List.ofFn g,iCF (by omega) g ys (fun i hi=>by
      dsimp [g];by_cases h0:i=0
      · subst h0;simp [qz (by omega:1<2*q),aS (yb t0 ht0)]
      by_cases h1:i=1
      · subst h1;simp [qz (by omega:2<2*q),show 2≠2*q-1 by omega];exact (fM (yc (hRs (tM (gM _))))).2
      by_cases hl1:i=2*q-2
      · subst hl1;simp [show 2*q-2≠0 by omega,show 2*q-2≠1 by omega,show 2*q-2≠2*q-1 by omega,show (2*q-2)%2=0 by omega,qz (by omega:2*q-2+1<2*q),show 2*q-2+1=2*q-1 by omega,show 2*q-1≠0 by omega,show q≠1 by omega];exact yo _ (tM (gM _)) tl htl_m
      by_cases hl:i=2*q-1
      · subst hl;simp [show 2*q-1≠0 by omega,show 2*q-1≠1 by omega,show (2*q-1+1)%(2*q)=0 by rw [show 2*q-1+1=2*q by omega,kh]];exact aS ht0_tl
      simp only [qz (by omega:i+1<2*q)];simp [h0,h1,hl,show i+1≠0 by omega,show i+1≠1 by omega,show i+1≠2*q-1 by omega]
      by_cases he:i%2=0
      · simp [he,show (i+1)%2≠0 by omega,show (i+1) / 2=i / 2 by omega];exact yo _ (tM (gM _)) _ (fE (yq _ (by omega)))
      · simp [he,show (i+1)%2=0 by omega];exact aS (yo _ (tM (gM _)) _ (fE (yq _ (by omega))))),by simp⟩
   · push Not at hbig
     obtain ⟨Cy,hCy,hCyl⟩:=cFF Hᶜ (x:=x) (U:=T) (X':=X.erase x)
      (dL.mpr fun a ha ht=>(sM ((kd.mp ha).elim (·▸hxX) (fE))).2 (xx ht))
      (nME x X) (by omega) (by rw [cEr hxX,zf,xw];omega)
      fT ya yb (fun t ht=>by have:=hbig t ht;omega)
     exact zc (2*q) le_rfl ⟨Cy,hCy,by omega⟩
 ·
   have yt:L=2*q-2:=by omega
   let W:Finset V:=(univ:Finset (Fin (q-1))).image fun j=>C'[2*j.val]'(by omega)
   have yu:W.card=q-1:=by
    rw [w6];· simp
    · intro a b he;ext;have:=q6 (xh (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨2*b.val,by omega⟩) he);dsimp at this;omega
   have yv:Disjoint W U:=dL.mpr fun z h1 h2=>by
    obtain ⟨i,_,rfl⟩:=mI.mp h1;obtain ⟨j,_,he⟩:=mI.mp h2
    have:=q6 (xh (a₁:=⟨2*j.val+1,by omega⟩) (a₂:=⟨2*i.val,by omega⟩) he);dsimp at this;omega
   have yw:W⊆zd:=fun z hz=>by obtain ⟨j,_,rfl⟩:=mI.mp hz;exact tP ((xg _).mp (gM _))
   have yx:∀ (M:List V) (hM:IP H M) (hMne:M≠[]),2≤M.length→(∀ a∈M,a∈X)→
     M.head hMne=x→∀ j (hj:j< q-1),¬ H.Adj (M.getLast hMne) (C'[2*j]'(by omega)):=fun M hM hMne hM2 hMX hMh j hj hLt=>by
    let a:=(2*j+2)%L
    have yy:a=2*((j+1)%(q-1)):=by
     exact (lt_or_eq_of_le (show j+1≤ q-1 by omega)).elim (fun h=>by dsimp [a];rw [qz h,qz (by omega)];omega) (fun h=>by dsimp [a];rw [h,kh,show 2*j+2=L by omega,kh])
    obtain ⟨Cy,hCy,hCyl⟩:=cIA xe (iPR hM) (by simp [hMne]) (a:=a) (b:=2*j) (by rw [xf];exact nLt _ (by omega)) (by omega)
     (by exact (lt_or_eq_of_le (show 2*j+2≤L by omega)).elim (fun h=>by dsimp [a];rw [qz h];omega) (fun h=>by dsimp [a];rw [h,kh];omega))
     (fun z hz=>xk z (hMX z (w9.mp hz))) (by rw [List.head_reverse];exact aS hLt)
     (by rw [List.getLast_reverse,hMh];simpa only [yy] using xi ((j+1)%(q-1)) (nLt _ (by omega)))
    have hd:(2*j+C'.length-a)%C'.length=L-2:=by
     rw [xf];by_cases hl:j+1=q-1
     · have yz:a=0:=by dsimp [a];rw [show 2*j+2=L by omega,kh]
       rw [yz,Nat.sub_zero,show 2*j+L=(L-2)+L by omega,kj,qz (by omega)]
     · have wa:a=2*j+2:=qz (by omega)
       rw [wa,show 2*j+L-(2*j+2)=L-2 by omega,qz (by omega)]
    exact zb (L-1+M.length) (by omega) ⟨Cy,hCy,by rw [hCyl,hd,y9];omega⟩
   have wb:∀ u∈U,((X.erase x).filter fun y=>f y=some u).card≤ q-1:=fun u hu=>by
    by_contra hc;obtain ⟨a,_,rfl⟩:=mI.mp hu
    let F0:=(X.erase x).filter fun y=>f y=some (C'[2*a.val+1]'(by omega))
    let T':=insert (C'[2*a.val]'(by omega)) (insert (C'[(2*a.val+2)%L]'(by rw [xf];exact nLt _ (by omega))) (U.erase (C'[2*a.val+1]'(by omega))))
    have wc:C'[2*a.val]'(by omega)≠C'[(2*a.val+2)%L]'(by rw [xf];exact nLt _ (by omega)):=fun he=>by
     have:=q6 (xh (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨(2*a.val+2)%L,by rw [xf];exact nLt _ (by omega)⟩) he);dsimp at this;exact (lt_or_eq_of_le (show 2*a.val+2≤L by omega)).elim (fun h=>by rw [qz h] at this;omega) (fun h=>by rw [h,kh] at this;omega)
    have wd:T'.card=q:=by
     rw [kw (fun h=>(kd.mp h).elim wc fun hU'=>by obtain ⟨j,_,he⟩:=mI.mp (fE hU');have:=q6 (xh (a₁:=⟨2*j.val+1,by omega⟩) (a₂:=⟨2*a.val,by omega⟩) he);dsimp at this;omega),
       kw (fun hU'=>by obtain ⟨j,_,he⟩:=mI.mp (fE hU');have:=q6 (xh (a₁:=⟨2*j.val+1,by omega⟩) (a₂:=⟨(2*a.val+2)%L,by rw [xf];exact nLt _ (by omega)⟩) he);dsimp at this;exact (lt_or_eq_of_le (show 2*a.val+2≤L by omega)).elim (fun h=>by rw [qz h] at this;omega) (fun h=>by rw [h,kh] at this;omega)),
       cEr hu,xl];omega
    have we:T'⊆zd:=fun z hz=>by
     simp [T'] at hz;rcases hz with rfl|rfl|hU'<;>[exact tP ((xg _).mp (gM _));exact tP ((xg _).mp (gM _));exact xm hU'.2]
    have wf:Disjoint F0 T':=dL.mpr fun y h1 h2=>(sM (fE (fM h1).1)).2 (we h2)
    obtain ⟨Cy,hCy,hCyl,_,_⟩:=iCB (G:=Hᶜ) (k:=q) (by omega) (by dsimp [F0];omega) (by omega) wf fun y hy t ht=>by
     have ⟨vp,hyf⟩:=fM hy
     have xr:∃ u'∈U,H.Adj y u':=by by_contra hc';simp [f,hc'] at hyf
     have wg:H.Adj y (C'[2*a.val+1]'(by omega)):=by simp [f,xr,Option.some.injEq] at hyf;rw [← hyf];exact xr.choose_spec.2
     rcases kd.mp ht with rfl|ht'
     · exact ⟨fun he=>dL.mp wf hy (he▸ht),fun hyw=>xj y (fE vp) (2*a.val) (by omega) ⟨hyw,by simpa only [qz (by omega:2*a.val+1<L)] using wg⟩⟩
     rcases kd.mp ht' with rfl|htU
     · exact ⟨fun he=>dL.mp wf hy (he▸ht),fun hyw=>xj y (fE vp) (2*a.val+1) (by omega) ⟨wg,hyw⟩⟩
     exact xq y vp t (fE htU) (by rw [hyf];exact fun h=>(eM htU).1 (w5 h).symm)
    exact zc (2*q) le_rfl ⟨Cy,hCy,hCyl⟩
   by_cases hred_edge:∃ r1∈XR,∃ r2∈(X.erase x).erase r1,Hᶜ.Adj r1 r2
   · obtain ⟨r1,hr1,r2,hr2,hr12⟩:=hred_edge
     have wh:=(fM hr1).1;have wi:=fE hr2;by_cases hq4:4≤ q
     · let X':=((X.erase x).erase r1).erase r2
       obtain ⟨Cy,hCy,hCyl⟩:=pFF Hᶜ (x:=x) (r1:=r1) (r2:=r2) (U:=U) (X':=X')
        (dL.mpr fun a ha hu=>(sM (by simp [X'] at ha;rcases ha with rfl|rfl|rfl|h'<;>[exact hxX;exact fE wh;exact fE wi;exact h'.2.2.2])).2 (xm hu))
        (eM wh).1.symm (eM wi).1.symm (eM hr2).1.symm
        (fun h=>(eM (fE (fE h))).1 rfl)
        (fun h=>(eM (fE h)).1 rfl) (nME r2 _)
        (by omega) (by dsimp [X'];rw [cEr hr2,cEr wh,cEr hxX,zf,xl];omega)
        f (fun y hy u hu xo=>xq y ((kd.mp hy).elim (·▸wi) (fun h'=>fE (fE h'))) u hu xo)
        xs (fM hr1).2 hr12 (fun u hu=>(kk (fSF _ fun y hy=>fE (fE hy))).trans ((wb u hu).trans xl.ge))
       exact zc (2*q) le_rfl ⟨Cy,hCy,by omega⟩
     · have wj:q=3:=by omega
       let u1:=C'[1]'(by omega);let u2:=C'[3]'(by omega)
       let w1:=C'[0]'(by omega);let w2:=C'[2]'(by omega)
       have wk:u1∈U:=mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩
       have wl:u2∈U:=mI.mpr ⟨⟨1,by omega⟩,mUv _,rfl⟩
       have wm:u1≠u2:=fun h=>by have:=q6 (xh (a₁:=⟨1,by omega⟩) (a₂:=⟨3,by omega⟩) h);dsimp at this;omega
       let Z:=(X.erase x).filter fun y=>f y=none
       let F1:=(X.erase x).filter fun y=>f y=some u1
       let F2:=(X.erase x).filter fun y=>f y=some u2
       have wn:Z.card+F1.card+F2.card=5:=by
        have xa:X.erase x=Z∪F1∪F2:=by
         ext y;simp only [Z,F1,F2,mU,mF]
         constructor
         · intro hy;cases hf:f y with
           | none=>exact Or.inl (Or.inl ⟨hy,rfl⟩)
           | some a=>
            have wo:a∈U:=by
             have xr:∃ u'∈U,H.Adj y u':=by by_contra hc';simp [f,hc'] at hf
             simp [f,xr,Option.some.injEq] at hf;exact hf▸xr.choose_spec.1
            obtain ⟨j,_,rfl⟩:=mI.mp wo
            rcases (show j.val=0∨j.val=1 by omega) with h0|h1<;>[exact Or.inl (Or.inr ⟨hy,by simp [u1,h0,hf]⟩);exact Or.inr ⟨hy,by simp [u2,h1,hf]⟩]
         · rintro ((⟨hy,_⟩|⟨hy,_⟩)|⟨hy,_⟩)<;>exact hy
        have hc:=congrArg Finset.card xa
        rw [k6 (dL.mpr fun y h1 h2=>(mU.mp h1).elim (fun h'=>by have wp:=(fM h').2;have wq:=(fM h2).2;rw [wp] at wq;cases wq) (fun h'=>wm (w5 ((fM h').2.symm.trans (fM h2).2)))),
          k6 (dL.mpr fun y h1 h2=>by have wp:=(fM h1).2;have wq:=(fM h2).2;rw [wp] at wq;cases wq),
          cEr hxX,zf] at hc;omega
       by_cases hz_ex:∃ z∈Z,z≠r1∧z≠r2
       · obtain ⟨z,hz,hzr1,hzr2⟩:=hz_ex
         have wr:=(fM hz).1;have ws:=(fM hz).2;obtain ⟨a,b,wo,hbU,hab,hfa⟩:∃ a b,a∈U∧b∈U∧a≠b∧f r2≠some a:=
          if h1:f r2=some u1 then ⟨u2,u1,wl,wk,wm.symm,by rw [h1];exact fun h=>wm (w5 h)⟩
          else ⟨u1,u2,wk,wl,wm,h1⟩
         have wt:∀ y∈X,∀ u∈U,y≠u:=fun y hy u hu he=>(sM hy).2 (he▸xm hu)
         exact zc 6 (by omega) ⟨[x,r1,r2,a,z,b],⟨by simp,by simp [
          (eM wh).1.symm,(eM wi).1.symm,wt x hxX a wo,(eM wr).1.symm,wt x hxX b hbU,
          (eM hr2).1.symm,wt r1 (fE wh) a wo,hzr1.symm,wt r1 (fE wh) b hbU,
          wt r2 (fE wi) a wo,hzr2.symm,wt r2 (fE wi) b hbU,
          (wt z (fE wr) a wo).symm,hab,wt z (fE wr) b hbU],
          fun i hi=>match i with
           | 0=>(fM hr1).2|1=>hr12|2=>xq r2 wi a wo hfa
           | 3=>aS (xq z wr a wo (by simp [ws]))|4=>xq z wr b hbU (by simp [ws])
           | 5=>by simpa using aS (xs b hbU)|_+6=>by simp only [k8,y7] at hi;omega⟩,by simp [wj]⟩
       · push Not at hz_ex
         have wu:Z.card≤2:=(kk (show Z⊆{r1,r2} from fun z hz=>by simp [kd,w0];exact (em (z=r1)).elim Or.inl (fun h1=>Or.inr (hz_ex z hz h1)))).trans ((ue _ _).trans (by simp))
         have wv:F1.card≤ q-1:=wb u1 wk;have ww:F2.card≤ q-1:=wb u2 wl
         have wx:∀ (j1 j2:ℕ) (hj1:j1<2) (hj2:j2<2),j1≠j2→
           2≤((X.erase x).filter fun y=>f y=some (C'[2*j1+1]'(by omega))).card→
           1≤((X.erase x).filter fun y=>f y=some (C'[2*j2+1]'(by omega))).card→False:=fun j1 j2 hj1 hj2 hjne h1 h2=>by
          let ua:=C'[2*j1+1]'(by omega);let ub:=C'[2*j2+1]'(by omega)
          have wy:ua≠ub:=fun h=>hjne (by have:=q6 (xh (a₁:=⟨2*j1+1,by omega⟩) (a₂:=⟨2*j2+1,by omega⟩) h);dsimp at this;omega)
          have wz:ub∈U:=mI.mpr ⟨⟨j2,by omega⟩,mUv _,rfl⟩
          obtain ⟨a1,ha1,a2,ha2,ha12⟩:=oLC.mp (by dsimp [ua];omega:1<((X.erase x).filter fun y=>f y=some ua).card)
          obtain ⟨b1,hb1⟩:=kf.mp (by dsimp [ub];omega:0<((X.erase x).filter fun y=>f y=some ub).card)
          have va:∀ y∈X.erase x,∀ m (hm:m<2),f y=some (C'[2*m+1]'(by omega))→∀ w∈W,Hᶜ.Adj y w:=fun y hy m hm hyf w hw=>by
           obtain ⟨t,_,rfl⟩:=mI.mp hw
           have xr:∃ u'∈U,H.Adj y u':=by by_contra hc';simp [f,hc'] at hyf
           have wg:H.Adj y (C'[2*m+1]'(by omega)):=by simp [f,xr,Option.some.injEq] at hyf;rw [← hyf];exact xr.choose_spec.2
           refine ⟨fun he=>xk y (fE hy) (he▸gM _),fun hyw=>?_⟩
           rcases (show t.val=m∨t.val=(m+1)%2 by omega) with h0|h1
           · exact xj y (fE hy) (2*m) (by omega) ⟨by simpa [h0] using hyw,by simpa only [qz (by omega:2*m+1<L)] using wg⟩
           · exact xj y (fE hy) (2*m+1) (by omega) ⟨wg,by simpa [show (2*m+1+1)%L=2*((m+1)%2) by rcases (show m=0∨m=1 by omega) with rfl|rfl<;>simp [yt,wj],h1] using hyw⟩
          have vb:w1∈W:=mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩
          have vc:w2∈W:=mI.mpr ⟨⟨1,by omega⟩,mUv _,rfl⟩
          have vd:w1≠w2:=fun h=>by have:=q6 (xh (a₁:=⟨0,by omega⟩) (a₂:=⟨2,by omega⟩) h);dsimp at this;omega
          have ve:=(fM ha1).1;have vf:=(fM ha1).2;have vg:=(fM ha2).1;have vh:=(fM ha2).2;have vi:=(fM hb1).1;have vj:=(fM hb1).2;have vk:∀ y∈X,∀ c∈zd,y≠c:=fun y hy c hc he=>(sM hy).2 (he▸hc)
          have vl:w1≠ub:=fun h=>dL.mp yv vb (h.symm▸wz)
          have vm:w2≠ub:=fun h=>dL.mp yv vc (h.symm▸wz)
          have vn:a1≠b1:=fun h=>wy (w5 (vf.symm.trans (h▸vj)))
          have vo:a2≠b1:=fun h=>wy (w5 (vh.symm.trans (h▸vj)))
          exact zc 6 (by omega) ⟨[w1,a1,ub,a2,w2,b1],⟨by simp,by simp [
           (vk a1 (fE ve) w1 (yw vb)).symm,vl,
           (vk a2 (fE vg) w1 (yw vb)).symm,vd,(vk b1 (fE vi) w1 (yw vb)).symm,
           vk a1 (fE ve) ub (xm wz),ha12,vk a1 (fE ve) w2 (yw vc),vn,
           (vk a2 (fE vg) ub (xm wz)).symm,vm.symm,
           (vk b1 (fE vi) ub (xm wz)).symm,vk a2 (fE vg) w2 (yw vc),
           vo,(vk b1 (fE vi) w2 (yw vc)).symm],
           fun i hi=>match i with
            | 0=>aS (va a1 ve j1 hj1 vf w1 vb)|1=>xq a1 ve ub wz (by rw [vf];exact fun h=>wy (w5 h))
            | 2=>aS (xq a2 vg ub wz (by rw [vh];exact fun h=>wy (w5 h)))|3=>va a2 vg j1 hj1 vh w2 vc
            | 4=>aS (va b1 vi j2 hj2 vj w2 vc)|5=>by simpa using va b1 vi j2 hj2 vj w1 vb|_+6=>by simp only [k8,y7] at hi;omega⟩,by simp [wj]⟩
         exact if h1:2≤F1.card then wx 0 1 (by omega) (by omega) (by omega) h1 (show 1≤F2.card by omega) else wx 1 0 (by omega) (by omega) (by omega) (show 2≤F2.card by omega) (show 1≤F1.card by omega)
   · push Not at hred_edge
     by_cases hXB_ne:XB.Nonempty
     · obtain ⟨y,hy⟩:=hXB_ne;have vp:=(fM hy).1;have vq:=(fM hy).2
       have vr:∀ z∈X.erase x,∀ w∈W,Hᶜ.Adj z w:=fun z hz w hw=>by
        obtain ⟨j,_,rfl⟩:=mI.mp hw
        refine ⟨fun he=>xk z (fE hz) (he▸gM _),fun hzw=>?_⟩
        by_cases hzB:z∈XB
        · exact yx [x,z] (k2 (iPS z) (by simp [(eM hz).1.symm]) (fun _=>(fM hzB).2)) (by simp) (by simp)
           (fun a ha=>by simp at ha;rcases ha with rfl|rfl<;>[exact hxX;exact fE hz]) rfl j.val j.isLt hzw
        · have vs:z∈XR:=(mU.mp (xt.symm▸hz)).resolve_right hzB
          have vt:y≠z:=fun he=>hzB (he▸hy)
          have vu:H.Adj y z:=by by_contra hc;exact hred_edge z vs y (mE.mpr ⟨vt,vp⟩) ⟨vt.symm,fun h=>hc (aS h)⟩
          exact yx [x,y,z] ⟨by simp [(eM vp).1.symm,(eM hz).1.symm,vt],
           fun i hi=>match i with |0=>vq|1=>vu|_+2=>by simp only [k8,y7] at hi;omega⟩ (by simp) (by simp)
           (fun a ha=>by simp at ha;rcases ha with rfl|rfl|rfl<;>[exact hxX;exact fE vp;exact fE hz]) rfl j.val j.isLt hzw
       let u1:=C'[1]'(by omega);have wk:u1∈U:=mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩
       let g1:=(X.erase x) \ ((X.erase x).filter fun z=>f z=some u1)
       have vv:2≤ g1.card:=by dsimp [g1];have h1:=ky (ki (fun z=>f z=some u1) (X.erase x));have:=wb u1 wk;rw [cEr hxX,zf] at h1;omega
       obtain ⟨a1,ha1,a2,ha2,ha12⟩:=oLC.mp (by omega:1< g1.card)
       obtain ⟨Ar,hArs,hArc⟩:=kv (show q-2≤(((X.erase x).erase a1).erase a2).card by
        rw [cEr (mE.mpr ⟨ha12.symm,(sM ha2).1⟩),cEr (sM ha1).1,cEr hxX,zf];omega)
       let aL:=a1::(Ar.toList++[a2]);let wL:=W.toList
       have vw:aL.length=q:=by simp [aL,hArc];omega
       have vx:wL.length=q-1:=by simp [wL,yu]
       have vy:aL.Nodup:=k7.mpr ⟨fun h=>by simp at h;rcases h with h'|rfl<;>[exact (eM (fE (hArs h'))).1 rfl;exact ha12 rfl],
        k9.mpr ⟨km _,nSg _,fun a ha b hb he=>by simp at hb;exact (eM (hArs (tM (hb▸he▸ha)))).1 rfl⟩⟩
       have vz:∀ z∈aL,z∈X.erase x:=fun z hz=>by simp [aL] at hz;rcases hz with rfl|h'|rfl<;>[exact (sM ha1).1;exact fE (fE (hArs h'));exact (sM ha2).1]
       let g:Fin (2*q)→V:=fun i=>if i.val=0 then u1 else if i.val%2=1 then aL[i.val / 2]'(by omega) else wL[i.val / 2-1]'(by omega)
       have ys:fI g:=fun i j he=>by
        ext;dsimp [g] at he;split_ifs at he
        · omega
        · exact absurd (he▸xm wk) (sM (fE (vz _ (gM _)))).2
        · exact absurd (he▸wk) (dL.mp yv (tM (gM _)))
        · exact absurd (he.symm▸xm wk) (sM (fE (vz _ (gM _)))).2
        · have:=q6 ((nI vy) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) he);dsimp at this;omega
        · exact absurd (he▸yw (tM (gM _))) (sM (fE (vz _ (gM _)))).2
        · exact absurd (he.symm▸wk) (dL.mp yv (tM (gM _)))
        · exact absurd (he.symm▸yw (tM (gM _))) (sM (fE (vz _ (gM _)))).2
        · have:=q6 ((nI (show wL.Nodup from km W)) (a₁:=⟨i.val / 2-1,by omega⟩) (a₂:=⟨j.val / 2-1,by omega⟩) he);dsimp at this;omega
       exact zc (2*q) le_rfl ⟨List.ofFn g,iCF (by omega) g ys (fun i hi=>by
        dsimp [g];by_cases h0:i=0
        · subst h0;simp [qz (by omega:1<2*q),aL];exact aS (xq a1 (sM ha1).1 u1 wk (fun h=>(sM ha1).2 (mF.mpr ⟨(sM ha1).1,h⟩)))
        by_cases hl:i=2*q-1
        · subst hl;simp [show 2*q-1≠0 by omega,show (2*q-1)%2=1 by omega,show (2*q-1+1)%(2*q)=0 by rw [show 2*q-1+1=2*q by omega,kh]]
          rw [show aL[(2*q-1) / 2]'(by omega)=a2 from (show aL[(2*q-1) / 2]'(by omega)=aL[Ar.toList.length+1]'(by simp [aL]) by congr 1;simp [hArc];omega).trans (by dsimp only [aL];rw [ud,kn (by omega)];simp)]
          exact xq a2 (sM ha2).1 u1 wk (fun h=>(sM ha2).2 (mF.mpr ⟨(sM ha2).1,h⟩))
        simp only [qz (by omega:i+1<2*q)];simp [h0,show i+1≠0 by omega]
        by_cases ho:i%2=1
        · simp [ho,show (i+1)%2≠1 by omega];exact vr _ (vz _ (gM _)) _ (tM (gM _))
        · simp [ho,show (i+1)%2=1 by omega];exact aS (vr _ (vz _ (gM _)) _ (tM (gM _)))),by simp⟩
     · rw [Finset.not_nonempty_iff_eq_empty] at hXB_ne
       have qa:XR=X.erase x:=by simpa [hXB_ne] using xt
       have qb:∀ a∈XR,∀ b∈XR,a≠b→H.Adj a b:=fun a ha b hb xo=>by by_contra hc;exact hred_edge a ha b (mE.mpr ⟨xo.symm,qa▸hb⟩) ⟨xo,hc⟩
       have qc:∃ XR'⊆XR,∃ W'⊆W,q+1≤XR'.card∧q-2≤W'.card∧∀ r∈XR',∀ w∈W',Hᶜ.Adj r w:=by
        by_cases hnW:∀ j (hj:j< q-1),∀ r∈XR,¬ H.Adj r (C'[2*j]'(by omega))
        · exact ⟨XR,le_rfl,W,le_rfl,by rw [qa,cEr hxX,zf];omega,by omega,
          fun r hr w hw=>by obtain ⟨j,_,rfl⟩:=mI.mp hw;exact ⟨fun he=>xk r (fE (qa▸hr)) (he▸gM _),hnW j.val j.isLt r hr⟩⟩
        push Not at hnW;obtain ⟨j0,hj0,r0,hr0,hr0j0⟩:=hnW
        have qd:∀ a b (ha:a< q-1) (hb:b< q-1) ra rb,ra∈XR→ rb∈XR→ ra≠rb→H.Adj ra (C'[2*a]'(by omega))→H.Adj rb (C'[2*b]'(by omega))→
          ∀ d,1≤ d→2*d≤ q-1→(a+d)%(q-1)=b→False:=fun a b ha hb ra rb hra hrb xo hra' hrb' d hd1 hd2 habd=>by
         obtain ⟨mid,hms,hmc⟩:=kv (show 2*d-2≤((XR.erase ra).erase rb).card by
          rw [cEr (mE.mpr ⟨xo.symm,hrb⟩),cEr hra,qa,cEr hxX,zf];omega)
         let pR:=ra::(mid.toList++[rb]);have qe:pR.length=2*d:=by simp [pR,hmc];omega
         have qf:∀ z∈pR,z∈XR:=fun z hz=>by simp [pR] at hz;rcases hz with rfl|h'|rfl<;>[exact hra;exact fE (fE (hms h'));exact hrb]
         have qg:pR.Nodup:=k7.mpr ⟨fun h=>by simp at h;rcases h with h'|rfl<;>[exact (eM (fE (hms h'))).1 rfl;exact xo rfl],
          k9.mpr ⟨km _,nSg _,fun a' wa b' hb' he=>by simp at hb';exact (eM (hms (tM (hb' ▸he▸wa)))).1 rfl⟩⟩
         obtain ⟨Cy,hCy,hCyl⟩:=cIA xe ⟨qg,fun i hi=>qb _ (qf _ (gM _)) _ (qf _ (gM _)) (fun he=>by have:=q6 ((nI qg) (a₁:=⟨i,by omega⟩) (a₂:=⟨i+1,hi⟩) he);dsimp at this;omega)⟩
          (by simp [pR]) (a:=2*b) (b:=2*a) (by omega) (by omega) (by intro he;exact (lt_or_ge (a+d) (q-1)).elim (fun h=>by rw [qz h] at habd;omega) (fun h=>by rw [uw h,qz (by omega)] at habd;omega))
          (fun z hz=>xk z (fE (qa▸qf z hz))) (aS hra')
          (by rw [show pR.getLast (by simp [pR])=rb by simp [pR]];exact hrb')
         have qh:(2*a+C'.length-2*b)%C'.length=L-2*d:=by
          rw [xf];by_cases h:a+d< q-1
          · rw [qz h] at habd;rw [show 2*a+L-2*b=L-2*d by omega,qz (by omega)]
          · rw [uw (by omega),qz (by omega)] at habd;rw [show 2*a+L-2*b=(L-2*d)+L by omega,kj,qz (by omega)]
         exact zb (L+1) (by omega) ⟨Cy,hCy,by rw [hCyl,qh,qe];omega⟩
        refine ⟨XR.erase r0,eSb _ _,W.erase (C'[2*j0]'(by omega)),eSb _ _,
         by rw [cEr hr0,qa,cEr hxX,zf];omega,
         by rw [cEr (show C'[2*j0]'(by omega)∈W from mI.mpr ⟨⟨j0,hj0⟩,mUv _,rfl⟩),yu];omega,fun r hr w hw=>?_⟩
        obtain ⟨hwne,qy⟩:=eM hw;obtain ⟨j,_,rfl⟩:=mI.mp qy
        refine ⟨fun he=>xk r (fE (qa▸fE hr)) (he▸gM _),fun hrj=>?_⟩
        let d1:=(j.val+(q-1)-j0)%(q-1);have qi:d1< q-1:=nLt _ (by omega)
        have qj:1≤ d1:=by
         by_contra hc;have h0:d1=0:=by omega
         exact (lt_or_ge j.val j0).elim (fun h=>by rw [show d1=j.val+(q-1)-j0 from qz (by omega)] at h0;omega) (fun h=>by rw [show d1=j.val-j0 by dsimp [d1];rw [show j.val+(q-1)-j0=(j.val-j0)+(q-1) by omega,kj,qz (by omega)]] at h0;exact hwne (by congr 1;omega))
        have qk:=(eM hr).1;have ql:=fE hr
        exact if h2d:2*d1≤ q-1 then qd j0 j.val hj0 j.isLt r0 r hr0 ql qk.symm hr0j0 hrj d1 qj h2d
         (by rw [show (j0+d1)%(q-1)=j.val%(q-1) by dsimp [d1];rw [uo,un,← uo,show j0+(j.val+(q-1)-j0)=j.val+(q-1) by omega,kj],qz j.isLt])
        else qd j.val j0 j.isLt hj0 r r0 ql hr0 qk hrj hr0j0 (q-1-d1) (by omega) (by omega)
         (by dsimp [d1];exact (lt_or_ge j.val j0).elim (fun h=>by rw [qz (by omega:j.val+(q-1)-j0< q-1),show j.val+(q-1-(j.val+(q-1)-j0))=j0 by omega,qz hj0]) (fun h=>by rw [show j.val+(q-1)-j0=(j.val-j0)+(q-1) by omega,kj,qz (by omega:j.val-j0< q-1),show j.val+(q-1-(j.val-j0))=j0+(q-1) by omega,kj,qz hj0]))
       obtain ⟨XR',hXR's,W',hW's,hXR'c,hW'c,hXW'⟩:=qc
       let u1:=C'[1]'(by omega);let u2:=C'[3]'(by omega)
       have wk:u1∈U:=mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩
       have wl:u2∈U:=mI.mpr ⟨⟨1,by omega⟩,mUv _,rfl⟩
       have wm:u1≠u2:=fun h=>by have:=q6 (xh (a₁:=⟨1,by omega⟩) (a₂:=⟨3,by omega⟩) h);dsimp at this;omega
       obtain ⟨a1,ha1⟩:=kf.mp (by have:=lSd ((X.erase x).filter fun z=>f z=some u1) XR';have:=wb u1 wk;omega:0<(XR' \ ((X.erase x).filter fun z=>f z=some u1)).card)
       obtain ⟨aL',haL'⟩:=kf.mp (by have:=lSd ((X.erase x).filter fun z=>f z=some u2) XR';have:=wb u2 wl;exact (em (a1∈XR' \ ((X.erase x).filter fun z=>f z=some u2))).elim (fun h1=>by rw [cEr h1];omega) (fun h1=>by rw [u3 h1];omega):0<((XR' \ ((X.erase x).filter fun z=>f z=some u2)).erase a1).card)
       have qm:=(eM haL').1;have qn:=fE haL'
       obtain ⟨Am,hAms,hAmc⟩:=kv (show q-3≤((XR'.erase a1).erase aL').card by rw [cEr (mE.mpr ⟨qm,(sM qn).1⟩),cEr (sM ha1).1];omega)
       obtain ⟨W1,hW1s,hW1c⟩:=kv hW'c
       let qo:=a1::(Am.toList++[aL']);let qp:=W1.toList
       have qq:qo.length=q-1:=by simp [qo,hAmc];omega
       have qr:qp.length=q-2:=by simp [qp,hW1c]
       have qs:∀ z∈qo,z∈XR':=fun z hz=>by simp [qo] at hz;rcases hz with rfl|h'|rfl<;>[exact (sM ha1).1;exact fE (fE (hAms h'));exact (sM qn).1]
       have qt:qo.Nodup:=k7.mpr ⟨fun h=>by simp at h;rcases h with h'|rfl<;>[exact (eM (fE (hAms h'))).1 rfl;exact qm rfl],
        k9.mpr ⟨km _,nSg _,fun a ha b hb he=>by simp at hb;exact (eM (hAms (tM (hb▸he▸ha)))).1 rfl⟩⟩
       let qu:List V:=List.ofFn fun i:Fin (2*q-3)=>if h:i.val%2=0 then qo[i.val / 2]'(by omega) else qp[i.val / 2]'(by omega)
       have qv:qu.length=2*q-3:=by simp [qu]
       have qw:IP Hᶜ qu:=iPF _ (fun i j he=>by
        ext;by_cases p1:i.val%2=0<;>by_cases p2:j.val%2=0<;>simp [p1,p2] at he
        · have:=q6 ((nI qt) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) he);dsimp at this;omega
        · exact absurd (he▸yw (hW's (hW1s (tM (gM _))))) (sM (fE (qa▸hXR's (qs _ (gM _))))).2
        · exact absurd (he.symm▸yw (hW's (hW1s (tM (gM _))))) (sM (fE (qa▸hXR's (qs _ (gM _))))).2
        · have:=q6 ((nI (show qp.Nodup from km W1)) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) he);dsimp at this;omega)
        (fun i hi=>by
         by_cases he:i%2=0
         · simp [he,show (i+1)%2≠0 by omega,show (i+1) / 2=i / 2 by omega];exact hXW' _ (qs _ (gM _)) _ (hW1s (tM (gM _)))
         · simp [he,show (i+1)%2=0 by omega];exact aS (hXW' _ (qs _ (gM _)) _ (hW1s (tM (gM _)))))
       have qx:∀ z,(z=x∨z=u1∨z=u2)→ z∉qu:=fun z hz hm=>by
        obtain ⟨i,rfl⟩:=mFn.mp hm;split_ifs at hz
        · have hX:qo[i.val / 2]'(by omega)∈X.erase x:=qa▸hXR's (qs _ (gM _))
          rcases hz with h|h|h<;>[exact (eM hX).1 h;exact (sM (fE hX)).2 (h▸xm wk);exact (sM (fE hX)).2 (h▸xm wl)]
        · have qy:qp[i.val / 2]'(by omega)∈W:=hW's (hW1s (tM (gM _)))
          rcases hz with h|h|h<;>[exact zo (q8.mp (h▸yw qy));exact dL.mp yv qy (h▸wk);exact dL.mp yv qy (h▸wl)]
       let Cy:=x::u1::(qu++[u2]);have yi:IP Hᶜ Cy:=k2
        (k2 (iPN qw (qx u2 (Or.inr (Or.inr rfl))) (fun _=>by
         rw [kq];simp [qv,qu,ul,show (2*q-3-1)%2=0 by omega]
         rw [show qo[(2*q-3-1) / 2]'(by omega)=aL' from (show qo[(2*q-3-1) / 2]'(by omega)=qo[Am.toList.length+1]'(by simp [qo]) by congr 1;simp [hAmc];omega).trans (by dsimp only [qo];rw [ud,kn (by omega)];simp)]
         exact xq aL' (qa▸hXR's (sM qn).1) u2 wl (fun h=>(sM qn).2 (mF.mpr ⟨qa▸hXR's (sM qn).1,h⟩))))
         (fun h=>by simp at h;rcases h with h'|he<;>[exact qx u1 (Or.inr (Or.inl rfl)) h';exact wm he])
         (fun _=>by rw [ku,q7 (by omega)];simp [qu,ul,Nat.zero_mod,qo];exact aS (xq a1 (qa▸hXR's (sM ha1).1) u1 wk (fun h=>(sM ha1).2 (mF.mpr ⟨qa▸hXR's (sM ha1).1,h⟩)))))
        (fun h=>by simp at h;rcases h with he|h'|he<;>[exact (sM hxX).2 (he.symm▸xm wk);exact qx x (Or.inl rfl) h';exact (sM hxX).2 (he.symm▸xm wl)])
        (fun _=>xs u1 wk)
       exact zc (2*q) le_rfl ⟨Cy,w4 yi (by simp [Cy,qv]) (by
        rw [show Cy[Cy.length-1]'(by simp [Cy,qv])=u2 from (show Cy[Cy.length-1]'(by simp [Cy,qv])=Cy[((2*q-3)+1)+1]'(by simp [Cy,qv]) by congr 1;simp [Cy,qv]).trans (by dsimp only [Cy];rw [ud,ud,kn (by omega)];simp [qv])]
        exact aS (xs u2 wl)),by simp [Cy,qv];omega⟩
lemma rEC:
  ∀ (p:ℕ),2≤ p→∀ {V:Type*} [Fintype V] (G:sG V),
   fCd V=3*p+1→
   (∃ C:List V,IC G C∧C.length=2*p)∨
   (∃ C:List V,IC Gᶜ C∧C.length=2*p):=by
 intro p hp;induction p with
 | zero=>omega
 | succ p ih=>
  intro V _ G hN;cases p with
  | zero=>omega
  | succ p'=>
   cases p' with
   | zero=>exact rC4 G (by omega)
   | succ k=>
    set q:=k+3;have d:3≤ q:=by omega
    by_contra hno
    have e:∀ t,2*q≤ t→¬ ((∃ C,IC G C∧C.length=t)∨(∃ C,IC Gᶜ C∧C.length=t)):=
     fun t ht hc=>hno (mCE d G ht hc)
    obtain ⟨W0,_,hWc⟩:=kv (show 3*(q-1)+1≤(univ:Finset V).card by rw [uj,hN];omega)
    have f:(∃ C:List V,IC G C∧C.length=2*q-2)∨(∃ C:List V,IC Gᶜ C∧C.length=2*q-2):=by
     rcases ih (by omega) (G.induce (W0:Set V)) (by simpa [q] using hWc) with ⟨C,hC,hCl⟩|⟨C,hC,hCl⟩
     · exact Or.inl ⟨C.map Subtype.val,⟨by simpa using hC.1,hC.2.1.map Subtype.val_injective,fun i hi=>by simpa using hC.2.2 i (by simpa using hi)⟩,by simp [hCl,q];omega⟩
     · exact Or.inr ⟨C.map Subtype.val,⟨by simpa using hC.1,hC.2.1.map Subtype.val_injective,fun i hi=>by
       have:=hC.2.2 i (by simpa using hi);simp [lMp,gMp] at this ⊢;exact ⟨fun he=>this.1 he,this.2⟩⟩,by simp [hCl,q];omega⟩
    let g:=(Finset.Icc (2*q-2) (2*q-1)).filter fun L=>(∃ C,IC G C∧C.length=L)∨(∃ C,IC Gᶜ C∧C.length=L)
    have j:g.Nonempty:=⟨2*q-2,mF.mpr ⟨mIc.mpr ⟨le_rfl,by omega⟩,f⟩⟩
    let L:=g.max' j
    obtain ⟨hLI,hLhas⟩:=fM (Finset.max'_mem g j)
    have m:2*q-2≤L:=(mIc.mp hLI).1;have o:L≤2*q-1:=(mIc.mp hLI).2;have r:∀ t,L< t→¬ ((∃ C,IC G C∧C.length=t)∨(∃ C,IC Gᶜ C∧C.length=t)):=fun t ht hc=>
     if h2q:2*q≤ t then e t h2q hc else by have:=Finset.le_max' g t (mF.mpr ⟨mIc.mpr ⟨by omega,by omega⟩,hc⟩);omega
    rcases hLhas with ⟨C,hC,hCl⟩|⟨C,hC,hCl⟩
    · exact w7 d m o hN G C hC hCl (fun t ht h=>r t ht (Or.inl h)) (fun t ht h=>e t ht (Or.inr h))
    · exact w7 d m o hN Gᶜ C hC hCl (fun t ht h=>r t ht (Or.inr h)) (fun t ht h=>by rw [ux] at h;exact e t ht (Or.inl h))

def y8 {V:Type*} [Fintype V] [DecidableEq V] (H:sG V) (k l:ℕ):Prop:=
 ∃ C:List V,IC H C∧C.length=2*k∧∃ h0:0<C.length,l≤dIn H (univ\C.toFinset) (C[0]'h0)
lemma hCM {V:Type*} [Fintype V] [DecidableEq V] {H:sG V} {k l:ℕ} (hk:1≤k)
  (C:List V) (hC:IC H C) (hCl:C.length=2*k) {v:V} (hv:v∈C)
  (hdg:l≤dIn H (univ\C.toFinset) v):y8 H k l:=by
 obtain ⟨i,hi,rfl⟩:=k0 hv
 let Cr:=C.drop (i % C.length) ++ C.take (i % C.length)
 have hCr:IC H Cr:=uc hC i
 have hCrl:Cr.length=2*k:=by dsimp [Cr];simp [kt,ke,kg];omega
 have hCrs:Cr.toFinset=C.toFinset:=by ext z;simp only [q8];exact kr i z
 have hCr0:Cr[0]'(by omega)=C[i]'hi:=by
  dsimp [Cr];rw [kc i 0 (by omega) (by omega)];congr 1;simp [qz hi]
 exact ⟨Cr,hCr,hCrl,by omega,by rwa [hCrs,hCr0]⟩
lemma hCE {k l:ℕ} {H:sG (Fin (2*k+2*l-1))} (h:y8 H k l) :
  ∃ f:Fin (2*k) ↪ Fin (2*k+2*l-1),
   (∀ i j:Fin (2*k),j.val=(i.val+1) % (2*k)→H.Adj (f i) (f j))∧
   ∃ L:Finset (Fin (2*k+2*l-1)),
    l≤L.card∧∀ u∈L,(∀ i:Fin (2*k),f i≠u)∧
     ∀ z:Fin (2*k),z.val=0→H.Adj (f z) u:=by
 obtain ⟨C,hC,hCl,h0,hdg⟩:=h
 let f:Fin (2*k) ↪ Fin (2*k+2*l-1):=
  ⟨fun i=>C[i.val]'(by omega),fun a b hab=>nIF hC.2.1 (by omega) (by omega) hab⟩
 refine ⟨f,fun i j hj=>?_,(univ\C.toFinset).filter (H.Adj (C[0]'h0)),by rw [k5 H];exact hdg,fun u hu=>?_⟩
 · have hadj:=hC.2.2 i.val (by omega)
   have hidx:j.val=(i.val+1)%C.length:=by rw [hCl];exact hj
   change H.Adj C[i.val] C[j.val]
   exact (show C[j.val]=C[(i.val+1)%C.length] by congr 1)▸hadj
 · obtain ⟨huS,hgu⟩:=fM hu
   refine ⟨fun i heq=>(sM huS).2 (q8.mpr (heq▸gM _)),fun z hz=>?_⟩
   have:f z=C[0]'h0:=by show C[z.val]=C[0];congr 1
   rwa [this]
def aZ {V:Type*}:List V→List V→List V
|a :: as,b :: bs=>a :: b :: aZ as bs
|_,_=>[]
lemma uy {V:Type*}:∀ (L1 L2:List V),L1.length=L2.length→(aZ L1 L2).length=2*L1.length
|[],[],_=>rfl
|_ :: as,_ :: bs,h=>by simp only [aZ,k8] at h ⊢;have:=uy as bs (by omega);omega
lemma k4 {V:Type*}:∀ (L1 L2:List V),L1.length=L2.length→∀ u,u∈aZ L1 L2↔u∈L1∨u∈L2
|[],[],_,u=>by simp [aZ]
|a :: as,b :: bs,h,u=>by simp only [aZ,y3,k4 as bs (by simp at h;omega)];tauto
lemma aZh {V:Type*} {a:V} {as L2:List V} (h:(a :: as).length=L2.length) :
  ∀ h0:0<(aZ (a :: as) L2).length,(aZ (a :: as) L2)[0]'h0=a:=by
 cases L2 with | nil => simp at h | cons _ _ => intro _; rfl
lemma aZt {V:Type*}:∀ (L1 L2:List V) (h:L1.length=L2.length) (h0:0<L2.length),
  (aZ L1 L2)[(aZ L1 L2).length-1]'(by have:=uy L1 L2 h;omega)=L2[L2.length-1]'(by omega)
|[],[],_,h0=>by simp at h0
|[_],[_],_,_=>rfl
|a :: a' :: as,b :: b' :: bs,h,_=>by
  have h':(a' :: as).length=(b' :: bs).length:=by simp at h ⊢;omega
  have ih:=aZt (a' :: as) (b' :: bs) h' (by simp)
  rw [← kq (by simp [aZ]),← kq (by simp)] at ih ⊢
  simp only [aZ] at ih ⊢
  rw [uh (by simp : b :: a' :: b' :: aZ as bs ≠ []),uh (by simp : a' :: b' :: aZ as bs ≠ []),uh (by simp : b' :: bs ≠ [])]
  exact ih
lemma ur {V:Type*} (L1 L2:List V) (h:L1.length=L2.length) (hne:aZ L1 L2≠[]) :
  (aZ L1 L2)[0]'(lPN hne)∈L1:=by
 cases L1 with
|nil=>simp [aZ] at hne
|cons a as=>rw [aZh h];simp
lemma aZp {V:Type*} {G:sG V} :
  ∀ (L1 L2:List V),L1.Nodup→L2.Nodup→L1.length=L2.length→
   (∀ u∈L1,u∉L2)→(∀ u∈L1,∀ v∈L2,G.Adj u v)→IP G (aZ L1 L2)
|[],[],_,_,_,_,_=>iPNl
|[a],[b],_,_,_,hd,ha =>
  ⟨by simp [aZ,show a≠b from fun h=>hd a (by simp) (by simp [h])],
   fun i hi=>match i with |0=>ha a (by simp) b (by simp)|_+1=>by simp [aZ] at hi⟩
|a :: a' :: as,b :: b' :: bs,h1,h2,hlen,hd,ha=>by
  have hlen':(a' :: as).length=(b' :: bs).length:=by simp [k8] at hlen ⊢;omega
  have ⟨han,h1'⟩:=k7.mp h1;have ⟨hbn,h2'⟩:=k7.mp h2
  have hd':∀ u∈a' :: as,u∉b' :: bs:=fun u hu hm=>hd u (y3.mpr (Or.inr hu)) (y3.mpr (Or.inr hm))
  have ha':∀ u∈a' :: as,∀ v∈b' :: bs,G.Adj u v:=fun u hu v hv=>ha u (y3.mpr (Or.inr hu)) v (y3.mpr (Or.inr hv))
  have ih:=aZp (a' :: as) (b' :: bs) h1' h2' hlen' hd' ha'
  have hpos:0<(aZ (a' :: as) (b' :: bs)).length:=by rw [uy _ _ hlen'];simp
  refine k2 (k2 ih
   (fun hm=>by
    rcases (k4 _ _ hlen' b).mp hm with hu|hv
    · exact hd _ (y3.mpr (Or.inr hu)) (y3.mpr (Or.inl rfl))
    · exact hbn hv)
   (fun _=>by rw [ku,aZh hlen' hpos];exact aS (ha a' (by simp) b (by simp))))
   (fun hm=>by
    rcases y3.mp hm with rfl|hm'
    · exact hd a (by simp) (by simp)
    · rcases (k4 _ _ hlen' a).mp hm' with hu|hv
      · exact han hu
      · exact hd a (by simp) (y3.mpr (Or.inr hv)))
   (fun _=>by rw [ku];exact ha a (by simp) b (by simp))
lemma cSS {V:Type*} [DecidableEq V] {H':sG V} {X Z:Finset V} {k l:ℕ}
  (hk:3≤k) (hkl:k≤l) (hXc:X.card=k) (hXZ:Disjoint X Z)
  {z0:V} {Z1 Z2 X1 X2:Finset V}
  (hz0Z:z0∈Z) (hZ1c:Z1.card=l-1) (hZ2c:Z2.card=l-1)
  (hZd_:Disjoint Z1 Z2) (hz01:z0∉Z1) (hz02:z0∉Z2) (hZeq:insert z0 (Z1∪Z2)=Z)
  (h1e:X1.Nonempty) (h2e:X2.Nonempty) (hdX:Disjoint X1 X2) (hXe:X1∪X2=X)
  (h1N:∀ a∈X1,Z.filter (H'.Adj a)=insert z0 Z1)
  (h2N:∀ a∈X2,Z.filter (H'.Adj a)=insert z0 Z2)
  {v w z1 z2:V} (hvX1:v∈X1) (hwX:w∉X) (hwZ:w∉Z)
  (hz1Z:z1∈Z1) (hz2Z:z2∈Z2) (hw1:H'.Adj w z1) (hw2:H'.Adj w z2) :
  ∃ C':List V,IC H' C'∧∃ (hC'l:C'.length=2*k),v∈C'∧z0∈C'∧
   C'[0]'(by omega)=z0∧C'[1]'(by omega)∈X∧C'[2*k-1]'(by omega)∈X∧
   C'.toFinset⊆insert w (X∪Z)∧(C'.toFinset∩insert z0 Z1).card≤k-1:=by
 have hXsum:X1.card+X2.card=k:=by rw [← k6 hdX,hXe,hXc]
 have hsh:∃ X1' X2':Finset V,X1'⊆X1∧X2'⊆X2∧v∈X1'∧
   1≤X1'.card∧1≤X2'.card∧X1'.card+X2'.card=k-1:=by
  by_cases h1:2≤X1.card
  · obtain ⟨u,hu⟩:=kf.mp (by rw [cEr hvX1];omega:0<(X1.erase v).card)
    exact ⟨X1.erase u,X2,eSb _ _,Finset.Subset.rfl,mE.mpr ⟨(eM hu).1.symm,hvX1⟩,
     by rw [cEr (fE hu)];omega,kf.mpr h2e,by rw [cEr (fE hu)];omega⟩
  · obtain ⟨u,hu⟩:=kf.mp (by omega:0<X2.card)
    exact ⟨X1,X2.erase u,Finset.Subset.rfl,eSb _ _,hvX1,
     kf.mpr h1e,by rw [cEr hu];omega,by rw [cEr hu];omega⟩
 obtain ⟨X1',X2',h1's,h2's,hv1',hp1,hp2,hpsum⟩:=hsh
 set p1:=X1'.card;set p2:=X2'.card
 obtain ⟨U1,hU1s,hU1c⟩:=kv (show p1-1≤(Z1.erase z1).card by rw [cEr hz1Z];omega)
 obtain ⟨U2,hU2s,hU2c⟩:=kv (show p2-1≤(Z2.erase z2).card by rw [cEr hz2Z];omega)
 let L1:=X1'.toList;let L2:=U1.toList ++ [z1];let R1:=z2 :: U2.toList;let R2:=X2'.toList
 have hL1:L1.length=p1:=q4 X1'
 have hL2l:L2.length=p1:=by simp [L2,kt,q4,hU1c];omega
 have hR1l:R1.length=p2:=by simp [R1,k8,q4,hU2c];omega
 have hR2l:R2.length=p2:=q4 X2'
 have h2Z:∀ u∈L2,u∈Z1:=fun u hu=>by simp [L2] at hu;rcases hu with h|rfl <;> [exact fE (hU1s h);exact hz1Z]
 have h1Z:∀ u∈R1,u∈Z2:=fun u hu=>by simp [R1] at hu;rcases hu with rfl|h <;> [exact hz2Z;exact fE (hU2s h)]
 let P1:=aZ L1 L2;let P2:=aZ R1 R2
 have h1l:P1.length=2*p1:=by rw [uy _ _ (by omega),hL1]
 have h2l:P2.length=2*p2:=by rw [uy _ _ (by omega),hR1l]
 have h1m:∀ u,u∈P1↔u∈X1'∨u∈L2:=fun u=>by rw [k4 _ _ (by omega)];exact or_congr mTL Iff.rfl
 have h2m:∀ u,u∈P2↔u∈R1∨u∈X2':=fun u=>by rw [k4 _ _ (by omega)];exact or_congr Iff.rfl mTL
 have hP1:=aZp (G:=H') L1 L2 (km X1')
  (k9.mpr ⟨km U1,nSg z1,fun u hu1 v hv2 he=>by rw [mLSg] at hv2;exact (eM (hU1s (tM hu1))).1 (he.trans hv2)⟩) (by omega)
  (fun u h1 h2=>dL.mp hXZ (hXe▸q3 _ (h1's (tM h1))) (hZeq▸q2 (q3 _ (h2Z u h2))))
  (fun a ha b hb=>(fM ((h1N a (h1's (tM ha))).symm▸q2 (h2Z b hb))).2)
 have hP2:=aZp (G:=H') R1 R2
  (k7.mpr ⟨fun h=>(eM (hU2s (tM h))).1 rfl,km U2⟩) (km X2') (by omega)
  (fun u h1 h2=>dL.mp hXZ (hXe▸q5 _ (h2's (tM h2))) (hZeq▸q2 (q5 _ (h1Z u h1))))
  (fun a ha b hb=>aS (fM ((h2N b (h2's (tM hb))).symm▸q2 (h1Z a ha))).2)
 have h10:P1[0]'(by omega)∈X1':=tM (ur L1 L2 (by omega) (by intro h;change aZ L1 L2=[] at h;have:=h1l;simp [P1,h] at this;omega))
 have h1L:P1[P1.length-1]'(by omega)=z1:=by
  rw [aZt L1 L2 (by omega) (by omega)];dsimp [L2];rw [kn (by simp [q4,hU1c])];simp [q4,hU1c]
 have h20:P2[0]'(by omega)=z2:=aZh (by simp [R1];omega) _
 have h2L:P2[P2.length-1]'(by omega)∈X2':=by rw [aZt R1 R2 (by omega) (by omega)];exact tM (gM _)
 have hPw:IP H' (P1 ++ [w]):=iPN hP1
  (fun h=>by
   rcases (h1m w).mp h with h1|h2
   · exact hwX (hXe▸q3 _ (h1's h1))
   · exact hwZ (hZeq▸q2 (q3 _ (h2Z w h2))))
  (fun _=>by rw [kq,h1L];exact aS hw1)
 have hPw2:IP H' ((P1 ++ [w]) ++ P2):=w3 hPw hP2
  (fun u hu1 hu2=>by
   simp at hu1;rcases (h2m u).mp hu2 with hR1|hX2'
   · rcases hu1 with hP1u|hw'
     · rcases (h1m u).mp hP1u with hX1'|hL2
       · exact dL.mp hXZ (hXe▸q3 _ (h1's hX1')) (hZeq▸q2 (q5 _ (h1Z u hR1)))
       · exact dL.mp hZd_ (h2Z u hL2) (h1Z u hR1)
     · exact hwZ (hw'▸hZeq▸q2 (q5 _ (h1Z u hR1)))
   · rcases hu1 with hP1u|hw'
     · rcases (h1m u).mp hP1u with hX1'|hL2
       · exact dL.mp hdX (h1's hX1') (h2's hX2')
       · exact dL.mp hXZ (hXe▸q5 _ (h2's hX2')) (hZeq▸q2 (q3 _ (h2Z u hL2)))
     · exact hwX (hXe▸q5 _ (h2's (hw'▸hX2'))))
  (fun _ _=>by rw [ui _ (by simp),gLS,ku,h20];exact hw2)
 let C':=z0 :: ((P1 ++ [w]) ++ P2)
 have hC'p:IP H' C':=k2 hPw2
  (fun h=>by
   simp at h;rcases h with h1|hw'|h2
   · rcases (h1m z0).mp h1 with hX1'|hL2
     · exact dL.mp hXZ (hXe▸q3 _ (h1's hX1')) hz0Z
     · exact hz01 (h2Z z0 hL2)
   · exact hwZ (hw'▸hz0Z)
   · rcases (h2m z0).mp h2 with hR1|hX2'
     · exact hz02 (h1Z z0 hR1)
     · exact dL.mp hXZ (hXe▸q5 _ (h2's hX2')) hz0Z)
  (fun _=>by rw [ku,q7 (by simp [h1l]),q7 (by omega)];exact aS (fM ((h1N _ (h1's h10)).symm▸kl z0 Z1)).2)
 have hC'l:C'.length=2*k:=by simp [C',h1l,h2l];omega
 have hLt:C'[2*k-1]'(by omega)=P2[P2.length-1]'(by omega):=by
  have h1:C'[2*k-1]'(by omega)=C'[C'.length-1]'(by omega):=by congr 1;omega
  rw [h1,← kq (by simp [C'])];dsimp [C'];rw [uh (by simp),ui _ (by intro h;simp [h] at h2l;omega),kq]
 refine ⟨C',w4 hC'p (by omega) (by rw [show C'[C'.length-1]'(by omega)=P2[P2.length-1]'(by omega) by rw [← hLt];congr 1;omega];exact (fM ((h2N _ (h2's h2L)).symm▸kl z0 Z2)).2),hC'l,
  by simp [C'];exact Or.inr (Or.inl ((h1m v).mpr (Or.inl hv1'))),by simp [C'],rfl,
  by dsimp [C'];rw [q7 (by simp [h1l]),q7 (by omega)];exact hXe▸q3 _ (h1's h10),
  by rw [hLt];exact hXe▸q5 _ (h2's h2L),?_,?_⟩
 · intro u hu;have hm:=q8.mp hu;simp [C'] at hm
   rcases hm with h0|h1|hw'|h2
   · rw [h0];exact q2 (q5 X hz0Z)
   · rcases (h1m u).mp h1 with hX1'|hL2
     · exact q2 (q3 Z (hXe▸q3 _ (h1's hX1')))
     · exact q2 (q5 X (hZeq▸q2 (q3 _ (h2Z u hL2))))
   · rw [hw'];exact kl w (X∪Z)
   · rcases (h2m u).mp h2 with hR1|hX2'
     · exact q2 (q5 X (hZeq▸q2 (q5 _ (h1Z u hR1))))
     · exact q2 (q3 Z (hXe▸q5 _ (h2's hX2')))
 · have hsub:C'.toFinset∩insert z0 Z1⊆insert z0 (insert z1 U1):=fun u hu=>by
    obtain ⟨huC,huZ⟩:=ks.mp hu;have hm:=q8.mp huC;simp [C'] at hm
    rcases hm with h0|h1|hw'|h2
    · rw [h0];exact kl z0 _
    · rcases (h1m u).mp h1 with hX1'|hL2
      · exfalso;exact dL.mp hXZ (hXe▸q3 _ (h1's hX1')) (hZeq▸(kd.mp huZ).elim (fun h=>by rw [h];exact kl z0 _) (fun h=>q2 (q3 _ h)))
      · simp [L2] at hL2
        rcases hL2 with hU1|hz1'
        · exact q2 (q2 hU1)
        · rw [hz1'];exact q2 (kl z1 U1)
    · exfalso;apply hwZ;rw [← hw',← hZeq]
      rcases kd.mp huZ with h|h
      · rw [h];exact kl z0 _
      · exact q2 (q3 _ h)
    · exfalso;rcases (h2m u).mp h2 with hR1|hX2'
      · rcases kd.mp huZ with h0'|hZ1 <;> [exact hz02 (h1Z z0 (h0'▸hR1));exact dL.mp hZd_ hZ1 (h1Z u hR1)]
      · apply dL.mp hXZ (hXe▸q5 _ (h2's hX2'));rw [← hZeq]
        rcases kd.mp huZ with h|h
        · rw [h];exact kl z0 _
        · exact q2 (q3 _ h)
   calc (C'.toFinset∩insert z0 Z1).card≤(insert z0 (insert z1 U1)).card:=kk hsub
    _≤(insert z1 U1).card+1:=ue z0 _
    _≤U1.card+1+1:=Nat.add_le_add_right (ue z1 U1) 1
    _≤k-1:=by rw [hU1c];omega
lemma cAB {V:Type*} [DecidableEq V] {C:List V} {k:ℕ} (hk:3≤k)
  (hnd:C.Nodup) (hCl:C.length=2*k) {C1:Finset V}
  (hsub:C1⊆C.toFinset) (hge:k≤C1.card) :
  (∃ (i:ℕ) (hi:i<2*k),C[i]'(by omega)∈C1∧C[(i+2) % (2*k)]'(by have:=nLt (i+2) (show 0<2*k by omega);omega)∈C1)∨
  (∃ (i:ℕ) (hi:i<2*k),C[i]'(by omega)∈C1∧C[(i+1) % (2*k)]'(by have:=nLt (i+1) (show 0<2*k by omega);omega)∈C1∧
   C[(i+2) % (2*k)]'(by have:=nLt (i+2) (show 0<2*k by omega);omega)∉C1):=by
 by_contra hno;push Not at hno;obtain ⟨hnoA,hnoB⟩:=hno
 let I:Finset (Fin (2*k)):=univ.filter fun i=>C[i.val]'(by omega)∈C1
 have hIc:I.card=C1.card:=by
  have himg:I.image (fun i:Fin (2*k)=>C[i.val]'(by omega))=C1:=um
   (fun v hv=>by obtain ⟨i,hi,rfl⟩:=mI.mp hv;exact (fM hi).2)
   (fun v hv=>by obtain ⟨i,hi,rfl⟩:=k0 (q8.mp (hsub hv));exact mI.mpr ⟨⟨i,by omega⟩,mF.mpr ⟨mUv _,hv⟩,rfl⟩)
  rw [← himg,w6];intro a b hab;exact nIF hnd (by omega) (by omega) hab
 let sh:Fin (2*k)→Fin (2*k):=fun i=>⟨(i.val+1) % (2*k),nLt _ (by omega)⟩
 have hsi:fI sh:=fun a b hab=>by
  ext;have:=q6 hab;dsimp [sh] at this
  by_cases ha:a.val+1=2*k <;> by_cases hb:b.val+1=2*k
  · omega
  · rw [ha,kh,qz (by omega)] at this;omega
  · rw [hb,kh,qz (by omega)] at this;omega
  · rw [qz (by omega),qz (by omega)] at this;omega
 have hnc:∀ i:Fin (2*k),i∈I→sh i∉I:=fun i hi hm =>
  hnoA i.val i.isLt (fM hi).2 (hnoB i.val i.isLt (fM hi).2 (fM hm).2)
 have hdisj:Disjoint I (I.image sh):=dL.mpr fun j hj1 hj2=>by obtain ⟨i,hi,rfl⟩:=mI.mp hj2;exact hnc i hi hj1
 have hun:I∪I.image sh=univ:=eSC (ug _) (by rw [k6 hdisj,w6 _ hsi,uj,uf];omega)
 obtain ⟨i0,hi0⟩:=kf.mp (by omega:0<I.card)
 have h2n:sh (sh i0)∉I.image sh:=fun hm=>by obtain ⟨j,hj,he⟩:=mI.mp hm;exact hnc i0 hi0 (hsi he▸hj)
 have h2i:sh (sh i0)∈I:=(mU.mp (hun.symm▸mUv (sh (sh i0)))).resolve_right h2n
 have zed:(sh (sh i0)).val=(i0.val+2) % (2*k):=by dsimp [sh];rw [Nat.add_mod,un,← Nat.add_mod]
 exact hnoA i0.val i0.isLt (fM hi0).2 (by convert (fM h2i).2 using 2;exact zed.symm)
lemma fSC {V:Type*} [Fintype V] [DecidableEq V] {H:sG V} {k l:ℕ}
  (hk:3≤k) (hkl:k≤l) (hN:fCd V=2*k+2*l-1)
  (hnH:¬ y8 H k l) (hnHc:¬ y8 Hᶜ k l)
  (C:List V) (hC:IC H C) (hCl:C.length=2*k)
  (hcut:CSt Hᶜ C.toFinset (univ\C.toFinset) l):False:=by
 let Z:=univ\C.toFinset
 have hCc:C.toFinset.card=2*k:=by rw [uk hC.2.1,hCl]
 have hZc:Z.card=2*l-1:=by have:=ky (ug C.toFinset);rw [uj,hN,hCc] at this;dsimp [Z];omega
 obtain ⟨z0,Z1',Z2',C1',C2',hz0Z,h1'c,h2'c,hdZ',hz01',hz02',hZ'e,
  h1e',h2e',hdC',hC'e,h1N',h2N'⟩:=hcut
 have hsw_:∃ (Z1 Z2 C1 C2:Finset V),Z1.card=l-1∧Z2.card=l-1∧
   Disjoint Z1 Z2∧z0∉Z1∧z0∉Z2∧insert z0 (Z1∪Z2)=Z∧
   k≤C1.card∧C2.Nonempty∧Disjoint C1 C2∧C1∪C2=C.toFinset∧
   (∀ a∈C1,Z.filter (Hᶜ.Adj a)=insert z0 Z1)∧
   (∀ a∈C2,Z.filter (Hᶜ.Adj a)=insert z0 Z2):=by
  have hsum:C1'.card+C2'.card=2*k:=by rw [← k6 hdC',hC'e,hCc]
  by_cases h1:k≤C1'.card
  · exact ⟨Z1',Z2',C1',C2',h1'c,h2'c,hdZ',hz01',hz02',hZ'e,h1,h2e',hdC',hC'e,fun a ha=>by convert h1N' a ha,fun a ha=>by convert h2N' a ha⟩
  · exact ⟨Z2',Z1',C2',C1',h2'c,h1'c,hdZ'.symm,hz02',hz01',by rwa [uCm],by omega,h1e',hdC'.symm,by rwa [uCm],fun a ha=>by convert h2N' a ha,fun a ha=>by convert h1N' a ha⟩
 obtain ⟨Z1,Z2,C1,C2,hZ1c,hZ2c,hZd_,hz01,hz02,hZeq,h1ge,_,hC12d,hCe,h1c,h2c⟩:=hsw_
 have hCs:C1⊆C.toFinset:=hCe▸sbUL
 have zeg:∀ (L0:Finset V),L0⊆Z1∪Z2→L0.card=l-k→(∀ u∈L0,Hᶜ.Adj z0 u)→False:=fun L0 hL0s hL0c hL0a=>by
  obtain ⟨K1,hK1s,hK1c⟩:=kv h1ge
  obtain ⟨S1,h1s,h1k⟩:=kv (show k-1≤(Z1\L0).card by have:=lSd L0 Z1;omega)
  have hz0S1:z0∉S1:=fun h=>hz01 (sM (h1s h)).1
  obtain ⟨C',hC'c,hC'l,_,hC'm⟩:=bAC Hᶜ K1.toList (z0 :: S1.toList) (km K1)
   (k7.mpr ⟨fun h=>hz0S1 (tM h),km S1⟩) (by simp [q4,hK1c,h1k];omega) (by simp [q4,hK1c];omega)
   (fun u hu hm=>(sM (by simp at hm;rcases hm with rfl|h <;> [exact hz0Z;exact hZeq▸q2 (q3 _ (sM (h1s h)).1)]:u∈Z)).2 (hCs (hK1s (tM hu))))
   (fun a ha b hb=>by
    have hb':b∈insert z0 Z1:=by
     simp at hb;rcases hb with h0|h
     · rw [h0];exact kl z0 Z1
     · exact q2 (sM (h1s h)).1
    exact (fM (by convert (h1c a (hK1s (tM ha))).symm▸hb')).2)
  have hLsb:(C.toFinset\K1)∪L0⊆(univ\C'.toFinset).filter (Hᶜ.Adj z0):=fun u hu=>by
   rcases mU.mp hu with hCK|hL0
   · obtain ⟨huC,huK⟩:=sM hCK
     refine mF.mpr ⟨mS.mpr ⟨mUv u,fun hm=>by
      rcases (hC'm u).mp (q8.mp hm) with h1|h2
      · exact huK (tM h1)
      · simp at h2;rcases h2 with rfl|hS
        · exact (sM hz0Z).2 huC
        · exact (sM (hZeq▸q2 (q3 _ (sM (h1s hS)).1):u∈Z)).2 huC⟩,?_⟩
     rcases mU.mp (hCe.symm▸huC) with h1|h2
     · exact aS (fM ((h1c u h1).symm▸kl z0 Z1)).2
     · exact aS (fM ((h2c u h2).symm▸kl z0 Z2)).2
   · exact mF.mpr ⟨mS.mpr ⟨mUv u,fun hm=>by
     rcases (hC'm u).mp (q8.mp hm) with h1|h2
     · exact (sM (hZeq▸q2 (hL0s hL0):u∈Z)).2 (hCs (hK1s (tM h1)))
     · simp at h2;rcases h2 with rfl|hS
       · rcases mU.mp (hL0s hL0) with h|h <;> [exact hz01 h;exact hz02 h]
       · exact (sM (h1s hS)).2 hL0⟩,hL0a u hL0⟩
  have hdKL:Disjoint (C.toFinset\K1) L0:=dL.mpr fun u h1 h2=>(sM (hZeq▸q2 (hL0s h2):u∈Z)).2 (sM h1).1
  exact hnHc (hCM (by omega) C' hC'c (by rw [hC'l,q4,hK1c]) ((hC'm z0).mpr (Or.inr (by simp))) (by
   rw [← k5 Hᶜ];have:=kk hLsb;rw [k6 hdKL,ky (hK1s.trans hCs),hCc,hK1c,hL0c] at this;omega))
 by_cases hlk:l=k
 · exact zeg ∅ (emSb _) (by simp [hlk]) (by simp)
 · by_cases hbc:l-k≤dIn Hᶜ (Z1∪Z2) z0
   · obtain ⟨L0,hL0s,hL0c⟩:=kv (show l-k≤((Z1∪Z2).filter (Hᶜ.Adj z0)).card by rwa [k5 Hᶜ])
     exact zeg L0 (hL0s.trans (ki _ _)) hL0c fun u hu=>(fM (hL0s hu)).2
   · have hsum_z0:dIn H (Z1∪Z2) z0+dIn Hᶜ (Z1∪Z2) z0=2*l-2:=by
      have:=dCA H (Z1∪Z2) z0
      have hne0:z0∉Z1∪Z2:=fun h=>by rcases mU.mp h with h1|h2 <;> [exact hz01 h1;exact hz02 h2]
      rw [u3 hne0,k6 hZd_,hZ1c,hZ2c] at this;omega
     have hH_sum:dIn H (Z1∪Z2) z0=dIn H Z1 z0+dIn H Z2 z0:=dUD H hZd_ z0
     have hH1_le:dIn H Z1 z0≤l-1:=(kk (ki _ _)).trans (le_of_eq hZ1c)
     have hH2_le:dIn H Z2 z0≤l-1:=(kk (ki _ _)).trans (le_of_eq hZ2c)
     have hH1_ge:k≤dIn H Z1 z0:=by omega
     have hH2_ge:k≤dIn H Z2 z0:=by omega
     have zei:∀ u∈C1,∀ v∈Z2,H.Adj u v:=fun u hu v hv=>by
      by_contra hna
      have hm:v∈insert z0 Z1:=(h1c u hu)▸mF.mpr ⟨hZeq▸q2 (q5 _ hv),⟨fun he=>(sM (hZeq▸q2 (q5 _ hv):v∈Z)).2 (he▸hCs hu),hna⟩⟩
      rcases kd.mp hm with rfl|hZ1 <;> [exact hz02 hv;exact dL.mp hZd_ hZ1 hv]
     have h21_:∀ u∈C2,∀ v∈Z1,H.Adj u v:=fun u hu v hv=>by
      by_contra hna
      have hm:v∈insert z0 Z2:=(h2c u hu)▸mF.mpr ⟨hZeq▸q2 (q3 _ hv),⟨fun he=>(sM (hZeq▸q2 (q3 _ hv):v∈Z)).2 (he▸(hCe▸q5 C1 hu)),hna⟩⟩
      rcases kd.mp hm with h0'|hZ2
      · exact hz01 (h0'▸hv)
      · exact dL.mp hZd_ hv hZ2
     have hHcl:∀ (C':List V),IC H C'→C'.length=2*k→z0∈C'→(C'.toFinset∩Z).card≤k→False:=fun C' hC'c hC'l hz0in hcap=>by
      have hsub:Z.filter (H.Adj z0)\C'.toFinset⊆(univ\C'.toFinset).filter (H.Adj z0):=fun u hu =>
       mF.mpr ⟨mS.mpr ⟨mUv u,(sM hu).2⟩,(fM (sM hu).1).2⟩
      have h1:(Z.filter (H.Adj z0)\C'.toFinset).card=(Z.filter (H.Adj z0)).card-(Z.filter (H.Adj z0)∩C'.toFinset).card:=by
       have:=ky (iSL:Z.filter (H.Adj z0)∩C'.toFinset⊆Z.filter (H.Adj z0))
       rwa [show Z.filter (H.Adj z0)\(Z.filter (H.Adj z0)∩C'.toFinset)=Z.filter (H.Adj z0)\C'.toFinset by ext z;simp only [mS,ks];tauto] at this
      have zeh:z0∈C'.toFinset∩Z:=ks.mpr ⟨q8.mpr hz0in,hz0Z⟩
      have h4:(Z.filter (H.Adj z0)∩C'.toFinset).card≤k-1:=by
       have:=kk (show Z.filter (H.Adj z0)∩C'.toFinset⊆(C'.toFinset∩Z).erase z0 from fun u hu =>
        mE.mpr ⟨fun he=>H.loopless.irrefl z0 (he▸(fM (ks.mp hu).1).2),ks.mpr ⟨(ks.mp hu).2,(fM (ks.mp hu).1).1⟩⟩)
       rw [cEr zeh] at this;omega
      have hHz:dIn H Z z0=dIn H (Z1∪Z2) z0:=by
       rw [← hZeq];dsimp [dIn];congr 1;ext u;simp only [mF,kd]
       exact ⟨fun ⟨h,ha⟩=>⟨h.resolve_left (fun he=>H.loopless.irrefl z0 (he▸ha)),ha⟩,fun ⟨h,ha⟩=>⟨Or.inr h,ha⟩⟩
      exact hnH (hCM (by omega) C' hC'c hC'l hz0in (by
       rw [← k5 H];have:=kk hsub;rw [h1,k5 H] at this;rw [hHz] at this;omega))
     rcases cAB hk hC.2.1 hCl hCs h1ge with ⟨i,hi,huC1,hwC1⟩|⟨i,hi,huC1,_,hwC1⟩
     · let Cr:=C.drop (i % C.length) ++ C.take (i % C.length)
       have hCr:IC H Cr:=uc hC i;have hCrl:Cr.length=2*k:=by dsimp [Cr];simp [kt,ke,kg];omega
       have hu':Cr[0]'(by omega)∈C1:=by dsimp [Cr];rw [kc i 0 (by omega) (by omega)];simp [qz (by omega:i<C.length)];exact huC1
       have hw':Cr[2]'(by omega)∈C1:=by dsimp [Cr];rw [kc i 2 (by omega) (by omega)];simp only [hCl];exact hwC1
       let P3:=Cr.take 3
       have h3p:IP H P3:=kp hCr (by omega);have h3l:P3.length=3:=by simp [P3,kg];omega
       have hPs:P3.toFinset⊆C.toFinset:=fun u hu=>q8.mpr ((kr i u).mp (kz (q8.mp hu)))
       obtain ⟨Cs,hCss,hCsc⟩:=kv (show k-3≤(C1\P3.toFinset).card by have:=lSd P3.toFinset C1;rw [uk h3p.1,h3l] at this;omega)
       obtain ⟨Rs,hRss,hRsc⟩:=kv (show k-1≤(Z2.filter (H.Adj z0)).card by rw [k5 H];omega)
       let r0:=Rs.toList[0]'(by rw [q4];omega);let r1:=Rs.toList[1]'(by rw [q4];omega);let Rrest:=Rs.toList.drop 2
       have hRr:Rrest.length=k-3:=by simp [Rrest,ke,q4];omega
       let Pmid:=aZ Cs.toList Rrest
       have zej:Pmid.length=2*(k-3):=by rw [uy _ _ (by rw [q4,hCsc,hRr]),q4,hCsc]
       have hPm:IP H Pmid:=aZp _ _ (km Cs) ((km Rs).sublist (dSb _ _)) (by rw [q4,hCsc,hRr])
        (fun u h1 h2=>(sM (hZeq▸q2 (q5 _ (fM (hRss (tM (kx h2)))).1):u∈Z)).2 (hCs (sM (hCss (tM h1))).1))
        (fun u h1 v h2=>zei u (sM (hCss (tM h1))).1 v (fM (hRss (tM (kx h2)))).1)
       let tail:=(P3 ++ [r1]) ++ Pmid
       have htp:IP H tail:=w3 (iPN h3p
        (fun h=>(sM (hZeq▸q2 (q5 _ (fM (hRss (tM (gM _)))).1):r1∈Z)).2 (hPs (q8.mpr h)))
        (fun _=>by
         rw [kq]
         have h3e:P3[P3.length-1]'(by omega)=Cr[2]'(by omega):=by simp only [h3l];dsimp [P3];rw [q9]
         rw [h3e];exact zei _ hw' _ (fM (hRss (tM (gM _)))).1)) hPm
        (fun u h1 h2=>by
         simp at h1;rcases (k4 _ _ (by rw [q4,hCsc,hRr]) u).mp h2 with hC|hR
         · rcases h1 with hP3u|rfl
           · exact (sM (hCss (tM hC))).2 (q8.mpr hP3u)
           · exact (sM (hZeq▸q2 (q5 _ (fM (hRss (tM (gM _)))).1):r1∈Z)).2 (hCs (sM (hCss (tM hC))).1)
         · rcases h1 with hP3u|rfl
           · exact (sM (hZeq▸q2 (q5 _ (fM (hRss (tM (kx hR)))).1):u∈Z)).2 (hPs (q8.mpr hP3u))
           · obtain ⟨j,hj,heq⟩:=k0 hR;dsimp [Rrest] at heq;rw [ko] at heq
             have:=q6 ((nI (km Rs)) (a₁:=⟨2+j,by rw [q4];omega⟩) (a₂:=⟨1,by rw [q4];omega⟩) heq);dsimp at this;omega)
        (fun _ hne=>by
         rw [ui _ (by simp),gLS,ku]
         exact aS (zei _ (sM (hCss (tM (ur _ _ (by rw [q4,hCsc,hRr]) hne)))).1 _ (fM (hRss (tM (gM _)))).1))
       let C':=z0 :: r0 :: tail
       have hC'p:IP H C':=k2 (k2 htp
        (fun h=>by
         simp [tail] at h;rcases h with hP3u|heq|hmid
         · exact (sM (hZeq▸q2 (q5 _ (fM (hRss (tM (gM _)))).1):r0∈Z)).2 (hPs (q8.mpr hP3u))
         · have:=q6 ((nI (km Rs)) (a₁:=⟨0,by rw [q4];omega⟩) (a₂:=⟨1,by rw [q4];omega⟩) heq);dsimp at this;omega
         · rcases (k4 _ _ (by rw [q4,hCsc,hRr]) r0).mp hmid with hC|hR
           · exact (sM (hZeq▸q2 (q5 _ (fM (hRss (tM (gM _)))).1):r0∈Z)).2 (hCs (sM (hCss (tM hC))).1)
           · obtain ⟨j,hj,heq⟩:=k0 hR;dsimp [Rrest] at heq;rw [ko] at heq
             have:=q6 ((nI (km Rs)) (a₁:=⟨2+j,by rw [q4];omega⟩) (a₂:=⟨0,by rw [q4];omega⟩) heq);dsimp at this;omega)
        (fun _=>by rw [ku];dsimp [tail];rw [q7 (by simp [h3l]),q7 (by omega)];dsimp [P3];rw [q9];exact aS (zei _ hu' _ (fM (hRss (tM (gM _)))).1)))
        (fun h=>by
         simp [tail] at h;rcases h with hz'|hP3u|hr1'|hmid
         · rw [hz'] at hz02;exact hz02 (fM (hRss (tM (gM _)))).1
         · exact (sM hz0Z).2 (hPs (q8.mpr hP3u))
         · rw [hr1'] at hz02;exact hz02 (fM (hRss (tM (gM _)))).1
         · rcases (k4 _ _ (by rw [q4,hCsc,hRr]) z0).mp hmid with hC|hR
           · exact (sM hz0Z).2 (hCs (sM (hCss (tM hC))).1)
           · exact hz02 (fM (hRss (tM (kx hR)))).1)
        (fun _=>by rw [ku];exact (fM (hRss (tM (gM _)))).2)
       have hC'l:C'.length=2*k:=by simp [C',tail,h3l,zej];omega
       have hC'c:IC H C':=w4 hC'p (by omega) (by
        have hLt:C'[C'.length-1]'(by omega)∈Rs:=by
         rw [← kq (by simp [C'])];dsimp [C'];rw [uh (by simp [tail] : tail ≠ [])]
         by_cases hne:Pmid=[]
         · have hgl:tail.getLast (by simp [tail])=r1:=by simp [tail,hne]
           rw [hgl];exact tM (gM _)
         · dsimp [tail];rw [ui _ hne,kq,aZt _ _ (by rw [q4,hCsc,hRr]) (by rw [hRr];by_contra h;exact hne (eNL (by rw [zej];omega)))]
           exact tM (kx (gM _))
        exact aS (fM (hRss hLt)).2)
       have hcap:(C'.toFinset∩Z).card≤k:=by
        have hs:C'.toFinset∩Z⊆insert z0 Rs:=fun u hu=>by
         obtain ⟨huC,huZ⟩:=ks.mp hu;have hm:=q8.mp huC;simp [C',tail] at hm
         rcases hm with hz'|hr0'|hP3u|hr1'|hmid
         · rw [hz'];exact kl z0 Rs
         · rw [hr0'];exact q2 (tM (gM _))
         · exact absurd (hPs (q8.mpr hP3u)) (sM huZ).2
         · rw [hr1'];exact q2 (tM (gM _))
         · rcases (k4 _ _ (by rw [q4,hCsc,hRr]) u).mp hmid with hC|hR
           · exact absurd (hCs (sM (hCss (tM hC))).1) (sM huZ).2
           · exact q2 (tM (kx hR))
        have:=kk hs;have:=ue z0 Rs;omega
       exact hHcl C' hC'c hC'l (by simp [C']) hcap
     · let Cr:=C.drop (i % C.length) ++ C.take (i % C.length)
       have hCr:IC H Cr:=uc hC i;have hCrl:Cr.length=2*k:=by dsimp [Cr];simp [kt,ke,kg];omega
       have hu':Cr[0]'(by omega)∈C1:=by dsimp [Cr];rw [kc i 0 (by omega) (by omega)];simp [qz (by omega:i<C.length)];exact huC1
       have hwC2:Cr[2]'(by omega)∈C2:=by
        have hm:Cr[2]'(by omega)∈C.toFinset:=q8.mpr ((kr i _).mp (gM _))
        exact (mU.mp (hCe.symm▸hm)).resolve_left fun h1=>hwC1 (by dsimp [Cr] at h1;rw [kc i 2 (by omega) (by omega)] at h1;simp only [hCl] at h1;exact h1)
       let P3:=Cr.take 3
       have h3p:IP H P3:=kp hCr (by omega);have h3l:P3.length=3:=by simp [P3,kg];omega
       have hPs:P3.toFinset⊆C.toFinset:=fun u hu=>q8.mpr ((kr i u).mp (kz (q8.mp hu)))
       obtain ⟨Cs,hCss,hCsc⟩:=kv (show k-3≤(C1\P3.toFinset).card by have:=lSd P3.toFinset C1;rw [uk h3p.1,h3l] at this;omega)
       obtain ⟨Rs,hRss,hRsc⟩:=kv (show k-2≤(Z2.filter (H.Adj z0)).card by rw [k5 H];omega)
       obtain ⟨q0,hq0f⟩:=kf.mp (by rw [k5 H];omega:0<(Z1.filter (H.Adj z0)).card)
       have ⟨hq1,hz0q0⟩:=fM hq0f
       let r0:=Rs.toList[0]'(by rw [q4];omega);let Rrest:=Rs.toList.drop 1
       have hRr:Rrest.length=k-3:=by simp [Rrest,ke,q4];omega
       let Pmid:=aZ Cs.toList Rrest
       have zej:Pmid.length=2*(k-3):=by rw [uy _ _ (by rw [q4,hCsc,hRr]),q4,hCsc]
       have hPm:IP H Pmid:=aZp _ _ (km Cs) ((km Rs).sublist (dSb _ _)) (by rw [q4,hCsc,hRr])
        (fun u h1 h2=>(sM (hZeq▸q2 (q5 _ (fM (hRss (tM (kx h2)))).1):u∈Z)).2 (hCs (sM (hCss (tM h1))).1))
        (fun u h1 v h2=>zei u (sM (hCss (tM h1))).1 v (fM (hRss (tM (kx h2)))).1)
       let Pq:=P3 ++ [q0]
       have hPq_p:IP H Pq:=iPN h3p (fun h=>(sM (hZeq▸q2 (q3 _ hq1):q0∈Z)).2 (hPs (q8.mpr h)))
        (fun _=>by
         rw [kq]
         have h3e:P3[P3.length-1]'(by omega)=Cr[2]'(by omega):=by simp only [h3l];dsimp [P3];rw [q9]
         rw [h3e];exact h21_ _ hwC2 q0 hq1)
       have htp:IP H (Pmid ++ Pq):=w3 hPm hPq_p
        (fun u h1 h2=>by
         simp [Pq] at h2;rcases (k4 _ _ (by rw [q4,hCsc,hRr]) u).mp h1 with hC|hR
         · rcases h2 with hP3u|heq
           · exact (sM (hCss (tM hC))).2 (q8.mpr hP3u)
           · exact (sM (hZeq▸q2 (q3 _ (heq▸hq1)):u∈Z)).2 (hCs (sM (hCss (tM hC))).1)
         · have huZ2:=(fM (hRss (tM (kx hR)))).1
           rcases h2 with hP3u|rfl
           · exact (sM (hZeq▸q2 (q5 _ huZ2):u∈Z)).2 (hPs (q8.mpr hP3u))
           · exact dL.mp hZd_ hq1 huZ2)
        (fun hne _=>by
         have hl:Pmid[Pmid.length-1]'(by have:=lPN hne;omega)∈Rs:=by
          rw [aZt _ _ (by rw [q4,hCsc,hRr]) (by rw [hRr];by_contra h;exact hne (eNL (by rw [zej];omega)))];exact tM (kx (gM _))
         rw [kq,ku];dsimp [Pq];rw [q7 (by omega)];dsimp [P3];rw [q9];exact aS (zei _ hu' _ (fM (hRss hl)).1))
       let C':=z0 :: r0 :: (Pmid ++ Pq)
       have hC'p:IP H C':=k2 (k2 htp
        (fun h=>by
         simp [Pq] at h;rcases h with hmid|hP3u|heq
         · rcases (k4 _ _ (by rw [q4,hCsc,hRr]) r0).mp hmid with hC|hR
           · exact (sM (hZeq▸q2 (q5 _ (fM (hRss (tM (gM _)))).1):r0∈Z)).2 (hCs (sM (hCss (tM hC))).1)
           · obtain ⟨j,hj,heq⟩:=k0 hR;dsimp [Rrest] at heq;rw [ko] at heq
             have:=q6 ((nI (km Rs)) (a₁:=⟨1+j,by rw [q4];omega⟩) (a₂:=⟨0,by rw [q4];omega⟩) heq);dsimp at this;omega
         · exact (sM (hZeq▸q2 (q5 _ (fM (hRss (tM (gM _)))).1):r0∈Z)).2 (hPs (q8.mpr hP3u))
         · exact dL.mp hZd_ (heq.symm▸hq1) (fM (hRss (tM (gM _)))).1)
        (fun _=>by
         rw [ku];by_cases hne:Pmid=[]
         · simp only [hne,List.nil_append];dsimp [Pq];rw [q7 (by omega)];dsimp [P3];rw [q9];exact aS (zei _ hu' r0 (fM (hRss (tM (gM _)))).1)
         · rw [q7 (lPN hne)];exact aS (zei _ (sM (hCss (tM (ur _ _ (by rw [q4,hCsc,hRr]) hne)))).1 r0 (fM (hRss (tM (gM _)))).1)))
        (fun h=>by
         simp [Pq] at h;rcases h with hz'|hmid|hP3u|hq0'
         · rw [hz'] at hz02;exact hz02 (fM (hRss (tM (gM _)))).1
         · rcases (k4 _ _ (by rw [q4,hCsc,hRr]) z0).mp hmid with hC|hR
           · exact (sM hz0Z).2 (hCs (sM (hCss (tM hC))).1)
           · exact hz02 (fM (hRss (tM (kx hR)))).1
         · exact (sM hz0Z).2 (hPs (q8.mpr hP3u))
         · rw [hq0'] at hz01;exact hz01 hq1)
        (fun _=>by rw [ku];exact (fM (hRss (tM (gM _)))).2)
       have hC'l:C'.length=2*k:=by simp [C',Pq,h3l,zej];omega
       have hC'c:IC H C':=w4 hC'p (by omega) (by
        have hLt:C'[C'.length-1]'(by omega)=q0:=by
         rw [← kq (by simp [C'])];dsimp [C'];rw [uh (by simp [Pq] : Pmid ++ Pq ≠ []),ui _ (by simp [Pq]),ui _ (by simp),gLS]
        rw [hLt];exact aS hz0q0)
       have hcap:(C'.toFinset∩Z).card≤k:=by
        have hs:C'.toFinset∩Z⊆insert z0 (insert q0 Rs):=fun u hu=>by
         obtain ⟨huC,huZ⟩:=ks.mp hu;have hm:=q8.mp huC;simp [C',Pq] at hm
         rcases hm with hz'|hr0'|hmid|hP3u|hq0'
         · rw [hz'];exact kl z0 _
         · rw [hr0'];exact q2 (q2 (tM (gM _)))
         · rcases (k4 _ _ (by rw [q4,hCsc,hRr]) u).mp hmid with hC|hR
           · exact absurd (hCs (sM (hCss (tM hC))).1) (sM huZ).2
           · exact q2 (q2 (tM (kx hR)))
         · exact absurd (hPs (q8.mpr hP3u)) (sM huZ).2
         · rw [hq0'];exact q2 (kl q0 Rs)
        have:=kk hs;have:=ue z0 (insert q0 Rs);have:=ue q0 Rs;omega
       exact hHcl C' hC'c hC'l (by simp [C']) hcap
lemma cS1 {V:Type*} [DecidableEq V] {G:sG V} {X Z S P:Finset V} {p:V→V} {k:ℕ}
  (hk:3≤k) (hXc:X.card=k) (hXZ:Disjoint X Z)
  (hSc:S.card=k-1) (hdS:Disjoint S P) (hSe_:S∪P=Z)
  (hpm:∀ a∈X,p a∈P) (hpI:∀ a∈X,∀ b∈X,p a=p b→a=b)
  (hpf:∀ a∈X,Z.filter (G.Adj a)=insert (p a) S)
  {v u w s0:V} (hvX:v∈X) (huX:u∈X) (huv:u≠v)
  (hwX:w∉X) (hwZ:w∉Z) (hs0S:s0∈S) (hws:G.Adj w s0) (hwp:G.Adj w (p u)) :
  ∃ C':List V,IC G C'∧C'.length=2*k∧v∈C'∧(∀ s∈S,s∈C')∧
   C'.toFinset⊆insert w (X∪S∪{p u})∧p v∉C':=by
 obtain ⟨x',hx'e⟩:=kf.mp (by rw [cEr (mE.mpr ⟨huv,huX⟩),cEr hvX];omega:0<((X.erase v).erase u).card)
 let Xrem:=((X.erase v).erase u).erase x'
 have zew:Xrem.card=k-3:=by rw [cEr hx'e,cEr (mE.mpr ⟨huv,huX⟩),cEr hvX,hXc];omega
 obtain ⟨sl,hsle⟩:=kf.mp (by rw [cEr hs0S];omega:0<(S.erase s0).card)
 have hsS:=fE hsle;have hsl0:sl≠s0:=(eM hsle).1
 let Smid:=(S.erase s0).erase sl
 have zex:Smid.card=k-3:=by rw [cEr hsle,cEr hs0S,hSc];omega
 have hG_XS:∀ a∈X,∀ s∈S,G.Adj a s:=fun a ha s hs=>(fM ((hpf a ha).symm▸q2 hs)).2
 have hXp:∀ a∈X,G.Adj a (p a):=fun a ha=>(fM ((hpf a ha).symm▸kl (p a) S)).2
 let Pmid:=aZ Smid.toList Xrem.toList
 have hPml:Pmid.length=2*(k-3):=by rw [uy _ _ (by simp [q4,zex,zew]),q4,zex]
 have hPm:IP G Pmid:=aZp _ _ (km Smid) (km Xrem) (by simp [q4,zex,zew])
  (fun a ha hb=>dL.mp hXZ (fE (fE (fE (tM hb)))) (hSe_▸q3 _ (fE (fE (tM ha)))))
  (fun a ha b hb=>aS (hG_XS b (fE (fE (fE (tM hb)))) a (fE (fE (tM ha)))))
 have zey:IP G (Pmid ++ [sl]):=iPN hPm
  (fun h=>by
   rcases (k4 _ _ (by simp [q4,zex,zew]) sl).mp h with h1|h2
   · exact (eM (tM h1)).1 rfl
   · exact dL.mp hXZ (fE (fE (fE (tM h2)))) (hSe_▸q3 _ hsS))
  (fun hne=>by
   rw [kq,aZt _ _ (by simp [q4,zex,zew]) (by rw [q4,zew];by_contra h;exact hne (eNL (by rw [hPml];omega)))]
   exact hG_XS _ (fE (fE (fE (tM (gM _))))) sl hsS)
 have h5_p:IP G [v,s0,w,p u,u]:=⟨by
  have hAB:∀ a∈X,∀ b∈Z,a≠b:=fun a ha b hb he=>dL.mp hXZ ha (he▸hb)
  have hSPn:∀ s∈S,∀ q∈P,s≠q:=fun s hs q hq he=>dL.mp hdS hs (he▸hq)
  simp [hAB v hvX s0 (hSe_▸q3 _ hs0S),show v≠w from fun h=>hwX (h▸hvX),hAB v hvX (p u) (hSe_▸q5 _ (hpm u huX)),huv.symm,
   show s0≠w from fun h=>hwZ (h▸hSe_▸q3 _ hs0S),hSPn s0 hs0S (p u) (hpm u huX),(hAB u huX s0 (hSe_▸q3 _ hs0S)).symm,
   show w≠p u from fun h=>hwZ (h.symm▸hSe_▸q5 _ (hpm u huX)),show w≠u from fun h=>hwX (h.symm▸huX),
   (hAB u huX (p u) (hSe_▸q5 _ (hpm u huX))).symm],
  fun i hi=>match i with
  |0=>hG_XS v hvX s0 hs0S|1=>aS hws|2=>hwp|3=>aS (hXp u huX)|_+4=>by simp only [k8,y7] at hi;omega⟩
 let C':=[v,s0,w,p u,u] ++ (Pmid ++ [sl])
 have hC'p:IP G C':=w3 h5_p zey
  (fun a h1 h2=>by
   simp at h1 h2;rcases h2 with hmid|rfl
   · rcases (k4 _ _ (by simp [q4,zex,zew]) a).mp hmid with hS|hX
     · have haS:=fE (fE (tM hS))
       rcases h1 with rfl|rfl|rfl|rfl|rfl
       · exact dL.mp hXZ hvX (hSe_▸q3 _ haS)
       · exact (eM (fE (tM hS))).1 rfl
       · exact hwZ (hSe_▸q3 _ haS)
       · exact dL.mp hdS haS (hpm u huX)
       · exact dL.mp hXZ huX (hSe_▸q3 _ haS)
     · have haX:=fE (fE (fE (tM hX)))
       rcases h1 with rfl|rfl|rfl|rfl|rfl
       · exact (eM (fE (fE (tM hX)))).1 rfl
       · exact dL.mp hXZ haX (hSe_▸q3 _ hs0S)
       · exact hwX haX
       · exact dL.mp hXZ haX (hSe_▸q5 _ (hpm u huX))
       · exact (eM (fE (tM hX))).1 rfl
   · rcases h1 with rfl|rfl|rfl|rfl|rfl
     · exact dL.mp hXZ hvX (hSe_▸q3 _ hsS)
     · exact hsl0 rfl
     · exact hwZ (hSe_▸q3 _ hsS)
     · exact dL.mp hdS hsS (hpm u huX)
     · exact dL.mp hXZ huX (hSe_▸q3 _ hsS))
  (fun _ _=>by
   have hh:G.Adj u ((Pmid ++ [sl]).head (by simp)):=by
    cases hP:Pmid with
    |nil=>exact hG_XS u huX sl hsS
    |cons a as=>
     have hne':Pmid≠[]:=by simp [hP]
     have hm:=ur _ _ (by simp [q4,zex,zew]) hne'
     have ha:a∈Smid.toList:=by
      dsimp only [Pmid] at hP
      have h0:(aZ Smid.toList Xrem.toList)[0]'(by rw [hP];simp)=a:=by simp [hP]
      rwa [h0] at hm
     simpa using hG_XS u huX a (fE (fE (tM ha)))
   simpa [kq] using hh)
 have hC'l:C'.length=2*k:=by simp [C',hPml];omega
 refine ⟨C',w4 hC'p (by omega) (by
  rw [show C'[C'.length-1]'(by omega)=sl by rw [← kq (by simp [C'])];dsimp [C'];simp [uh,ui,gLS]]
  exact aS (hG_XS v hvX sl hsS)),hC'l,by simp [C'],?_,?_,?_⟩
 · intro s hs;simp [C']
   by_cases h1:s=s0
   · exact Or.inr (Or.inl h1)
   · by_cases h2:s=sl
     · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))
     · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((k4 _ _ (by simp [q4,zex,zew]) s).mpr (Or.inl (mTL.mpr (mE.mpr ⟨h2,mE.mpr ⟨h1,hs⟩⟩)))))))))
 · intro a ha;have hm:=q8.mp ha;simp [C'] at hm
   rcases hm with hv'|hs0'|hw'|hpu'|hu'|hmid|hsl'
   · rw [hv'];exact q2 (q3 _ (q3 _ hvX))
   · rw [hs0'];exact q2 (q3 _ (q5 _ hs0S))
   · rw [hw'];exact kl w _
   · rw [hpu'];exact q2 (q5 _ (w0.mpr rfl))
   · rw [hu'];exact q2 (q3 _ (q3 _ huX))
   · rcases (k4 _ _ (by simp [q4,zex,zew]) a).mp hmid with hS|hX
     · exact q2 (q3 _ (q5 _ (fE (fE (tM hS)))))
     · exact q2 (q3 _ (q3 _ (fE (fE (fE (tM hX))))))
   · rw [hsl'];exact q2 (q3 _ (q5 _ hsS))
 · intro hm;simp [C'] at hm
   rcases hm with h1|h2|h3|h4|h5|hmid|h6
   · exact dL.mp hXZ hvX (h1.symm▸hSe_▸q5 _ (hpm v hvX))
   · exact dL.mp hdS (h2.symm▸hs0S) (hpm v hvX)
   · exact hwZ (h3.symm▸hSe_▸q5 _ (hpm v hvX))
   · exact huv (hpI u huX v hvX h4.symm)
   · exact dL.mp hXZ huX (h5.symm▸hSe_▸q5 _ (hpm v hvX))
   · rcases (k4 _ _ (by simp [q4,zex,zew]) (p v)).mp hmid with hS|hX
     · exact dL.mp hdS (fE (fE (tM hS))) (hpm v hvX)
     · exact dL.mp hXZ (fE (fE (fE (tM hX)))) (hSe_▸q5 _ (hpm v hvX))
   · exact dL.mp hdS (h6.symm▸hsS) (hpm v hvX)
lemma cS2 {V:Type*} [DecidableEq V] {G:sG V} {X Z S P:Finset V} {p:V→V} {k:ℕ}
  (hk:3≤k) (hXc:X.card=k) (hXZ:Disjoint X Z)
  (hSc:S.card=k-1) (hdS:Disjoint S P) (hSe_:S∪P=Z)
  (hpm:∀ a∈X,p a∈P) (hpI:∀ a∈X,∀ b∈X,p a=p b→a=b)
  (hpf:∀ a∈X,Z.filter (G.Adj a)=insert (p a) S)
  {v w s0:V} (hvX:v∈X) (hwX:w∉X) (hwZ:w∉Z) (hs0S:s0∈S) (hwP:∀ q∈P,G.Adj w q) :
  ∃ C':List V,IC G C'∧C'.length=2*k∧v∈C'∧s0∈C'∧
   C'.toFinset⊆insert w (X∪S∪P)∧∃ sl∈S,sl∉C':=by
 obtain ⟨sl,hsle⟩:=kf.mp (by rw [cEr hs0S];omega:0<(S.erase s0).card)
 have hsS:=fE hsle;have hsl0:sl≠s0:=(eM hsle).1
 obtain ⟨u1,hu1e⟩:=kf.mp (by rw [cEr hvX];omega:0<(X.erase v).card)
 have hu1X:=fE hu1e;have hu1v:u1≠v:=(eM hu1e).1
 let Smid:=(S.erase s0).erase sl
 have zfd:Smid.card=k-3:=by rw [cEr hsle,cEr hs0S,hSc];omega
 obtain ⟨Xmid,hXms,hXm_⟩:=kv (show k-3≤((X.erase v).erase u1).card by rw [cEr hu1e,cEr hvX,hXc];omega)
 have zfc:∀ a∈X,∀ s∈S,G.Adj a s:=fun a ha s hs=>(fM ((hpf a ha).symm▸q2 hs)).2
 have hXp:∀ a∈X,G.Adj a (p a):=fun a ha=>(fM ((hpf a ha).symm▸kl (p a) S)).2
 let Pmid:=aZ Xmid.toList Smid.toList
 have hPml:Pmid.length=2*(k-3):=by rw [uy _ _ (by simp [q4,hXm_,zfd]),q4,hXm_]
 have hPm:IP G Pmid:=aZp _ _ (km Xmid) (km Smid) (by simp [q4,hXm_,zfd])
  (fun a ha hb=>dL.mp hXZ (fE (fE (hXms (tM ha)))) (hSe_▸q3 _ (fE (fE (tM hb)))))
  (fun a ha b hb=>zfc a (fE (fE (hXms (tM ha)))) b (fE (fE (tM hb))))
 have h4_p:IP G [u1,p u1,w,p v]:=⟨by
  have hAB:∀ a∈X,∀ b∈Z,a≠b:=fun a ha b hb he=>dL.mp hXZ ha (he▸hb)
  simp [hAB u1 hu1X (p u1) (hSe_▸q5 _ (hpm u1 hu1X)),show u1≠w from fun h=>hwX (h▸hu1X),
   hAB u1 hu1X (p v) (hSe_▸q5 _ (hpm v hvX)),show p u1≠w from fun h=>hwZ (h▸hSe_▸q5 _ (hpm u1 hu1X)),
   show p u1≠p v from fun h=>hu1v (hpI u1 hu1X v hvX h),show w≠p v from fun h=>hwZ (h.symm▸hSe_▸q5 _ (hpm v hvX))],
  fun i hi=>match i with
  |0=>hXp u1 hu1X|1=>aS (hwP _ (hpm u1 hu1X))|2=>hwP _ (hpm v hvX)|_+3=>by simp only [k8,y7] at hi;omega⟩
 have htp:IP G (Pmid ++ [u1,p u1,w,p v]):=w3 hPm h4_p
  (fun a h1 h2=>by
   simp at h2;rcases (k4 _ _ (by simp [q4,hXm_,zfd]) a).mp h1 with hX|hS
   · have haX:=fE (fE (hXms (tM hX)))
     rcases h2 with rfl|rfl|rfl|rfl
     · exact (eM (hXms (tM hX))).1 rfl
     · exact dL.mp hXZ haX (hSe_▸q5 _ (hpm u1 hu1X))
     · exact hwX haX
     · exact dL.mp hXZ haX (hSe_▸q5 _ (hpm v hvX))
   · have haS:=fE (fE (tM hS))
     rcases h2 with rfl|rfl|rfl|rfl
     · exact dL.mp hXZ hu1X (hSe_▸q3 _ haS)
     · exact dL.mp hdS haS (hpm u1 hu1X)
     · exact hwZ (hSe_▸q3 _ haS)
     · exact dL.mp hdS haS (hpm v hvX))
  (fun hne _=>by
   rw [kq,aZt _ _ (by simp [q4,hXm_,zfd]) (by rw [q4,zfd];by_contra h;exact hne (eNL (by rw [hPml];omega))),ku]
   exact aS (zfc u1 hu1X _ (fE (fE (tM (gM _))))))
 let C':=v :: s0 :: (Pmid ++ [u1,p u1,w,p v])
 have hC'p:IP G C':=k2 (k2 htp
  (fun h=>by
   simp at h;rcases h with hmid|hu1'|hp1'|hw'|hpv'
   · rcases (k4 _ _ (by simp [q4,hXm_,zfd]) s0).mp hmid with hX|hS
     · exact dL.mp hXZ (fE (fE (hXms (tM hX)))) (hSe_▸q3 _ hs0S)
     · exact (eM (fE (tM hS))).1 rfl
   · exact dL.mp hXZ (hu1'▸hu1X) (hSe_▸q3 _ hs0S)
   · exact dL.mp hdS hs0S (hp1'▸hpm u1 hu1X)
   · exact hwZ (hw'▸hSe_▸q3 _ hs0S)
   · exact dL.mp hdS hs0S (hpv'▸hpm v hvX))
  (fun _=>by
   have hh:G.Adj s0 ((Pmid ++ [u1,p u1,w,p v]).head (by simp)):=by
    cases hP:Pmid with
    |nil=>exact aS (zfc u1 hu1X s0 hs0S)
    |cons a as=>
     have hne':Pmid≠[]:=by simp [hP]
     have hm:=ur _ _ (by simp [q4,hXm_,zfd]) hne'
     have ha:a∈Xmid.toList:=by
      dsimp only [Pmid] at hP
      have h0:(aZ Xmid.toList Smid.toList)[0]'(by rw [hP];simp)=a:=by simp [hP]
      rwa [h0] at hm
     simpa using aS (zfc a (fE (fE (hXms (tM ha)))) s0 hs0S)
   simpa [ku] using hh))
  (fun h=>by
   simp at h;rcases h with hs0'|hmid|hu1'|hp1'|hw'|hpv'
   · exact dL.mp hXZ hvX (hs0'▸hSe_▸q3 _ hs0S)
   · rcases (k4 _ _ (by simp [q4,hXm_,zfd]) v).mp hmid with hX|hS
     · exact (eM (fE (hXms (tM hX)))).1 rfl
     · exact dL.mp hXZ hvX (hSe_▸q3 _ (fE (fE (tM hS))))
   · exact hu1v hu1'.symm
   · exact dL.mp hXZ hvX (hp1'▸hSe_▸q5 _ (hpm u1 hu1X))
   · exact hwX (hw'▸hvX)
   · exact dL.mp hXZ hvX (hpv'▸hSe_▸q5 _ (hpm v hvX)))
  (fun _=>by rw [ku];exact zfc v hvX s0 hs0S)
 have hC'l:C'.length=2*k:=by simp [C',hPml];omega
 refine ⟨C',w4 hC'p (by omega) (by rw [show C'[C'.length-1]'(by omega)=p v by rw [← kq (by simp [C'])];dsimp [C'];simp];exact aS (hXp v hvX)),
  hC'l,by simp [C'],by simp [C'],?_,sl,hsS,?_⟩
 · intro a ha;have hm:=q8.mp ha;simp [C'] at hm
   rcases hm with h1|h2|hmid|h4|h5|h6|h7
   · rw [h1];exact q2 (q3 _ (q3 _ hvX))
   · rw [h2];exact q2 (q3 _ (q5 _ hs0S))
   · rcases (k4 _ _ (by simp [q4,hXm_,zfd]) a).mp hmid with hX|hS
     · exact q2 (q3 _ (q3 _ (fE (fE (hXms (tM hX))))))
     · exact q2 (q3 _ (q5 _ (fE (fE (tM hS)))))
   · rw [h4];exact q2 (q3 _ (q3 _ hu1X))
   · rw [h5];exact q2 (q5 _ (hpm u1 hu1X))
   · rw [h6];exact kl w _
   · rw [h7];exact q2 (q5 _ (hpm v hvX))
 · intro hm;simp [C'] at hm
   rcases hm with rfl|rfl|hmid|rfl|hq|rfl|hq
   · exact dL.mp hXZ hvX (hSe_▸q3 _ hsS)
   · exact hsl0 rfl
   · rcases (k4 _ _ (by simp [q4,hXm_,zfd]) sl).mp hmid with hX|hS
     · exact dL.mp hXZ (fE (fE (hXms (tM hX)))) (hSe_▸q3 _ hsS)
     · exact (eM (tM hS)).1 rfl
   · exact dL.mp hXZ hu1X (hSe_▸q3 _ hsS)
   · exact dL.mp hdS hsS (hq▸hpm u1 hu1X)
   · exact hwZ (hSe_▸q3 _ hsS)
   · exact dL.mp hdS hsS (hq▸hpm v hvX)
lemma eCC {V:Type*} [Fintype V] [DecidableEq V] {H:sG V} {k l:ℕ}
  (hk:3≤k) (hkl:k≤l) (hN:fCd V=2*k+2*l-1)
  (hnH:¬ y8 H k l) (hnHc:¬ y8 Hᶜ k l)
  (C:List V) (hC:IC H C) (hCl:C.length=2*k)
  {X:Finset V} (hXs:X⊆C.toFinset) (hXc:X.card=k) {v:V} (hvX:v∈X) :
  ∃ C' : List V, IC Hᶜ C' ∧ C'.length = 2 * k ∧ v ∈ C' ∧
   ∃ m : ℕ, m ≤ 1 ∧ (C'.toFinset ∩ (C.toFinset \ X)).card ≤ m ∧
    dIn Hᶜ (univ \ C.toFinset) v - (k - m) ≤ dIn Hᶜ ((univ \ C.toFinset) \ C'.toFinset) v := by
 let Z:=univ\C.toFinset;let F':=C.toFinset\X
 have hCc:C.toFinset.card=2*k:=by rw [uk hC.2.1,hCl]
 have hZc:Z.card=2*l-1:=by have:=ky (ug C.toFinset);rw [uj,hN,hCc] at this;dsimp [Z];omega
 have hFc:F'.card=k:=by rw [ky hXs,hCc,hXc];omega
 have hXZ:Disjoint X Z:=dL.mpr fun a ha hz=>(sM hz).2 (hXs ha)
 have hFX:Disjoint F' X:=dL.mpr fun a h1 h2=>(sM h1).2 h2
 have hFZ:Disjoint F' Z:=dL.mpr fun a h1 h2=>(sM h2).2 (sM h1).1
 have hHcg:∀ u∈C,l≤dIn Hᶜ Z u:=fun u hu=>by
  have:=dCN H Z (fun h=>(sM h).2 (q8.mpr hu))
  have:dIn H Z u≤l-1:=by by_contra h;exact hnH (hCM (by omega) C hC hCl hu (show l ≤ dIn H Z u by omega))
  omega
 have hZr_:∀ (C':List V) (cap:ℕ),(C'.toFinset∩Z).card≤cap→
   dIn Hᶜ Z v-cap≤dIn Hᶜ (Z\C'.toFinset) v:=fun C' cap hcap=>by
  have h1:=dDG Hᶜ Z (C'.toFinset∩Z) v
  rw [show Z\(C'.toFinset∩Z)=Z\C'.toFinset by ext z;simp only [mS,ks];tauto] at h1;omega
 rcases jBD Hᶜ X Z k l hXZ (by omega) hkl hXc (le_of_eq hZc) (Or.inl hk) (fun a ha=>hHcg a (q8.mp (hXs ha))) with ⟨C',hC'c,hC'l,hC'a⟩|hcut|hcr
 · have himg:((univ:Finset (Fin k)).image fun j=>C'[2*j.val]'(by omega))=X:=eSC
    (fun a ha=>by obtain ⟨j,_,rfl⟩:=mI.mp ha;exact (hC'a (2*j.val) (by omega)).1 (by omega))
    (by rw [w6]
        · simp [hXc]
        · intro a b hab;exact Fin.ext (by have:=congrArg Fin.val (nIF (n:=2*k) hC'c.2.1 (a:=⟨2*a.val,by omega⟩) (b:=⟨2*b.val,by omega⟩) (by omega) (by omega) hab);dsimp at this;omega))
   obtain ⟨j,_,hj⟩:=mI.mp (himg.symm▸hvX)
   have hcZ:(C'.toFinset∩Z).card≤k:=by
    let img:=(univ:Finset (Fin k)).image fun t=>C'[2*t.val+1]'(by omega)
    exact (kk (t:=img) fun u hu=>by
     obtain ⟨t,ht,rfl⟩:=k0 (q8.mp (ks.mp hu).1)
     by_cases he:t % 2=0
     · exact absurd ((hC'a t ht).1 he) (fun hX=>dL.mp hXZ hX (ks.mp hu).2)
     · exact mI.mpr ⟨⟨t / 2,by omega⟩,mUv _,by dsimp;congr 1;omega⟩).trans (cIL.trans (by simp))
   have hcF:(C'.toFinset∩F').card=0:=cEZ.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u hu=>by
    obtain ⟨huC,huF⟩:=ks.mp hu;obtain ⟨t,ht,rfl⟩:=k0 (q8.mp huC)
    by_cases he:t % 2=0
    · exact dL.mp hFX huF ((hC'a t ht).1 he)
    · exact dL.mp hFZ huF ((hC'a t ht).2 (by omega)))
   exact ⟨C',hC'c,hC'l,hj▸gM _,0,by omega,by rw [hcF],hZr_ C' k hcZ⟩
 · obtain ⟨z0,Z1,Z2,X1,X2,hz0Z,hZ1c,hZ2c,hZd_,hz01,hz02,hZeq,h1e,h2e,hdX,hXe,h1N,h2N⟩:=hcut
   have hsw:∃ Y1 Y2 A1 A2:Finset V,Y1.card=l-1∧Y2.card=l-1∧Disjoint Y1 Y2∧z0∉Y1∧z0∉Y2∧
     insert z0 (Y1∪Y2)=Z∧A1.Nonempty∧A2.Nonempty∧Disjoint A1 A2∧A1∪A2=X∧v∈A1∧
     (∀ a∈A1,Z.filter (Hᶜ.Adj a)=insert z0 Y1)∧(∀ a∈A2,Z.filter (Hᶜ.Adj a)=insert z0 Y2):=by
    rcases mU.mp (hXe.symm▸hvX) with h1|h2
    · exact ⟨Z1,Z2,X1,X2,hZ1c,hZ2c,hZd_,hz01,hz02,hZeq,h1e,h2e,hdX,hXe,h1,fun a ha=>by convert h1N a ha,fun a ha=>by convert h2N a ha⟩
    · exact ⟨Z2,Z1,X2,X1,hZ2c,hZ1c,hZd_.symm,hz02,hz01,by rwa [uCm],h2e,h1e,hdX.symm,by rwa [uCm],h2,fun a ha=>by convert h2N a ha,fun a ha=>by convert h1N a ha⟩
   obtain ⟨Y1,Y2,A1,A2,hY1c,hY2c,hYd,hy01,hy02,hYe,hA1e,hA2e,hAd,hAe,hvA1,h1a,h2a⟩:=hsw
   by_cases hmix:∃ w∈F',(Y1.filter (Hᶜ.Adj w)).Nonempty∧(Y2.filter (Hᶜ.Adj w)).Nonempty
   · obtain ⟨w,hwF',⟨z1,hz1f⟩,⟨z2,hz2f⟩⟩:=hmix
     obtain ⟨C',hC'c,hC'l,hvC',_,_,_,_,hCs_,hcap⟩:=cSS hk hkl hXc hXZ hz0Z hY1c hY2c hYd hy01 hy02 hYe
      hA1e hA2e hAd hAe (fun a ha=>by convert h1a a ha) (fun a ha=>by convert h2a a ha) hvA1 (dL.mp hFX hwF') (dL.mp hFZ hwF') (fM hz1f).1 (fM hz2f).1 (fM hz1f).2 (fM hz2f).2
     have hcF:(C'.toFinset∩F').card≤1:=(kk fun u hu=>by
      obtain ⟨huC,huF⟩:=ks.mp hu
      rcases kd.mp (hCs_ huC) with hw'|hXZ'
      · rw [hw'];exact w0.mpr rfl
      · rcases mU.mp hXZ' with hX|hZ <;> [exact absurd hX (dL.mp hFX huF);exact absurd hZ (dL.mp hFZ huF)]).trans (by simp)
     have hZr:insert z0 Y1\C'.toFinset⊆(Z\C'.toFinset).filter (Hᶜ.Adj v):=fun u hu =>
      mF.mpr ⟨mS.mpr ⟨hYe▸(kd.mp (sM hu).1).elim (fun h=>by rw [h];exact kl z0 _) (fun h=>q2 (q3 _ h)),(sM hu).2⟩,(fM ((h1a v hvA1).symm▸(sM hu).1)).2⟩
     have hdZ:dIn Hᶜ Z v=l:=by rw [← k5 Hᶜ,h1a v hvA1,kw hy01,hY1c];omega
     have hRc_:l-(k-1)≤(insert z0 Y1\C'.toFinset).card:=by
      have h1:=ky (iSL:insert z0 Y1∩C'.toFinset⊆insert z0 Y1)
      rw [show insert z0 Y1\(insert z0 Y1∩C'.toFinset)=insert z0 Y1\C'.toFinset by ext z;simp only [mS,ks];tauto] at h1
      rw [iCm] at h1;rw [kw hy01,hY1c] at h1;omega
     exact ⟨C',hC'c,hC'l,hvC',1,le_rfl,hcF,by rw [hdZ,← k5 Hᶜ];exact hRc_.trans (kk hZr)⟩
   · exfalso;push Not at hmix
     let C1:=C.toFinset.filter fun a=>Z.filter (Hᶜ.Adj a)=insert z0 Y1
     let C2:=C.toFinset.filter fun a=>Z.filter (Hᶜ.Adj a)=insert z0 Y2
     have hne:insert z0 Y1≠insert z0 Y2:=fun heq=>by
      obtain ⟨y1,hy1⟩:=kf.mp (by omega:0<Y1.card)
      rcases kd.mp (heq▸q2 hy1) with rfl|hy2 <;> [exact hy01 hy1;exact dL.mp hYd hy1 hy2]
     have hCe:C1∪C2=C.toFinset:=um (w8 (ki _ _) (ki _ _)) fun w hwC=>by
      by_cases hwX:w∈X
      · rcases mU.mp (hAe.symm▸hwX) with h1|h2
        · exact q3 _ (mF.mpr ⟨hwC,h1a w h1⟩)
        · exact q5 _ (mF.mpr ⟨hwC,h2a w h2⟩)
      · have hd:=hHcg w (q8.mp hwC);have hdw:l≤(Z.filter (Hᶜ.Adj w)).card:=by rw [k5 Hᶜ];exact hd
        by_cases h1:(Y1.filter (Hᶜ.Adj w)).Nonempty
        · have h2:=hmix w (mS.mpr ⟨hwC,hwX⟩) h1
          exact q3 _ (mF.mpr ⟨hwC,eSC (fun u hu=>by
           obtain ⟨huZ,ha⟩:=fM hu;rw [← hYe] at huZ
           rcases kd.mp huZ with h0'|h12
           · rw [h0'];exact kl z0 Y1
           · rcases mU.mp h12 with hy1|hy2 <;> [exact q2 hy1;exact absurd (mF.mpr ⟨hy2,ha⟩) (by rw [h2];simp)]) (by rw [kw hy01,hY1c];omega)⟩)
        · exact q5 _ (mF.mpr ⟨hwC,eSC (fun u hu=>by
           obtain ⟨huZ,ha⟩:=fM hu;rw [← hYe] at huZ
           rcases kd.mp huZ with h0'|h12
           · rw [h0'];exact kl z0 Y2
           · rcases mU.mp h12 with hy1|hy2 <;> [exact absurd ⟨u,mF.mpr ⟨hy1,ha⟩⟩ h1;exact q2 hy2]) (by rw [kw hy02,hY2c];omega)⟩)
     exact fSC hk hkl hN hnH hnHc C hC hCl
      ⟨z0,Y1,Y2,C1,C2,hz0Z,hY1c,hY2c,hYd,hy01,hy02,hYe,
       let ⟨a,ha⟩:=hA1e;⟨a,mF.mpr ⟨hXs (hAe▸q3 _ ha),h1a a ha⟩⟩,
       let ⟨a,ha⟩:=hA2e;⟨a,mF.mpr ⟨hXs (hAe▸q5 _ ha),h2a a ha⟩⟩,
       dL.mpr fun a h1 h2=>hne ((fM h1).2.symm.trans (fM h2).2),hCe,fun a ha=>by convert (fM ha).2,fun a ha=>by convert (fM ha).2⟩
 · obtain ⟨hke,S,P,p,hSc,hPc,hdS,hSe_,hpm,hpI,hpf⟩:=hcr
   subst hke
   have hnpv:p v∉S:=fun h=>dL.mp hdS h (hpm v hvX)
   have hdZ:dIn Hᶜ Z v=k:=by dsimp [dIn];rw [hpf v hvX,kw hnpv,hSc];omega
   by_cases h1:∃ w∈F',∃ u∈X.erase v,∃ s0∈S,Hᶜ.Adj w s0∧Hᶜ.Adj w (p u)
   · obtain ⟨w,hwF',u,hu,s0,hs0,hws,hwp⟩:=h1
     obtain ⟨C',hC'c,hC'l,hvC',_,hCs_,hpn⟩:=cS1 hk hXc hXZ hSc hdS hSe_ hpm hpI hpf
      hvX (fE hu) (eM hu).1 (dL.mp hFX hwF') (dL.mp hFZ hwF') hs0 hws hwp
     have hcF:(C'.toFinset∩F').card≤1:=(kk fun a ha=>by
      obtain ⟨haC,haF⟩:=ks.mp ha
      rcases kd.mp (hCs_ haC) with rfl|hr;exact w0.mpr rfl
      rcases mU.mp hr with hXS|hpu
      · rcases mU.mp hXS with hX|hS <;> [exact absurd hX (dL.mp hFX haF);exact absurd (hSe_▸q3 _ hS) (dL.mp hFZ haF)]
      · exact absurd (w0.mp hpu▸hSe_▸q5 _ (hpm u (fE hu))) (dL.mp hFZ haF)).trans (by simp)
     have hpos:1≤dIn Hᶜ (Z\C'.toFinset) v:=by
      rw [← k5 Hᶜ];exact kf.mpr ⟨p v,mF.mpr ⟨mS.mpr ⟨hSe_▸q5 _ (hpm v hvX),fun hm=>hpn (q8.mp hm)⟩,(fM ((hpf v hvX).symm▸kl (p v) S)).2⟩⟩
     exact ⟨C',hC'c,hC'l,hvC',1,le_rfl,hcF,by dsimp only [Z] at hdZ hpos;omega⟩
   · by_cases h2:∃ w∈F',∀ q∈P,Hᶜ.Adj w q
     · obtain ⟨w,hwF',hwP⟩:=h2
       obtain ⟨s0,hs0⟩:=kf.mp (by omega:0<S.card)
       obtain ⟨C',hC'c,hC'l,hvC',_,hCs_,sl,hsS,hsn⟩:=cS2 hk hXc hXZ hSc hdS hSe_ hpm hpI hpf
        hvX (dL.mp hFX hwF') (dL.mp hFZ hwF') hs0 hwP
       have hcF:(C'.toFinset∩F').card≤1:=(kk fun a ha=>by
        obtain ⟨haC,haF⟩:=ks.mp ha
        rcases kd.mp (hCs_ haC) with hw'|hr
        · rw [hw'];exact w0.mpr rfl
        · rcases mU.mp hr with hXS|hP
          · rcases mU.mp hXS with hX|hS <;> [exact absurd hX (dL.mp hFX haF);exact absurd (hSe_▸q3 _ hS) (dL.mp hFZ haF)]
          · exact absurd (hSe_▸q5 _ hP) (dL.mp hFZ haF)).trans (by simp)
       have hpos:1≤dIn Hᶜ (Z\C'.toFinset) v:=by
        rw [← k5 Hᶜ];exact kf.mpr ⟨sl,mF.mpr ⟨mS.mpr ⟨hSe_▸q3 _ hsS,fun hm=>hsn (q8.mp hm)⟩,(fM ((hpf v hvX).symm▸q2 hsS)).2⟩⟩
       exact ⟨C',hC'c,hC'l,hvC',1,le_rfl,hcF,by dsimp only [Z] at hdZ hpos;omega⟩
     · exfalso;push Not at h1 h2
       have hPeq:P=X.image p:=(eSC (fun a ha=>by obtain ⟨u,hu,rfl⟩:=mI.mp ha;exact hpm u hu)
        (by rw [cIO (fun a ha b hb he=>hpI a ha b hb he),hXc,hPc])).symm
       have hFN:∀ w∈F',Z.filter (Hᶜ.Adj w)=insert (p v) S:=fun w hw=>by
        have hd:=hHcg w (q8.mp (sM hw).1);have hdw:k≤(Z.filter (Hᶜ.Adj w)).card:=by rw [k5 Hᶜ];exact hd
        by_cases hS:∃ s0∈S,Hᶜ.Adj w s0
        · obtain ⟨s0,hs0,hws⟩:=hS
          exact eSC (fun q hq=>by
           obtain ⟨hqZ,hwq⟩:=fM hq;rw [← hSe_] at hqZ
           rcases mU.mp hqZ with hqS|hqP
           · exact q2 hqS
           · obtain ⟨u,huX,rfl⟩:=mI.mp (hPeq▸hqP)
             by_cases huv:u=v
             · exact huv▸kl (p v) S
             · exact absurd hwq (h1 w hw u (mE.mpr ⟨huv,huX⟩) s0 hs0 hws)) (by rw [kw hnpv,hSc];omega)
        · exfalso;push Not at hS;obtain ⟨q0,hq0P,hnq0⟩:=h2 w hw
          have:=kk (show Z.filter (Hᶜ.Adj w)⊆P.erase q0 from fun q hq=>by
           obtain ⟨hqZ,hwq⟩:=fM hq;rw [← hSe_] at hqZ
           rcases mU.mp hqZ with hqS|hqP
           · exact absurd hwq (hS q hqS)
           · exact mE.mpr ⟨fun he=>hnq0 (he▸hwq),hqP⟩)
          rw [cEr hq0P,hPc] at this;omega
       obtain ⟨s0,hs0⟩:=kf.mp (by omega:0<S.card)
       obtain ⟨C',hC'c,hC'l,_,hC'm⟩:=bAC Hᶜ F'.toList (insert (p v) S).toList (km _) (km _)
        (by simp [q4,hFc,kw hnpv,hSc];omega) (by simp [q4,hFc];omega)
        (fun a ha hb=>dL.mp hFZ (tM ha) (hSe_▸(kd.mp (tM hb)).elim (fun h=>h▸q5 _ (hpm v hvX)) (q3 _)))
        (fun a ha b hb=>(fM ((hFN a (tM ha)).symm▸tM hb)).2)
       have hsub:X⊆(univ\C'.toFinset).filter (Hᶜ.Adj s0):=fun u hu =>
        mF.mpr ⟨mS.mpr ⟨mUv u,fun hm=>by
         rcases (hC'm u).mp (q8.mp hm) with hF|hS;exact dL.mp hFX (tM hF) hu
         exact dL.mp hXZ hu (hSe_▸(kd.mp (tM hS)).elim (fun h=>h▸q5 _ (hpm v hvX)) (q3 _))⟩,
         aS (fM ((hpf u hu).symm▸q2 hs0)).2⟩
       exact hnHc (hCM (by omega) C' hC'c (by rw [hC'l,q4,hFc]) ((hC'm s0).mpr (Or.inr (mTL.mpr (q2 hs0))))
        (by rw [← k5 Hᶜ];exact hXc▸kk hsub))
lemma dLM {V:Type*} [Fintype V] [DecidableEq V] {H:sG V} {k l:ℕ}
  (hk:3≤k) (hkl:k≤l) (hN:fCd V=2*k+2*l-1)
  (hnH:¬ y8 H k l) (hnHc:¬ y8 Hᶜ k l)
  (C:List V) (hC:IC H C) (hCl:C.length=2*k) {v:V} (hv:v∈C) :
  dIn Hᶜ univ v≤k+l-1:=by
 let Z:=univ\C.toFinset
 have hCc:C.toFinset.card=2*k:=by rw [uk hC.2.1,hCl]
 have hZc:Z.card=2*l-1:=by have:=ky (ug C.toFinset);rw [uj,hN,hCc] at this;dsimp [Z];omega
 have hHcg:∀ u∈C,l≤dIn Hᶜ Z u:=fun u hu=>by
  have:=dCN H Z (fun h=>(sM h).2 (q8.mpr hu))
  have:dIn H Z u≤l-1:=by by_contra h;exact hnH (hCM (by omega) C hC hCl hu (show l ≤ dIn H Z u by omega))
  omega
 have hpart:dIn Hᶜ C.toFinset v+dIn Hᶜ Z v=dIn Hᶜ univ v:=by
  have h:=dUD Hᶜ (show Disjoint C.toFinset Z from dL.mpr fun a ha hb=>(sM hb).2 ha) v
  rw [uSd (ug C.toFinset)] at h;exact h.symm
 by_contra hgt
 by_cases hC_hi:k≤dIn Hᶜ C.toFinset v
 · obtain ⟨F',hFs,hFc⟩:=kv (show k≤(C.toFinset.filter (Hᶜ.Adj v)).card by rwa [k5 Hᶜ])
   have hvf:v∉F':=fun h=>Hᶜ.loopless.irrefl v (fM (hFs h)).2
   let X:=C.toFinset\F'
   have hXc:X.card=k:=by rw [ky (hFs.trans (ki _ _)),hCc,hFc];omega
   obtain ⟨C',hC'c,hC'l,hvC',m,hm1,hcF,hZr⟩:=eCC hk hkl hN hnH hnHc C hC hCl sdSb hXc (mS.mpr ⟨q8.mpr hv,hvf⟩)
   have hFe:C.toFinset\X=F':=by ext z;simp only [X,mS];exact ⟨fun ⟨h1,h2⟩=>by by_contra h;exact h2 ⟨h1,h⟩,fun h=>⟨(fM (hFs h)).1,fun ⟨_,hn⟩=>hn h⟩⟩
   rw [hFe] at hcF
   have hF'_rem:k-m≤dIn Hᶜ (F'\C'.toFinset) v:=by
    have h1:=ky (iSL:F'∩C'.toFinset⊆F')
    rw [show F'\(F'∩C'.toFinset)=F'\C'.toFinset by ext z;simp only [mS,ks];tauto] at h1
    rw [iCm] at h1
    rw [← k5 Hᶜ];exact (by omega:k-m≤(F'\C'.toFinset).card).trans (kk fun u hu=>mF.mpr ⟨hu,(fM (hFs (sM hu).1)).2⟩)
   have hdFZ:Disjoint (F'\C'.toFinset) (Z\C'.toFinset):=dL.mpr fun u h1 h2=>(sM (sM h2).1).2 (fM (hFs (sM h1).1)).1
   have hLtt:dIn Hᶜ (F'\C'.toFinset) v+dIn Hᶜ (Z\C'.toFinset) v≤dIn Hᶜ (univ\C'.toFinset) v:=by
    rw [← dUD Hᶜ hdFZ v];apply dMn Hᶜ;exact w8 (fun u hu=>mS.mpr ⟨mUv u,(sM hu).2⟩) (fun u hu=>mS.mpr ⟨mUv u,(sM hu).2⟩)
   have hZd:l≤dIn Hᶜ Z v:=hHcg v hv
   exact hnHc (hCM (by omega) C' hC'c hC'l hvC' (show l≤dIn Hᶜ (univ\C'.toFinset) v by dsimp only [Z] at hZd hLtt;omega))
 · have hZh:l+1≤dIn Hᶜ Z v:=by omega
   let nonN:=(C.toFinset.erase v)\(C.toFinset.filter (Hᶜ.Adj v))
   have hNc_:k-1≤nonN.card:=by
    have h1:C.toFinset.filter (Hᶜ.Adj v)⊆C.toFinset.erase v:=fun u hu=>mE.mpr ⟨fun he=>Hᶜ.loopless.irrefl v (he▸(fM hu).2),(fM hu).1⟩
    have:=ky h1;rw [cEr (q8.mpr hv),hCc] at this;have hlt:dIn Hᶜ C.toFinset v≤k-1:=by omega
    have hfeq:(C.toFinset.filter (Hᶜ.Adj v)).card=dIn Hᶜ C.toFinset v:=by dsimp [dIn];congr 1;ext z;simp
    dsimp [nonN];omega
   obtain ⟨X0,h0s,h0c⟩:=kv hNc_
   let X:=insert v X0
   have hv0:v∉X0:=fun h=>(eM (sM (h0s h)).1).1 rfl
   have hXc:X.card=k:=by rw [kw hv0,h0c];omega
   have hXs:X⊆C.toFinset:=iSb (q8.mpr hv) (h0s.trans (sdSb.trans (eSb _ _)))
   have hXZ:Disjoint X Z:=dL.mpr fun a ha hz=>(sM hz).2 (hXs ha)
   obtain ⟨C',hC'c,hC'l,hC'a⟩:=jBF Hᶜ X Z k l hXZ hk hkl hXc hZc (fun a ha=>hHcg a (q8.mp (hXs ha))) v (kl v X0) hZh
   have himg:((univ:Finset (Fin k)).image fun j=>C'[2*j.val]'(by omega))=X:=eSC
    (fun a ha=>by obtain ⟨j,_,rfl⟩:=mI.mp ha;exact (hC'a (2*j.val) (by omega)).1 (by omega))
    (by rw [w6]
        · simp [hXc]
        · intro a b hab;exact Fin.ext (by have:=congrArg Fin.val (nIF (n:=2*k) hC'c.2.1 (a:=⟨2*a.val,by omega⟩) (b:=⟨2*b.val,by omega⟩) (by omega) (by omega) hab);dsimp at this;omega))
   have hvX:v∈X:=kl v X0
   obtain ⟨j,_,hj⟩:=mI.mp (himg.symm▸hvX)
   have hCsb:C.toFinset.filter (Hᶜ.Adj v)⊆(univ\C'.toFinset).filter (Hᶜ.Adj v):=fun u hu =>
    mF.mpr ⟨mS.mpr ⟨mUv u,fun hm=>by
     obtain ⟨t,ht,rfl⟩:=k0 (q8.mp hm)
     by_cases he:t % 2=0
     · rcases kd.mp ((hC'a t ht).1 he) with hv'|hX0
       · exact Hᶜ.loopless.irrefl v (hv'▸(fM hu).2)
       · exact (sM (h0s hX0)).2 hu
     · exact (sM ((hC'a t ht).2 (by omega))).2 (fM hu).1⟩,(fM hu).2⟩
   have hcZ:(C'.toFinset∩Z).card≤k:=by
    let img:=(univ:Finset (Fin k)).image fun t=>C'[2*t.val+1]'(by omega)
    exact (kk (t:=img) fun u hu=>by
     obtain ⟨t,ht,rfl⟩:=k0 (q8.mp (ks.mp hu).1)
     by_cases he:t % 2=0
     · exact absurd ((hC'a t ht).1 he) (fun hX=>dL.mp hXZ hX (ks.mp hu).2)
     · exact mI.mpr ⟨⟨t / 2,by omega⟩,mUv _,by dsimp;congr 1;omega⟩).trans (cIL.trans (by simp))
   have hZr:dIn Hᶜ Z v-k≤dIn Hᶜ (Z\C'.toFinset) v:=by
    have h1:=dDG Hᶜ Z (C'.toFinset∩Z) v
    rw [show Z\(C'.toFinset∩Z)=Z\C'.toFinset by ext z;simp only [mS,ks];tauto] at h1;omega
   have hdCZ:Disjoint (C.toFinset.filter (Hᶜ.Adj v)) (Z\C'.toFinset):=dL.mpr fun u h1 h2=>(sM (sM h2).1).2 (fM h1).1
   have hLtt:dIn Hᶜ C.toFinset v+dIn Hᶜ (Z\C'.toFinset) v≤dIn Hᶜ (univ\C'.toFinset) v:=by
    have h1:dIn Hᶜ (C.toFinset.filter (Hᶜ.Adj v)) v=dIn Hᶜ C.toFinset v:=by
     dsimp [dIn];congr 1;ext u;simp only [mF];tauto
    rw [← h1,← dUD Hᶜ hdCZ v]
    exact dMn Hᶜ (w8 (fun u hu=>mS.mpr ⟨mUv u,(sM (fM (hCsb hu)).1).2⟩) (fun u hu=>mS.mpr ⟨mUv u,(sM hu).2⟩)) v
   exact hnHc (hCM (by omega) C' hC'c hC'l (hj▸gM _) (by omega))
lemma dEM {V:Type*} [Fintype V] [DecidableEq V] {H:sG V} {k l:ℕ}
  (hk:3≤k) (hkl:k≤l) (hN:fCd V=2*k+2*l-1)
  (hnH:¬ y8 H k l) (hnHc:¬ y8 Hᶜ k l)
  (C:List V) (hC:IC H C) (hCl:C.length=2*k) {v:V} (hv:v∈C) :
  dIn H univ v=k+l-1∧dIn Hᶜ univ v=k+l-1:=by
 have h1:=dLM hk hkl hN hnH hnHc C hC hCl hv
 obtain ⟨X0,h0s,h0c⟩:=kv (show k-1≤(C.toFinset.erase v).card by rw [cEr (q8.mpr hv),uk hC.2.1,hCl];omega)
 obtain ⟨C',hC'c,hC'l,hv',_⟩:=eCC hk hkl hN hnH hnHc C hC hCl
  (iSb (q8.mpr hv) (h0s.trans (eSb _ _))) (by rw [kw (fun h=>(eM (h0s h)).1 rfl),h0c];omega) (kl v X0)
 have h2:=dLM hk hkl hN hnHc (by rwa [ux]) C' hC'c hC'l hv'
 rw [ux] at h2
 have hsum:=dCM H univ (mUv v);rw [uj,hN] at hsum;omega
lemma nD2 {V:Type*} {H:sG V} {k:ℕ} (hk:3≤k)
  (C:List V) (hnd:C.Nodup) (hCl:C.length=2*k) {x:V}
  (hn2:∀ (i:ℕ) (hi:i<2*k),¬ (H.Adj x (C[i]'(by omega))∧H.Adj x (C[(i+2) % (2*k)]'(by have:=nLt (i+2) (show 0<2*k by omega);omega)))) :
  dIn H C.toFinset x≤k:=by
 let I:Finset (Fin (2*k)):=univ.filter fun i=>H.Adj x (C[i.val]'(by omega))
 have hIc:I.card=dIn H C.toFinset x:=by
  have himg:I.image (fun i:Fin (2*k)=>C[i.val]'(by omega))=C.toFinset.filter (H.Adj x):=um
   (fun a ha=>by obtain ⟨i,hi,rfl⟩:=mI.mp ha;exact mF.mpr ⟨q8.mpr (gM _),(fM hi).2⟩)
   (fun a ha=>by obtain ⟨hm,hadj⟩:=fM ha;obtain ⟨i,hi,rfl⟩:=k0 (q8.mp hm);exact mI.mpr ⟨⟨i,by omega⟩,mF.mpr ⟨mUv _,hadj⟩,rfl⟩)
  dsimp [dIn];rw [← himg,w6]
  intro a b hab;exact nIF hnd (by omega) (by omega) hab
 let sh2:Fin (2*k)→Fin (2*k):=fun i=>⟨(i.val+2) % (2*k),nLt _ (by omega)⟩
 have hinj:fI sh2:=fun a b hab=>by
  ext;have:=q6 hab;dsimp [sh2] at this
  by_cases ha:a.val+2<2*k <;> by_cases hb:b.val+2<2*k
  · rw [qz ha,qz hb] at this;omega
  · rw [qz ha,uw (by omega),qz (by omega)] at this;omega
  · rw [uw (by omega),qz (by omega),qz hb] at this;omega
  · rw [uw (by omega),qz (by omega),uw (by omega),qz (by omega)] at this;omega
 have hdisj:Disjoint I (I.image sh2):=dL.mpr fun j hj1 hj2=>by obtain ⟨i,hi,rfl⟩:=mI.mp hj2;exact hn2 i.val i.isLt ⟨(fM hi).2,(fM hj1).2⟩
 have:=kk (ug (I∪I.image sh2));rw [k6 hdisj,w6 _ hinj,uj,uf] at this;omega
lemma sCR {V:Type*} {H:sG V} {k:ℕ} (hk:3≤k)
  (C:List V) (hC:IC H C) (hCl:C.length=2*k) (p:ℕ) (hp:p<2*k)
  {x:V} (hxC:x∉C)
  (hprev:H.Adj (C[(p+2*k-1) % (2*k)]'(by have:=nLt (p+2*k-1) (show 0<2*k by omega);omega)) x)
  (hnx:H.Adj x (C[(p+1) % (2*k)]'(by have:=nLt (p+1) (show 0<2*k by omega);omega))) :
  ∃ C':List V,IC H C'∧C'.length=2*k∧x∈C':=by
 let C':=C.set p x
 have hC'l:C'.length=2*k:=by simp [C',hCl]
 have hCn_:C'.Nodup:=nInj.mpr fun a b hab=>by
  simp only [C',List.getElem_set] at hab
  split_ifs at hab with ha hb hb
  · exact Fin.ext (ha.symm.trans hb)
  · exact absurd (hab.symm▸gM _) hxC
  · exact absurd (hab▸gM _) hxC
  · exact nIF hC.2.1 (by omega) (by omega) hab
 refine ⟨C',⟨by omega,hCn_,fun j hj=>by
  simp only [C',hC'l,List.getElem_set] at hj ⊢
  split_ifs with h1 h2 h2
  · exfalso;have:(j+1) % (2*k)≠j:=by
     intro he;by_cases hlt:j+1<2*k
     · rw [qz hlt] at he;omega
     · rw [uw (by omega),qz (by omega)] at he;omega
    exact this (h2.symm.trans h1)
  · subst h1;convert hnx using 2
  · have hjq:j=(p+2*k-1) % (2*k):=by
     by_cases hp0:p=0
     · subst hp0;by_cases hlt:j+1<2*k
       · rw [qz hlt] at h2;omega
       · rw [show j=2*k-1 by omega];rw [show 0+2*k-1=2*k-1 by omega,qz (by omega)]
     · by_cases hlt:j+1<2*k
       · rw [qz hlt] at h2;rw [show p+2*k-1=(p-1)+2*k by omega,kj,qz (by omega)];omega
       · rw [show j+1=2*k by omega,kh] at h2;omega
    subst hjq;convert hprev using 2
  · have:=hC.2.2 j (by omega);convert this using 2;rw [hCl]⟩,hC'l,
  (by have hcp:C'[p]'(by omega)=x:=by dsimp [C'];simp [show p<C.length by omega]
      exact hcp▸gM _)⟩
lemma sH2:OMA.R_ramsey_number_odd_linked_double_stars_R1_H3_R1.H2:=by
 intro k l hk hl G ⟨x,S,hSc,hSa⟩
 by_contra hno;push Not at hno
 have hnoG:¬ y8 G k l:=fun h=>by
  obtain ⟨f,hf1,L,hLc,hL⟩:=hCE h
  obtain ⟨u,hu,h'⟩:=hno.1 f hf1 L hLc;obtain ⟨z,hz,hna⟩:=h' (hL u hu).1;exact hna ((hL u hu).2 z hz)
 have hnGc:¬ y8 Gᶜ k l:=fun h=>by
  obtain ⟨f,hf1,L,hLc,hL⟩:=hCE h
  obtain ⟨u,hu,h'⟩:=hno.2 f hf1 L hLc;obtain ⟨z,hz,hna⟩:=h' (hL u hu).1;exact hna ((hL u hu).2 z hz)
 have hx_hi:k+l≤dIn G univ x∨k+l≤dIn Gᶜ univ x:=by
  rcases hSa with h1|h2
  · left;rw [← k5 G];exact hSc.trans (kk fun u hu=>mF.mpr ⟨mUv u,h1 u hu⟩)
  · right;rw [← k5 Gᶜ];exact hSc.trans (kk fun u hu=>mF.mpr ⟨mUv u,h2 u hu⟩)
 have hN:fCd (Fin (2*k+2*l-1))=2*k+2*l-1:=uf _
 obtain ⟨W0,_,hWc⟩:=kv (show 3*k+1≤(univ:Finset (Fin (2*k+2*l-1))).card by rw [uj,hN];omega)
 have hcx:∃ (H:sG (Fin (2*k+2*l-1))) (C:List (Fin (2*k+2*l-1))),
   (H=G∨H=Gᶜ)∧IC H C∧C.length=2*k:=by
  rcases rEC k (by omega) (G.induce (W0:Set _)) (by simpa using hWc) with ⟨C,hC,hCl⟩|⟨C,hC,hCl⟩
  · exact ⟨G,C.map Subtype.val,Or.inl rfl,⟨by simpa using hC.1,hC.2.1.map Subtype.val_injective,fun i hi=>by simpa using hC.2.2 i (by simpa using hi)⟩,by simp [hCl]⟩
  · exact ⟨Gᶜ,C.map Subtype.val,Or.inr rfl,⟨by simpa using hC.1,hC.2.1.map Subtype.val_injective,fun i hi=>by
     have:=hC.2.2 i (by simpa using hi);simp [lMp,gMp] at this ⊢;exact ⟨this.1,this.2⟩⟩,by simp [hCl]⟩
 obtain ⟨H,C,hHG,hC,hCl⟩:=hcx
 have hnH:¬ y8 H k l:=by rcases hHG with rfl|rfl <;> assumption
 have hnHc:¬ y8 Hᶜ k l:=by rcases hHG with rfl|rfl;exact hnGc;rwa [ux]
 have hxn:∀ (H':sG (Fin (2*k+2*l-1))) (C':List (Fin (2*k+2*l-1))),
   (H'=H∨H'=Hᶜ)→IC H' C'→C'.length=2*k→x∉C':=fun H' C' hH' hC' hC'l hxC'=>by
  have ⟨h1,h2⟩:dIn H' univ x=k+l-1∧dIn H'ᶜ univ x=k+l-1:=by
   rcases hH' with rfl|rfl
   · exact dEM hk hl hN hnH hnHc C' hC' hC'l hxC'
   · exact dEM hk hl hN hnHc (by rwa [ux]) C' hC' hC'l hxC'
  rcases hHG with rfl|rfl <;> rcases hH' with rfl|rfl <;> (try simp only [ux] at h1 h2) <;> omega
 have hxnc:x∉C:=hxn H C (Or.inl rfl) hC hCl
 by_cases h2:∃ (i:ℕ) (hi:i<2*k),H.Adj x (C[i]'(by omega))∧H.Adj x (C[(i+2) % (2*k)]'(by have:=nLt (i+2) (show 0<2*k by omega);omega))
 · obtain ⟨i,hi,ha1,ha2⟩:=h2
   have hprev:((i+1) % (2*k)+2*k-1) % (2*k)=i:=by
    by_cases hlt:i+1<2*k
    · rw [qz hlt,show i+1+2*k-1=i+2*k by omega,kj,qz hi]
    · rw [show i+1=2*k by omega,kh,show 0+2*k-1=2*k-1 by omega,qz (by omega)];omega
   have hnx:((i+1) % (2*k)+1) % (2*k)=(i+2) % (2*k):=by rw [Nat.add_mod,un,← Nat.add_mod]
   obtain ⟨C',hC'c,hC'l,hxC'⟩:=sCR hk C hC hCl ((i+1) % (2*k)) (nLt _ (by omega)) hxnc
    (by convert aS ha1 using 2) (by convert ha2 using 2)
   exact hxn H C' (Or.inl rfl) hC'c hC'l hxC'
 · push Not at h2
   have hH_le:dIn H C.toFinset x≤k:=by convert nD2 hk C hC.2.1 hCl (fun i hi ⟨ha,hb⟩=>h2 i hi ha hb)
   have hCc:C.toFinset.card=2*k:=by rw [uk hC.2.1,hCl]
   have hHcg:k≤dIn Hᶜ C.toFinset x:=by have:=dCN H C.toFinset (fun h=>hxnc (q8.mp h));omega
   let Z:=univ\C.toFinset
   have hZc:Z.card=2*l-1:=by have:=ky (ug C.toFinset);rw [uj,hN,hCc] at this;dsimp [Z];omega
   obtain ⟨X0,h0s,h0c⟩:=kv (show k≤(C.toFinset.filter (Hᶜ.Adj x)).card by rwa [k5 Hᶜ])
   have h0sb:X0⊆C.toFinset:=h0s.trans (ki _ _)
   have h0Z:Disjoint X0 Z:=dL.mpr fun a ha hz=>(sM hz).2 (h0sb ha)
   have hHge:∀ u∈C,l≤dIn Hᶜ Z u:=fun u hu=>by
    have:=dCN H Z (fun h=>(sM h).2 (q8.mpr hu))
    have:dIn H Z u≤l-1:=by by_contra h;exact hnH (hCM (by omega) C hC hCl hu (show l ≤ dIn H Z u by omega))
    omega
   rcases jBD Hᶜ X0 Z k l h0Z (by omega) hl h0c (le_of_eq hZc) (Or.inl hk) (fun a ha=>hHge a (q8.mp (h0sb ha))) with ⟨C',hC'c,hC'l,hC'a⟩|hcut|hcr
   · obtain ⟨C'',hCCc,hCCl,hxC''⟩:=sCR hk C' hC'c hC'l 1 (by omega) (hxn Hᶜ C' (Or.inr rfl) hC'c hC'l)
      (by convert aS (fM (h0s ((hC'a 0 (by omega)).1 rfl))).2 using 2;simp [show (1+2*k-1) % (2*k)=0 by rw [show 1+2*k-1=2*k by omega,kh]])
      (by convert (fM (h0s ((hC'a 2 (by omega)).1 rfl))).2 using 2;exact qz (by omega))
     exact hxn Hᶜ C'' (Or.inr rfl) hCCc hCCl hxC''
   · have hfe:∀ {S:Finset (Fin (2*k+2*l-1))} {a:Fin (2*k+2*l-1)},@Finset.filter _ (Hᶜ.Adj a) (fun _=>Classical.propDecidable _) S=S.filter (Hᶜ.Adj a):=by intros;ext;simp
     obtain ⟨z0,Z1,Z2,X1,X2,hz0Z,hZ1c,hZ2c,hZd_,hz01,hz02,hZeq,h1e,h2e,hdX,hXe,h1N,h2N⟩:=hcut
     simp only [hfe] at h1N h2N
     by_cases hmix:∃ w∈C.toFinset\X0,(Z1.filter (Hᶜ.Adj w)).Nonempty∧(Z2.filter (Hᶜ.Adj w)).Nonempty
     · obtain ⟨w,hw,⟨z1,hz1f⟩,⟨z2,hz2f⟩⟩:=hmix
       have hv1e:=h1e;obtain ⟨v1,hv1⟩:=hv1e
       obtain ⟨C',hC'c,hC'l,_,hz0C',_,hC'1,hCL_,_,_⟩:=cSS hk hl h0c h0Z hz0Z hZ1c hZ2c hZd_ hz01 hz02 hZeq
        h1e h2e hdX hXe (fun a ha=>by convert h1N a ha) (fun a ha=>by convert h2N a ha) hv1 (sM hw).2 (fun h=>(sM h).2 (sM hw).1) (fM hz1f).1 (fM hz2f).1 (fM hz1f).2 (fM hz2f).2
       obtain ⟨C'',hCCc,hCCl,hxC''⟩:=sCR hk C' hC'c hC'l 0 (by omega) (hxn Hᶜ C' (Or.inr rfl) hC'c hC'l)
        (by convert aS (fM (h0s hCL_)).2 using 2;rw [Nat.zero_add,qz (by omega)])
        (by convert (fM (h0s hC'1)).2 using 2;exact qz (by omega))
       exact hxn Hᶜ C'' (Or.inr rfl) hCCc hCCl hxC''
     · push Not at hmix
       let C1:=C.toFinset.filter fun a=>Z.filter (Hᶜ.Adj a)=insert z0 Z1
       let C2:=C.toFinset.filter fun a=>Z.filter (Hᶜ.Adj a)=insert z0 Z2
       have hne:insert z0 Z1≠insert z0 Z2:=fun heq=>by
        obtain ⟨y1,hy1⟩:=kf.mp (by omega:0<Z1.card)
        rcases kd.mp (heq▸q2 hy1) with h0'|hy2 <;> [exact hz01 (h0'▸hy1);exact dL.mp hZd_ hy1 hy2]
       have hCe:C1∪C2=C.toFinset:=um (w8 (ki _ _) (ki _ _)) fun w hwC=>by
        by_cases hwX:w∈X0
        · rcases mU.mp (hXe.symm▸hwX) with h1|h2 <;> [exact q3 _ (mF.mpr ⟨hwC,h1N w h1⟩);exact q5 _ (mF.mpr ⟨hwC,h2N w h2⟩)]
        · have hd:=hHge w (q8.mp hwC);have hdw:l≤(Z.filter (Hᶜ.Adj w)).card:=by rw [k5 Hᶜ];exact hd
          by_cases h1:(Z1.filter (Hᶜ.Adj w)).Nonempty
          · have h2:=hmix w (mS.mpr ⟨hwC,hwX⟩) h1
            exact q3 _ (mF.mpr ⟨hwC,eSC (fun u hu=>by
             obtain ⟨huZ,ha⟩:=fM hu;rw [← hZeq] at huZ
             rcases kd.mp huZ with h0'|h12
             · rw [h0'];exact kl z0 Z1
             · rcases mU.mp h12 with hy1|hy2 <;> [exact q2 hy1;exact absurd (mF.mpr ⟨hy2,ha⟩) (by rw [h2];simp)]) (by rw [kw hz01,hZ1c];omega)⟩)
          · exact q5 _ (mF.mpr ⟨hwC,eSC (fun u hu=>by
             obtain ⟨huZ,ha⟩:=fM hu;rw [← hZeq] at huZ
             rcases kd.mp huZ with h0'|h12
             · rw [h0'];exact kl z0 Z2
             · rcases mU.mp h12 with hy1|hy2 <;> [exact absurd ⟨u,mF.mpr ⟨hy1,ha⟩⟩ h1;exact q2 hy2]) (by rw [kw hz02,hZ2c];omega)⟩)
       exact fSC hk hl hN hnH hnHc C hC hCl
        ⟨z0,Z1,Z2,C1,C2,hz0Z,hZ1c,hZ2c,hZd_,hz01,hz02,hZeq,
         let ⟨a,ha⟩:=h1e;⟨a,mF.mpr ⟨h0sb (hXe▸q3 _ ha),h1N a ha⟩⟩,
         let ⟨a,ha⟩:=h2e;⟨a,mF.mpr ⟨h0sb (hXe▸q5 _ ha),h2N a ha⟩⟩,
         dL.mpr fun a h1 h2=>hne ((fM h1).2.symm.trans (fM h2).2),hCe,fun a ha=>by convert (fM ha).2,fun a ha=>by convert (fM ha).2⟩
   · have hfe:∀ {S:Finset (Fin (2*k+2*l-1))} {a:Fin (2*k+2*l-1)},@Finset.filter _ (Hᶜ.Adj a) (fun _=>Classical.propDecidable _) S=S.filter (Hᶜ.Adj a):=by intros;ext;simp
     obtain ⟨hke,S',P,p,hS'c,hPc,hdS,hSe_,hpm,hpI,hpf⟩:=hcr
     simp only [hfe] at hpf;subst hke
     have hxZ:x∈Z:=mS.mpr ⟨mUv x,fun hm=>hxnc (q8.mp hm)⟩
     have hxS':x∈S':=by
      rcases mU.mp (hSe_.symm▸hxZ) with h|hxP;exact h
      exfalso;obtain ⟨a1,ha1⟩:=kf.mp (by omega:0<X0.card)
      obtain ⟨a2,ha2e⟩:=kf.mp (by rw [cEr ha1];omega:0<(X0.erase a1).card)
      have ha2:=fE ha2e
      have h1:x=p a1:=by
       rcases kd.mp ((hpf a1 ha1)▸mF.mpr ⟨hxZ,aS (fM (h0s ha1)).2⟩) with he|hS <;> [exact he;exact absurd (dL.mp hdS hS hxP) id]
      have h2:x=p a2:=by
       rcases kd.mp ((hpf a2 ha2)▸mF.mpr ⟨hxZ,aS (fM (h0s ha2)).2⟩) with he|hS <;> [exact he;exact absurd (dL.mp hdS hS hxP) id]
      exact (eM ha2e).1 (hpI a2 ha2 a1 ha1 (h2.symm.trans h1))
     obtain ⟨w,hwCX⟩:=kf.mp (by rw [ky h0sb,hCc,h0c];omega:0<(C.toFinset\X0).card)
     obtain ⟨v,hvX⟩:=kf.mp (by omega:0<X0.card)
     by_cases hP:∀ q∈P,Hᶜ.Adj w q
     · obtain ⟨C',hC'c,hC'l,_,hxC',_,_⟩:=cS2 hk h0c h0Z hS'c hdS hSe_ hpm hpI (fun a ha=>by convert hpf a ha)
        hvX (sM hwCX).2 (fun h=>(sM h).2 (sM hwCX).1) hxS' hP
       exact hxn Hᶜ C' (Or.inr rfl) hC'c hC'l hxC'
     · push Not at hP;obtain ⟨q0,hq0P,hnq0⟩:=hP
       have hdw:=hHge w (q8.mp (sM hwCX).1);have hdw':k≤(Z.filter (Hᶜ.Adj w)).card:=by rw [k5 Hᶜ];exact hdw
       have heS:∃ s0∈S',Hᶜ.Adj w s0:=by
        by_contra hnS;push Not at hnS
        have:=kk (show Z.filter (Hᶜ.Adj w)⊆P.erase q0 from fun q hq=>by
         obtain ⟨hqZ,hwq⟩:=fM hq;rw [← hSe_] at hqZ
         rcases mU.mp hqZ with hS|hqP;exact absurd hwq (hnS q hS)
         exact mE.mpr ⟨fun he=>hnq0 (he▸hwq),hqP⟩)
        rw [cEr hq0P,hPc] at this;omega
       have heP:∃ q1∈P,Hᶜ.Adj w q1:=by
        by_contra hnP;push Not at hnP
        have:=kk (show Z.filter (Hᶜ.Adj w)⊆S' from fun q hq=>by
         obtain ⟨hqZ,hwq⟩:=fM hq;rw [← hSe_] at hqZ
         exact (mU.mp hqZ).resolve_right (fun hqP=>hnP q hqP hwq))
        omega
       obtain ⟨s0,hs0,hws⟩:=heS;obtain ⟨q1,hq1P,hwq1⟩:=heP
       have hPeq:P=X0.image p:=(eSC (fun a ha=>by obtain ⟨u,hu,rfl⟩:=mI.mp ha;exact hpm u hu)
        (by rw [cIO (fun a ha b hb he=>hpI a ha b hb he),h0c,hPc])).symm
       obtain ⟨u,huX,rfl⟩:=mI.mp (hPeq▸hq1P)
       obtain ⟨v',hv'e⟩:=kf.mp (by rw [cEr huX];omega:0<(X0.erase u).card)
       obtain ⟨C',hC'c,hC'l,_,hSall,_,_⟩:=cS1 hk h0c h0Z hS'c hdS hSe_ hpm hpI (fun a ha=>by convert hpf a ha)
        (fE hv'e) huX (eM hv'e).1.symm (sM hwCX).2 (fun h=>(sM h).2 (sM hwCX).1) hs0 hws hwq1
       exact hxn Hᶜ C' (Or.inr rfl) hC'c hC'l (hSall x hxS')
end OMA.P_ramsey_number_odd_linked_double_stars_R1_H3_R1_H2
theorem OMA.solution:OMA.R_ramsey_number_odd_linked_double_stars_R1_H3_R1.H2:=
 OMA.P_ramsey_number_odd_linked_double_stars_R1_H3_R1_H2.sH2
