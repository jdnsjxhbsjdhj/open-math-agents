import OMAReductions.R_ramsey_number_odd_linked_double_stars_R1
import Mathlib
namespace OMA.P_ramsey_number_odd_linked_double_stars_R1_H1
open OMA.S_ramsey_number_odd_linked_double_stars SimpleGraph
open scoped Classical
open Finset (univ biUnion_subset eq_univ_of_card sum_comm card_filter sum_insert filter_union)
open Finset renaming mem_of_mem_erase→ fE,mem_toList→ mTL,mem_filter→ mF,mem_sdiff→ mS,mem_erase→ mE,mem_image→ mI,mem_union_left→ mUL,mem_union_right→ mUR,mem_union→ mU,mem_inter→ mIn,mem_insert_self→ mIS,mem_insert_of_mem→ mIO,mem_insert→ mIs,mem_singleton→ mSg,mem_univ→ mUv,card_image_of_injective→ cII,card_sdiff_of_subset→ cSd,card_erase_of_mem→ cEr,card_union_of_disjoint→ cUD,card_insert_of_notMem→ cIn,card_le_card→ cLE,card_union_le→ cUL,card_pos→ cPs,one_lt_card→ oLC,le_card_sdiff→ lSd,exists_subset_card_eq→ exS,disjoint_left→ dL,filter_subset→ fSb,subset_univ→ sUv,nodup_toList→ nTL,inter_subset_left→ iSL,inter_subset_right→ iSR,eq_of_subset_of_card_le→ eSC,card_univ→ cUv,length_toList→ lTL,mem_biUnion→ mBU,card_biUnion→ cBU,filter_subset_filter→ fSF,card_image_le→ cIL,card_union_add_card_inter→ cUAI,card_le_univ→ cLU,card_singleton→ cSg,disjoint_singleton_right→ dSR,notMem_erase→ nME,union_subset→ uSb,erase_subset→ eSb,union_sdiff_of_subset→ uSd,add_sum_erase→ aSE,sum_le_sum→ sLS,sum_congr→ sCg,mem_Icc→ mIc,sdiff_subset→ sdSb,empty_subset→ emSb,sum_const→ smCn,subset_union_right→ sbUR,sum_le_sum_of_subset→ smLS,mem_product→ mPrd,card_eq_zero→ cEZ,notMem_empty→ nMEm,erase_eq_of_notMem→ eENM,insert_subset→ iSb,card_insert_le→ cILe,Subset.antisymm→ sbAs,singleton_subset_iff→ sgSb
open List (mem_flatMap getLast_singleton idxOf_lt_length_iff getElem_idxOf length_eq_one_iff)
open List renaming mem_of_mem_take→ mOT,mem_of_mem_drop→ mOD,mem_toFinset→ mTF,getElem_append_left→ gAL,getElem_append_right→ gAR,getElem_cons_succ→ gCS,getElem_cons_zero→ gCZ,getElem_reverse→ gRv,getElem_take→ gTk,getElem_drop→ gDr,getElem_ofFn→ gFn,getElem_mem→ gM,getElem_of_mem→ gOM,nodup_iff_injective_getElem→ nInj,toFinset_card_of_nodup→ tFC,length_append→ lAp,length_drop→ lDr,length_take→ lTk,length_reverse→ lRv,length_ofFn→ lFn,getLast_eq_getElem→ gLE,head_eq_getElem→ hGE,mem_append→ mAp,mem_reverse→ mRv,mem_ofFn→ mFn,length_pos_of_ne_nil→ lPN,nodup_append→ nAp,nodup_cons→ nCs,nodup_singleton→ nSg,take_append_drop→ tAD,eq_nil_of_length_eq_zero→ eNL,length_cons→ lCs,flatMap_cons→ fMC,length_map→ lMp,getElem_map→ gMp,mem_cons→ mCs,length_nil→ lNl,mem_of_mem_tail→ mOTl,exists_cons_of_ne_nil→ eCN,drop_sublist→ dSb,take_sublist→ tSb,nodup_reverse→ nRv,nodup_ofFn→ nOF,not_mem_nil→ nMN,getLast_append_of_ne_nil→ gLA,head_append_of_ne_nil→ hAp,mem_singleton→ mLSg,nodup_nil→ nNL
open Fintype renaming card_fin→ cFin,card→ fCd
open SimpleGraph renaming compl_adj→ cpAd
open Nat renaming min_eq_left→ mEqL,add_le_add_right→ aLAR,mul_le_mul_right→ mLMR,sub_le_sub_right→ sLSR,add_zero→ aZr,mod_mod→ mMd,mod_mod_of_dvd→ mMD
abbrev fM {α} {s:Finset α} {p:α→ Prop} {dp:DecidablePred p} {a} (h:a∈@Finset.filter α p dp s):=mF.mp h
abbrev sM {α} [DecidableEq α] {s t:Finset α} {a} (h:a∈s\t):=mS.mp h
abbrev eM {α} [DecidableEq α] {s:Finset α} {a b} (h:a∈s.erase b):=mE.mp h
abbrev tM {α} [DecidableEq α] {s:Finset α} {a} (h:a∈s.toList):=mTL.mp h
abbrev tP {α} [DecidableEq α] {l:List α} {a} (h:a∈l):=mTF.mpr h
abbrev nI {α} {l:List α} (h:l.Nodup):=nInj.mp h
abbrev cFV {n} {a b : Fin n} (h : a=b):=congrArg Fin.val h
abbrev nML:=@Nat.mod_eq_of_lt
abbrev nAR:=@Nat.add_mod_right
abbrev nDM:=@Nat.div_add_mod
abbrev nAM:=@Nat.add_mul_mod_self_left
abbrev nMS:=@Nat.mod_self
abbrev nLt:=@Nat.mod_lt
abbrev nSM:=@Nat.mod_eq_sub_mod
abbrev nMM:=@Nat.mod_add_mod
abbrev nAdM:=@Nat.add_mod
abbrev nMdM:=@mMd
abbrev aS {V} {G:SimpleGraph V} {u v:V} (h:G.Adj u v):=h.symm
abbrev sG (V:Type*):=SimpleGraph V
abbrev oL:=oddLinkedDoubleStar
abbrev fI {α β:Sort*} (f:α→β):=Function.Injective f
abbrev oSI {α:Type*} {a b:α} (h:some a=some b):=Option.some.inj h
def IP {V:Type*} (G:sG V) (l:List V):Prop:=
 l.Nodup∧∀ (i:ℕ) (hi:i+1< l.length),G.Adj l[i] l[i+1]
def IC {V:Type*} (G:sG V) (l:List V):Prop:=
 3≤ l.length∧l.Nodup∧∀ (i:ℕ) (hi:i< l.length),G.Adj l[i] (l[(i+1)%l.length]'(nLt _ (by omega)))
lemma iPNl {V:Type*} {G:sG V}:IP G []:=
 ⟨nNL,fun _ h=>by simp at h⟩
lemma iPS {V:Type*} {G:sG V} (x:V):IP G [x]:=
 ⟨nSg x,fun _ h=>by simp at h⟩
lemma iPCT {V:Type*} {G:sG V} {l:List V}
  (hc:IC G l) {k:ℕ} (hk:k≤ l.length):IP G (l.take k):=by
 refine ⟨hc.2.1.sublist (tSb k l),fun i hi=>?_⟩
 have d:(l.take k).length=k:=by simp [lTk,mEqL hk]
 have e:i+1< l.length:=by omega
 have f:=hc.2.2 i (by omega)
 simp [nML e] at f;simpa [gTk] using f
lemma iPR {V:Type*} {G:sG V} {l:List V}
  (hp:IP G l):IP G l.reverse:=by
 refine ⟨nRv.mpr hp.1,fun i hi=>?_⟩
 rw [lRv] at hi;rw [gRv,gRv];have hlt:l.length-1-(i+1)+1< l.length:=by omega
 have h:=hp.2 (l.length-1-(i+1)) hlt
 have d:l[l.length-1-(i+1)+1]'hlt=l[l.length-1-i]:=by congr 1;omega
 rw [d] at h;exact aS h
lemma iPDr {V:Type*} {G:sG V} {l:List V}
  (hp:IP G l) (k:ℕ):IP G (l.drop k):=by
 refine ⟨hp.1.sublist (dSb k l),fun i hi=>?_⟩
 rw [lDr] at hi;rw [gDr,gDr];simpa [Nat.add_assoc] using hp.2 (k+i) (by omega)
lemma iPTk {V:Type*} {G:sG V} {l:List V}
  (hp:IP G l) (k:ℕ):IP G (l.take k):=by
 refine ⟨hp.1.sublist (tSb k l),fun i hi=>?_⟩
 rw [lTk] at hi;rw [gTk,gTk];exact hp.2 i (by omega)
lemma iPA {V:Type*} {G:sG V} {l₁ l₂:List V}
  (h₁:IP G l₁) (h₂:IP G l₂)
  (d:∀ x∈l₁,x∉l₂)
  (e:∀ (hne₁:l₁≠[]) (hne₂:l₂≠[]),G.Adj (l₁.getLast hne₁) (l₂.head hne₂)):
  IP G (l₁++l₂):=by
 refine ⟨nAp.mpr ⟨h₁.1,h₂.1,fun a ha b hb he=>d a ha (he▸hb)⟩,fun i hi=>?_⟩
 rw [lAp] at hi;by_cases hlt:i+1< l₁.length
 · rw [gAL (by omega),gAL hlt]
   exact h₁.2 i hlt
 · by_cases heq:i+1=l₁.length
   · have hi_lt:i< l₁.length:=by omega
     have hne₁:l₁≠[]:=by intro h;simp [h] at hi_lt
     have hne₂:l₂≠[]:=by intro h;simp [h] at hi;omega
     rw [gAL hi_lt,gAR (by omega)]
     have f:l₁[i]'hi_lt=l₁.getLast hne₁:=by rw [gLE];congr 1;omega
     have g:l₂[i+1-l₁.length]=l₂.head hne₂:=by rw [hGE];congr 1;omega
     rw [f,g];exact e hne₁ hne₂
   · rw [gAR (by omega),gAR (by omega)]
     simpa [show i+1-l₁.length=i-l₁.length+1 by omega] using h₂.2 (i-l₁.length) (by omega)
lemma iPC {V:Type*} {G:sG V} {x:V} {l:List V}
  (hp:IP G l) (d:x∉l)
  (e:∀ (f:l≠[]),G.Adj x (l.head f)):IP G (x::l):=by
 simpa using iPA (iPS x) hp
  (fun a ha=>by simp at ha;subst ha;exact d)
  (fun _ f=>by simpa using e f)
lemma iPN {V:Type*} {G:sG V} {l:List V} {x:V}
  (hp:IP G l) (d:x∉l)
  (e:∀ (f:l≠[]),G.Adj (l.getLast f) x):IP G (l++[x]):=
 iPA hp (iPS x)
  (fun a ha hb=>by simp at hb;subst hb;exact d ha)
  (fun f _=>by simpa using e f)
lemma iPF {V:Type*} {G:sG V} {k:ℕ} (f:Fin k→V)
  (hinj:fI f)
  (hadj:∀ (i:ℕ) (hi:i+1< k),G.Adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩)):
  IP G (List.ofFn f):=
 ⟨nOF.mpr hinj,fun i hi=>by
  simp [lFn] at hi;simp [gFn];exact hadj i hi⟩
lemma iCF {V:Type*} {G:sG V} {k:ℕ} (hk:3≤ k) (f:Fin k→V)
  (hinj:fI f)
  (hadj:∀ (i:ℕ) (hi:i< k),G.Adj (f ⟨i,hi⟩) (f ⟨(i+1)%k,nLt _ (by omega)⟩)):
  IC G (List.ofFn f):=
 ⟨by simp [hk],nOF.mpr hinj,fun i hi=>by
  simp [lFn] at hi;simp [lFn,gFn];exact hadj i hi⟩
lemma iCP {V:Type*} {G:sG V} {l:List V}
  (hp:IP G l) (d:3≤ l.length)
  (e:G.Adj (l[l.length-1]) (l[0])):IC G l:=by
 refine ⟨d,hp.1,fun i hi=>?_⟩
 by_cases hlt:i+1< l.length
 · simpa [nML hlt] using hp.2 i hlt
 · have f:i=l.length-1:=by omega
   have g:(i+1)%l.length=0:=by rw [show i+1=l.length by omega,nMS]
   rw [show l[i]=l[l.length-1] by congr 1,
     show l[(i+1)%l.length]'(nLt _ (by omega))=l[0] by congr 1]
   exact e
lemma iCGR {V:Type*} {l:List V} (r i:ℕ)
  (d:0< l.length) (hi:i< l.length):
  (l.drop (r%l.length)++l.take (r%l.length))[i]'(by
   simp [lAp,lDr,lTk];omega)=
  l[(r+i)%l.length]'(nLt _ d):=by
 set k:=r%l.length
 have e:k< l.length:=nLt r d
 have f:∀ h:¬ k+i< l.length,(k+i)%l.length=k+i-l.length:=fun h=>by
  rw [nSM (by omega),nML (by omega)]
 have g:(r+i)%l.length=(k+i)%l.length:=by simp [k,nAdM]
 have j:l[(r+i)%l.length]'(nLt _ d)=l[(k+i)%l.length]'(nLt _ d):=by congr 1
 rw [j];by_cases h:k+i< l.length
 · have h1:l[(k+i)%l.length]'(nLt _ d)=l[k+i]'h:=by congr 1;exact nML h
   rw [h1,gAL (by simp [lDr];omega),gDr]
 · have m:=f h
   have h1:l[(k+i)%l.length]'(nLt _ d)=l[k+i-l.length]:=by congr 1
   rw [h1,gAR (by simp [lDr];omega),gTk];congr 1;simp [lDr];omega
lemma iCR {V:Type*} {G:sG V} {l:List V}
  (hc:IC G l) (r:ℕ):IC G (l.drop (r%l.length)++l.take (r%l.length)):=by
 set k:=r%l.length
 have d:0< l.length:=by have:=hc.1;omega
 have e:(l.drop k++l.take k).length=l.length:=by simp [lAp,lDr,lTk];omega
 refine ⟨by rw [e];exact hc.1,?_,fun i hi=>?_⟩
 · have f:(l.take k++l.drop k).Nodup:=by simpa [tAD] using hc.2.1
   rw [nAp] at f ⊢;exact ⟨f.2.1,f.1,fun a ha b hb=>(f.2.2 b hb a ha).symm⟩
 · have g:i< l.length:=by omega
   have h1:=iCGR (l:=l) r i d g
   have h2:(l.drop k++l.take k)[(i+1)%(l.drop k++l.take k).length]'(nLt _ (by omega))=
     l[(r+(i+1)%l.length)%l.length]'(nLt _ d):=by
    have j:(i+1)%(l.drop k++l.take k).length=(i+1)%l.length:=by rw [e]
    have ha:(l.drop k++l.take k)[(i+1)%(l.drop k++l.take k).length]'(nLt _ (by omega))=
      (l.drop k++l.take k)[(i+1)%l.length]'(by rw [e];exact nLt _ d):=by congr 1
    rw [ha];exact iCGR (l:=l) r ((i+1)%l.length) d (nLt _ d)
   rw [h1,h2];have m:(r+(i+1)%l.length)%l.length=((r+i)%l.length+1)%l.length:=by
    rw [Nat.add_mod_mod,nMM,Nat.add_assoc]
   rw [show l[(r+(i+1)%l.length)%l.length]'(nLt _ d)=l[((r+i)%l.length+1)%l.length]'(nLt _ d) by congr 1]
   exact hc.2.2 ((r+i)%l.length) (nLt _ d)
lemma iCMR {V:Type*} {l:List V} (r:ℕ) (x:V):
  x∈l.drop (r%l.length)++l.take (r%l.length)↔x∈l:=by
 rw [mAp,or_comm,← mAp,tAD]
lemma iCRv {V:Type*} {G:sG V} {l:List V}
  (hc:IC G l):IC G l.reverse:=by
 have d:0< l.length:=by have:=hc.1;omega
 refine ⟨by simpa using hc.1,nRv.mpr hc.2.1,fun i hi=>?_⟩
 rw [lRv] at hi;rw [gRv,gRv];by_cases hlast:i+1< l.length
 · have e:(i+1)%l.reverse.length=i+1:=by rw [lRv];exact nML hlast
   have h:=hc.2.2 (l.length-2-i) (by omega)
   rw [show l[l.length-1-i]=l[l.length-2-i+1] by congr 1;omega,
     show l[l.length-1-(i+1)%l.reverse.length]=l[l.length-2-i] by congr 1;rw [e];omega]
   have h2:l[(l.length-2-i+1)%l.length]'(nLt _ d)=l[l.length-2-i+1]:=by congr 1;exact nML (by omega)
   rw [h2] at h;exact aS h
 · have f:i=l.length-1:=by omega
   have g:(i+1)%l.reverse.length=0:=by rw [lRv,show i+1=l.length by omega,nMS]
   have h:=hc.2.2 (l.length-1) (by omega)
   have h2:l[(l.length-1+1)%l.length]'(nLt _ d)=l[0]:=by congr 1;rw [show l.length-1+1=l.length by omega,nMS]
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
 let Cr:=C.drop (a%C.length)++C.take (a%C.length);have m:IC G Cr:=iCR hC a
 have o:Cr.length=C.length:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
 let q:=Cr.take (d+1);have r:q.length=d+1:=by simp [q,lTk];omega
 have u:∀ i (hi:i< d+1),q[i]=C[(a+i)%C.length]'(nLt _ j):=fun i hi=>by
  dsimp [q,Cr];rw [gTk,iCGR _ _ j (by omega)]
 have h0:q[0]=C[a]'ha:=by simpa [nML ha] using u 0 (by omega)
 have hl:q[d]=C[b]'hb:=by
  rw [u d (by omega)];congr 1
  by_cases hle:a≤ b
  · have:d=b-a:=by dsimp [d];rw [show b+C.length-a=(b-a)+C.length by omega,nAR,nML (by omega)]
    rw [this,show a+(b-a)=b by omega,nML hb]
  · have:d=b+C.length-a:=by dsimp [d];exact nML (by omega)
    rw [this,show a+(b+C.length-a)=b+C.length by omega,nAR,nML hb]
 have v:IP G (q++M):=iPA (iPCT m (by omega)) hM
  (fun z hz1 hz2=>g z hz2 ((iCMR a z).mp (mOT hz1)))
  (fun _ _=>by rw [gLE];simp [r,hl];exact h1)
 have w:(q++M).length=d+1+M.length:=by simp [r]
 have x:3≤(q++M).length:=by
  have:=lPN e
  have:1≤ d:=by
   by_contra hc;have y:d=0:=by omega
   by_cases hle:a≤ b
   · have:d=b-a:=by dsimp [d];rw [show b+C.length-a=(b-a)+C.length by omega,nAR,nML (by omega)]
     omega
   · have:d=b+C.length-a:=by dsimp [d];exact nML (by omega)
     omega
  omega
 refine ⟨q++M,iCP v x (by
  have:=lPN e
  rw [show (q++M)[(q++M).length-1]=M.getLast e by
     rw [gLE,gAR (by rw [r,w];omega)];congr 1;rw [r,w];omega,
    gAL (by omega),h0];exact h2),w⟩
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
 let za:=(C.drop (a+1)).take (b-a);have zb:y.length=L-(b-a):=by simp [y,lTk,lDr];omega
 have zc:za.length=b-a:=by simp [za,lTk,lDr];omega
 have zd:∀ z,z∈y∨z∈za→ z∈C:=fun z hz=>by
  simp [y,za,mAp,mRv] at hz;rcases hz with (h|h)|h<;>[exact mOT h;exact mOD h;exact mOD (mOT h)]
 have ze:IP G y:=iPA
  (iPR (iPTk (by simpa using iPCT hC le_rfl) _))
  (iPR (iPDr (by simpa using iPCT hC le_rfl) _))
  (fun z h1 h2=>by
   obtain ⟨i,hi,rfl⟩:=gOM (mRv.mp h1)
   obtain ⟨j,hj,he⟩:=gOM (mRv.mp h2)
   simp [lTk] at hi;simp [lDr] at hj;rw [gTk,gDr] at he;have:=cFV (w (a₁:=⟨b+1+j,by omega⟩) (a₂:=⟨i,by omega⟩) he);dsimp at this;omega)
  (fun h1 h2=>by
   have zf:(C.take (a+1)).reverse.getLast h1=C[0]:=by
    rw [gLE,gRv];simp [lTk,gTk]
   have zg:(C.drop (b+1)).reverse.head h2=C[L-1]:=by
    have zh:b+1<L:=by by_contra hc;simp [List.drop_eq_nil_of_le (by omega:C.length≤ b+1)] at h2
    rw [hGE,gRv];simp [lDr,gDr];congr 1;omega
   rw [zf,zg];have:=hC.2.2 (L-1) (by omega)
   have zi:C[(L-1+1)%C.length]'(nLt _ v)=C[0]:=by
    congr 1;change (L-1+1)%L=0;rw [show L-1+1=L by omega,nMS]
   rw [zi] at this;exact aS this)
 have zj:IP G za:=iPTk (iPDr (by simpa using iPCT hC le_rfl) _) _
 have zk:∀ z∈y,z∉za:=fun z h1 h2=>by
  obtain ⟨j,hj,rfl⟩:=gOM h2;simp [za,lTk,lDr] at hj;rw [gTk,gDr] at *
  simp [y,mAp,mRv] at h1;rcases h1 with h'|h'
  · obtain ⟨i,hi,he⟩:=gOM h';simp [lTk] at hi;rw [gTk] at he
    have:=cFV (w (a₁:=⟨i,by omega⟩) (a₂:=⟨a+1+j,by omega⟩) he);dsimp at this;omega
  · obtain ⟨i,hi,he⟩:=gOM h';simp [lDr] at hi;rw [gDr] at he
    have:=cFV (w (a₁:=⟨b+1+i,by omega⟩) (a₂:=⟨a+1+j,by omega⟩) he);dsimp at this;omega
 have zl:y[0]=C[a]:=by
  dsimp [y];rw [gAL (by simp [lTk];omega),gRv];simp [lTk,gTk];congr 1;omega
 have zm:y[y.length-1]=C[(b+1)%L]'(nLt _ v):=by
  by_cases zh:b+1=L
  · have zn:(C.drop (b+1)).reverse=[]:=by simp [List.drop_eq_nil_of_le (by omega:L≤ b+1)]
    dsimp [y];rw [gAL (by simp [lTk,zn];omega),gRv]
    simp [lTk,gTk,zh];congr 1;omega
  · dsimp [y];rw [gAR (by simp [lTk,lDr];omega),gRv]
    simp [lTk,lDr,gDr,nML (by omega:b+1<L)];congr 1;omega
 have zo:za[0]=C[a+1]:=by simp [za,gTk,gDr]
 have zp:za[za.length-1]=C[b]:=by
  simp [za,gTk,gDr];congr 1;omega
 have zq:IP G (M++za):=iPA hM zj
  (fun z h1 h2=>f z h1 (zd z (Or.inr h2)))
  (fun r _=>by rw [hGE,zo];exact u r)
 have zr:IP G (y++(M++za)):=iPA ze zq
  (fun z h1 h2=>(mAp.mp h2).elim (fun hm=>f z hm (zd z (Or.inl h1))) (zk z h1))
  (fun _ _=>by
   rw [gLE,zm];by_cases hMnil:M=[]
   · subst hMnil;simp [List.nil_append];rw [hGE,zo];exact m rfl
   · rw [hAp hMnil];exact q hMnil)
 let C':=x::(y++(M++za));have zs:IP G C':=iPC zr
  (fun h=>by
   simp [mAp] at h;rcases h with h1|h2|h3
   · exact d (zd x (Or.inl h1))
   · exact e h2
   · exact d (zd x (Or.inr h3)))
  (fun _=>by rw [hGE,gAL (by omega),zl];exact g)
 have zt:C'.length=L+1+M.length:=by simp [C',zb,zc];omega
 refine ⟨C',iCP zs (by omega) (by
  have zu:C'[C'.length-1]=C[b]:=by
   have h1:C'[C'.length-1]=C'[(y++(M++za)).length-1+1]'(by simp [C',zb,zc];omega):=by congr 1;simp [C',zb,zc];omega
   rw [h1];dsimp [C'];rw [gAR (by simp [zb,zc];omega),gAR (by simp [zc];omega)]
   convert zp using 2;simp only [zb,zc,lAp];omega
  rw [zu];exact aS k),zt⟩
lemma iCB {V:Type*} {G:sG V}
  {A B:Finset V} {k:ℕ} (hk:2≤ k) (hA:k≤A.card) (hB:k≤B.card)
  (d:Disjoint A B) (hadj:∀ a∈A,∀ b∈B,G.Adj a b):
  ∃ l:List V,IC G l∧l.length=2*k∧(∀ x∈l,x∈A∨x∈B)∧
   (∀ (j:ℕ) (hj:2*j< l.length),l[2*j]'hj∈A):=by
 obtain ⟨A',hA'sub,hA'card⟩:=exS hA
 obtain ⟨B',hB'sub,hB'card⟩:=exS hB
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
 have q:=nI (show aL.Nodup from nTL A');have r:=nI (show bL.Nodup from nTL B');have u:fI f:=fun i j hij=>by
  ext;dsimp [f] at hij
  by_cases h1:i.val%2=0<;>by_cases h2:j.val%2=0
  · simp [h1,h2] at hij
    have:=cFV (q (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij)
    dsimp at this;omega
  · simp [h1,h2] at hij
    exact absurd (hij▸o _ (by omega)) (dL.mp d (m _ (by omega)))
  · simp [h1,h2] at hij
    exact absurd (hij.symm▸o _ (by omega)) (dL.mp d (m _ (by omega)))
  · simp [h1,h2] at hij
    have:=cFV (r (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij)
    dsimp at this;omega
 have v:IC G (List.ofFn f):=iCF (by omega) f u fun i hi=>by
  dsimp [f];by_cases hp:i%2=0
  · have w:(i+1)%(2*k)=i+1:=nML (by omega)
    simp [hp,w,show (i+1)%2≠0 by omega,
     show (i+1) / 2=i / 2 by omega]
    exact hadj _ (m _ (by omega)) _ (o _ (by omega))
  · have y:((i+1)%(2*k))%2=0:=by
     by_cases hl:i+1=2*k
     · rw [hl,nMS]
     · rw [nML (by omega:i+1<2*k)];omega
    have z:(i+1)%(2*k)<2*k:=nLt _ (by omega)
    simp [hp,y];exact aS (hadj _ (m _ (by omega)) _ (o _ (by omega)))
 exact ⟨List.ofFn f,v,by simp,fun x hx=>by
  obtain ⟨i,rfl⟩:=mFn.mp hx;dsimp [f]
  split_ifs<;>[exact Or.inl (m _ (by omega));exact Or.inr (o _ (by omega))],
  fun j hj=>by simp [lFn] at hj;simp [gFn,f,show (2*j)%2=0 by omega];exact m j (by omega)⟩
lemma bCp {n m p:ℕ} {V:Type} {G:sG V}
  (P:List V) (hP:IP G P) (d:P.length=2*p+1)
  (L M:Finset V) (hL:n≤L.card) (hM:m≤M.card)
  (e:∀ x∈L,x∉P) (f:∀ x∈M,x∉P) (g:Disjoint L M)
  (k:∀ x∈L,G.Adj (P[0]) x)
  (o:∀ x∈M,G.Adj (P[2*p]) x):
  oL n m p ⊑ G:=by
 obtain ⟨L',hL'sub,hL'card⟩:=exS hL
 obtain ⟨M',hM'sub,hM'card⟩:=exS hM
 let lL:=L'.toList
 let mL:=M'.toList
 have q:lL.length=n:=by simp [lL,hL'card]
 have r:mL.length=m:=by simp [mL,hM'card]
 let φ:(Fin (2*p+1) ⊕ (Fin n ⊕ Fin m))→V
  | .inl i=>P[i.val]
  | .inr (.inl x)=>lL[x.val]
  | .inr (.inr y)=>mL[y.val]
 have w:=nI hP.1;have za:=nI (show lL.Nodup from nTL L');have zb:=nI (show mL.Nodup from nTL M');have hφ_inj:fI φ:=by
  intro a b hab
  cases a with
  | inl i=>
   cases b with
   | inl j=>
    dsimp [φ] at hab;have:=cFV (w (a₁:=⟨i.val,by omega⟩) (a₂:=⟨j.val,by omega⟩) hab)
    exact congrArg Sum.inl (Fin.ext this)
   | inr b'=>
    cases b' with
    | inl x=>dsimp [φ] at hab;exact absurd (hab▸gM _) (e _ (hL'sub (tM (gM _))))
    | inr y=>dsimp [φ] at hab;exact absurd (hab▸gM _) (f _ (hM'sub (tM (gM _))))
  | inr a'=>
   cases a' with
   | inl x=>
    cases b with
    | inl i=>dsimp [φ] at hab;exact absurd (hab.symm▸gM _) (e _ (hL'sub (tM (gM _))))
    | inr b'=>
     cases b' with
     | inl x'=>
      dsimp [φ] at hab;have:=cFV (za (a₁:=⟨x.val,by omega⟩) (a₂:=⟨x'.val,by omega⟩) hab)
      exact congrArg (fun z=>Sum.inr (Sum.inl z)) (Fin.ext this)
     | inr y=>
      dsimp [φ] at hab;have h1:=hL'sub (tM (gM (l:=lL) (n:=x.val) (by omega)))
      have h2:=hM'sub (tM (gM (l:=mL) (n:=y.val) (by omega)))
      exact absurd (hab▸h1) (fun hh=>dL.mp g hh h2)
   | inr y=>
    cases b with
    | inl i=>dsimp [φ] at hab;exact absurd (hab.symm▸gM _) (f _ (hM'sub (tM (gM _))))
    | inr b'=>
     cases b' with
     | inl x=>
      dsimp [φ] at hab;have h1:=hL'sub (tM (gM (l:=lL) (n:=x.val) (by omega)))
      have h2:=hM'sub (tM (gM (l:=mL) (n:=y.val) (by omega)))
      exact absurd (hab.symm▸h1) (fun hh=>dL.mp g hh h2)
     | inr y'=>
      dsimp [φ] at hab;have:=cFV (zb (a₁:=⟨y.val,by omega⟩) (a₂:=⟨y'.val,by omega⟩) hab)
      exact congrArg (fun z=>Sum.inr (Sum.inr z)) (Fin.ext this)
 have zc:∀ u v:Fin (2*p+1) ⊕ (Fin n ⊕ Fin m),
   (match u,v with
    | .inl i,.inl j=>(pathGraph (2*p+1)).Adj i j
    | .inl i,.inr (.inl _)=>i=0
    | .inl i,.inr (.inr _)=>i=Fin.last (2*p)
    | _,_=>False)→G.Adj (φ u) (φ v):=by
  intro u v h
  cases u with
  | inl i=>
   cases v with
   | inl j=>
    dsimp at h;rw [SimpleGraph.pathGraph_adj] at h;rcases h with h|h
    · simpa [h] using hP.2 i.val (by omega)
    · exact aS (by simpa [h] using hP.2 j.val (by omega))
   | inr v'=>
    cases v' with
    | inl _=>dsimp at h;subst h;exact k _ (hL'sub (tM (gM _)))
    | inr _=>dsimp at h;subst h;exact o _ (hM'sub (tM (gM _)))
  | inr u'=>cases u'<;>cases v<;>dsimp at h
 exact ⟨⟨⟨φ,fun {u v} huv=>by
  change (SimpleGraph.fromRel _).Adj u v at huv;rw [SimpleGraph.fromRel_adj] at huv
  rcases huv.2 with h|h
  · exact zc u v h
  · exact aS (zc v u h)⟩,hφ_inj⟩⟩
noncomputable def dIn {V:Type*} (G:sG V) (S:Finset V) (v:V):ℕ:=
 (S.filter (G.Adj v)).card
lemma dEq {V:Type*} (G:sG V) (S:Finset V) (v:V) [DecidablePred (G.Adj v)]:
  (S.filter (G.Adj v)).card=dIn G S v:=congrArg Finset.card (by ext z;simp)
lemma dCA {V:Type*} (G:sG V) (S:Finset V) (v:V):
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
 rw [dIn,dIn];convert (cUD d).symm.trans (congrArg Finset.card h1)
lemma dCN {V:Type*} (G:sG V) (S:Finset V) {v:V}
  (hv:v∉S):dIn G S v+dIn Gᶜ S v=S.card:=by
 rw [dCA,eENM hv]
lemma dCM {V:Type*} (G:sG V) (S:Finset V) {v:V}
  (hv:v∈S):dIn G S v+dIn Gᶜ S v=S.card-1:=by
 rw [dCA,cEr hv]
lemma dMn {V:Type*} (G:sG V) {S T:Finset V} (h:S⊆T) (v:V):
  dIn G S v≤ dIn G T v:=
 cLE (fSF _ h)
lemma dDG {V:Type*} (G:sG V) (S T:Finset V) (v:V):
  dIn G S v-T.card≤ dIn G (S \ T) v:=by
 have h:(S.filter (G.Adj v)) \ T⊆(S \ T).filter (G.Adj v):=by
  intro x hx;simp [mS,mF] at hx ⊢;exact ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩
 exact (lSd T _).trans (cLE h)
lemma dUD {V:Type*} (G:sG V) {S T:Finset V}
  (hd:Disjoint S T) (v:V):dIn G (S∪T) v=dIn G S v+dIn G T v:=by
 rw [dIn,dIn,dIn,filter_union];exact cUD (hd.mono (fSb _ _) (fSb _ _))
lemma cNG {V:Type*} (G:sG V) (S:Finset V) (u v:V):
  dIn G S u+dIn G S v-S.card≤(S.filter (fun x=>G.Adj u x∧G.Adj v x)).card:=by
 have hu:=fSb (G.Adj u) S
 have hv:=fSb (G.Adj v) S
 have h1:=cUAI (S.filter (G.Adj u)) (S.filter (G.Adj v));have h2:(S.filter (G.Adj u)∪S.filter (G.Adj v)).card≤S.card:=
  cLE (uSb hu hv)
 have h3:S.filter (G.Adj u)∩S.filter (G.Adj v)=S.filter (fun x=>G.Adj u x∧G.Adj v x):=by
  ext x;simp [mIn,mF];tauto
 rw [h3] at h1;dsimp [dIn];omega
lemma mLt {a b c:ℕ} (h1:b=c) (h2:0< c):a%c< b:=h1.symm▸nLt a h2
lemma hDC {V:Type*} (G:sG V) (Z B:Finset V):
  ∑ z∈Z,dIn G B z=∑ u∈B,dIn G Z u:=by
 simp only [dIn,card_filter];rw [sum_comm];exact sCg rfl fun u _=>sCg rfl fun z _=>by
  by_cases h:G.Adj z u
  · simp [h,aS h]
  · simp [h,show ¬G.Adj u z from fun h'=>h (aS h')]
lemma hRC {V:Type*} {G:sG V} {k:ℕ} (hk:2≤ k)
  (C:List V) (hC:IC G C) (d:C.length=2*k):
  ∃ Cr:List V,∃ hCrl:Cr.length=2*k,IC G Cr∧Cr.toFinset=C.toFinset∧
   ∀ (i:ℕ) (hi:i<2*k),Cr[i]=C[(2*k-i)%(2*k)]'(mLt d (by omega)):=by
 let Cr:=C.reverse.drop ((2*k-1)%C.reverse.length)++C.reverse.take ((2*k-1)%C.reverse.length);have hCrl:Cr.length=2*k:=by dsimp [Cr];simp [lAp,lDr,lTk,lRv];omega
 refine ⟨Cr,hCrl,iCR (iCRv hC) (2*k-1),
  by ext x;simp only [Cr,mTF];rw [iCMR (2*k-1) x,mRv],fun i hi=>?_⟩
 dsimp [Cr];rw [iCGR _ _ (by simp [lRv];omega) (by simp [lRv];omega),gRv]
 congr 1;simp only [lRv,d]
 by_cases h0:i=0
 · subst h0;rw [nML (show 2*k-1+0<2*k by omega),show 2*k-0=2*k by omega,nMS];omega
 · rw [show (2*k-1+i)%(2*k)=i-1 by rw [show 2*k-1+i=(i-1)+2*k by omega,nAR,nML (by omega)],nML (by omega)];omega
lemma jBC {V:Type*} [Fintype V] (G:sG V)
  (A B:Finset V) (k:ℕ) (e:Disjoint A B)
  (f:2≤A.card) (g:A.card≤ k) (o:B.card≤2*k-2)
  (q:∀ a∈A,k≤ dIn G B a):
  ∃ C:List V,IC G C∧C.length=2*A.card∧
   (∀ (i:ℕ) (hi:i<C.length),(i%2=0→C[i]∈A)∧(i%2=1→C[i]∈B)):=by
 let za:List V→Prop:=fun C=>
  IC G C∧∃ m:ℕ,2≤ m∧C.length=2*m∧
   ∀ (i:ℕ) (hi:i<C.length),(i%2=0→C[i]∈A)∧(i%2=1→C[i]∈B)
 have zb:∀ a∈A,∀ b∈B,a≠b:=fun a ha b hb he=>dL.mp e ha (he▸hb)
 have zc:∀ C,za C→C.length / 2≤A.card:=fun C ⟨hC,m,_,hml,hma⟩=>by
  let img:=(univ:Finset (Fin m)).image fun j=>C[2*j.val]'(by omega)
  have hc:img.card=m:=by
   rw [cII];· simp
   · intro a b hab;have:=cFV ((nI hC.2.1) (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨2*b.val,by omega⟩) hab);dsimp at this;ext;omega
  have zd:img⊆A:=fun x hx=>by obtain ⟨j,_,rfl⟩:=mI.mp hx;exact (hma _ (by omega)).1 (by omega)
  have:=cLE zd;omega
 have ze:∃ C,za C:=by
  obtain ⟨a1,ha1,a2,ha2,hne⟩:=oLC.mp (by omega:1<A.card)
  have zf:=cNG G B a1 a2;have:=q a1 ha1;have:=q a2 ha2;obtain ⟨b1,hb1,b2,hb2,hbne⟩:=oLC.mp (by omega:1<(B.filter fun b=>G.Adj a1 b∧G.Adj a2 b).card)
  have ⟨hb1B,ha1b1,ha2b1⟩:=fM hb1;have ⟨hb2B,ha1b2,ha2b2⟩:=fM hb2;exact ⟨[a1,b1,a2,b2],⟨by simp,by simp [hne,hbne,zb _ ha1 _ hb1B,zb _ ha1 _ hb2B,zb _ ha2 _ hb1B,zb _ ha2 _ hb2B,(zb _ ha2 _ hb1B).symm],
   fun i hi=>match i with|0=>ha1b1|1=>aS ha2b1|2=>ha2b2|3=>by simpa using aS ha1b2|_+4=>by simp only [lCs,lNl] at hi;omega⟩,
   2,le_rfl,rfl,fun i hi=>match i with
    | 0=>⟨fun _=>ha1,by simp⟩|1=>⟨by simp,fun _=>hb1B⟩
    | 2=>⟨fun _=>ha2,by simp⟩|3=>⟨by simp,fun _=>hb2B⟩|_+4=>by simp only [lCs,lNl] at hi;omega⟩
 let zg:=(Finset.Icc 2 A.card).filter fun r=>∃ C,za C∧C.length=2*r
 obtain ⟨C0,hC0⟩:=ze;obtain ⟨r0,hr0_ge,hC0l,_⟩:=hC0.2
 have zh:zg.Nonempty:=⟨r0,mF.mpr ⟨mIc.mpr ⟨hr0_ge,by have:=zc C0 hC0;omega⟩,C0,hC0,hC0l⟩⟩
 let r:=zg.max' zh
 obtain ⟨hrI,C,hC,hClen⟩:=fM (Finset.max'_mem zg zh)
 change C.length=2*r at hClen
 have zi:2≤ r:=(mIc.mp hrI).1;have zj:r≤A.card:=(mIc.mp hrI).2;have zk:∀ i (hi:i<C.length),(i%2=0→C[i]∈A)∧(i%2=1→C[i]∈B):=by obtain ⟨_,_,_,ha⟩:=hC.2;exact ha
 by_cases hdone:r=A.card
 · exact ⟨C,hC.1,by omega,zk⟩
 exfalso
 have zl:∀ C',za C'→C'.length≤2*r:=fun C' hC'=>by
  obtain ⟨m,ye,hml,_⟩:=hC'.2
  have:=Finset.le_max' zg m (mF.mpr ⟨mIc.mpr ⟨ye,by have:=zc C' hC';omega⟩,C',hC',hml⟩);omega
 let w:Fin r→V:=fun i=>C[2*i.val]'(by omega)
 let b:Fin r→V:=fun i=>C[2*i.val+1]'(by omega)
 have zm:∀ i,w i∈A:=fun i=>(zk _ (by omega)).1 (by omega)
 have zn:∀ i,b i∈B:=fun i=>(zk _ (by omega)).2 (by omega)
 have zo:=nI hC.1.2.1;let CA:Finset V:=univ.image w;let CB:Finset V:=univ.image b
 have zp:CA.card=r:=by
  rw [cII];· simp
  · intro i j he;ext;have:=cFV (zo (a₁:=⟨2*i.val,by omega⟩) (a₂:=⟨2*j.val,by omega⟩) he);dsimp at this;omega
 have zq:CB.card=r:=by
  rw [cII];· simp
  · intro i j he;ext;have:=cFV (zo (a₁:=⟨2*i.val+1,by omega⟩) (a₂:=⟨2*j.val+1,by omega⟩) he);dsimp at this;omega
 obtain ⟨x,hx⟩:=cPs.mp (by have:=cSd (show CA⊆A from fun a ha=>by obtain ⟨i,_,rfl⟩:=mI.mp ha;exact zm i);omega:0<(A \ CA).card)
 have ⟨hxA,hxCA⟩:=sM hx
 have zr:x∉C:=fun h=>by
  obtain ⟨i,hi,rfl⟩:=gOM h
  by_cases he:i%2=0
  · exact hxCA (mI.mpr ⟨⟨i / 2,by omega⟩,mUv _,by simp [w];congr 1;omega⟩)
  · exact zb _ hxA _ ((zk i hi).2 (by omega)) rfl
 let B':=B \ CB
 have zs:B'.card=B.card-r:=by rw [cSd (fun v hv=>by obtain ⟨i,_,rfl⟩:=mI.mp hv;exact zn i),zq]
 have zt:∀ y∈B',y∉C:=fun y hy hm=>by
  obtain ⟨j,hj,he⟩:=gOM hm
  by_cases hp:j%2=0
  · exact zb _ ((zk j hj).1 hp) y (sM hy).1 he
  · exact (sM hy).2 (mI.mpr ⟨⟨j / 2,by omega⟩,mUv _,by dsimp [b];rw [← he];congr 1;omega⟩)
 let Nx:=B'.filter (G.Adj x);let N:Fin r→Finset V:=fun i=>B'.filter (G.Adj (w i))
 let I:Finset (Fin r):=univ.filter fun i=>G.Adj x (b i)
 set s:=I.card
 let nxt:Fin r→Fin r:=fun i=>⟨(i.val+1)%r,nLt _ (by omega)⟩
 have zu:k-s≤Nx.card:=by
  have zd:B.filter (G.Adj x)⊆Nx∪I.image b:=fun y hy=>by
   obtain ⟨hyB,ha⟩:=fM hy
   by_cases hc:y∈CB
   · obtain ⟨i,_,rfl⟩:=mI.mp hc;exact mUR _ (mI.mpr ⟨i,mF.mpr ⟨mUv _,ha⟩,rfl⟩)
   · exact mUL _ (mF.mpr ⟨mS.mpr ⟨hyB,hc⟩,ha⟩)
  have:=(cLE zd).trans (cUL _ _);have:(I.image b).card≤ s:=cIL
  have:=q x hxA;dsimp [dIn] at this;omega
 have zv:∀ i:Fin r,k-r≤(N i).card:=fun i=>by
  have h1:=dDG G B CB (w i);rw [zq] at h1;have h2:=q (w i) (zm i);dsimp [N,B',dIn] at h1 h2 ⊢;omega
 have zw:∀ (C0:List V) (y:V),IC G C0→∀ (hC0l:C0.length=2*r),(∀ z,z∈C0↔z∈C)→
   (∀ t (ht:t<C0.length),(t%2=0→C0[t]∈B)∧(t%2=1→C0[t]∈A))→
   y∈B'→G.Adj x y→G.Adj x (C0[0]'(by omega))→G.Adj (C0[2*r-1]'(by omega)) y→False:=by
  intro C0 y hC0 hC0l hC0m hC0a xg hxy hx0 hly
  let C':=x::(C0++[y]);have zx:IP G C':=iPC
   (iPN (by simpa using iPCT hC0 le_rfl) (fun h=>zt y xg ((hC0m y).mp h))
    (fun _=>by rw [gLE];simpa [hC0l] using hly))
   (fun h=>by simp at h;rcases h with h'|h'<;>[exact zr ((hC0m x).mp h');exact zb _ hxA y (sM xg).1 h'])
   (fun _=>by rw [hGE,gAL (by omega)];exact hx0)
  have zy:C'.length=2*(r+1):=by simp [C',hC0l];omega
  have:=zl C' ⟨iCP zx (by omega) (by
   have hl:C'[C'.length-1]'(by omega)=y:=by dsimp [C'];simp [hC0l]
   rw [hl];exact aS hxy),r+1,by omega,zy,fun t ht=>by
   cases t with
   | zero=>exact ⟨fun _=>hxA,by simp⟩
   | succ t'=>
    dsimp [C'];by_cases hlt:t'<C0.length
    · rw [gAL hlt];exact ⟨fun hp=>(hC0a t' hlt).2 (by omega),fun hp=>(hC0a t' hlt).1 (by omega)⟩
    · rw [gAR (by omega)];simp [show t'-C0.length=0 by omega,gCZ]
      exact ⟨fun hp=>by omega,fun _=>(sM xg).1⟩⟩;omega
 have zz:∀ (rot:ℕ) (rev:Bool),
   let xa:=C.drop (rot%C.length)++C.take (rot%C.length);let Cr:=if rev then xa.reverse else xa
   IC G Cr∧Cr.length=2*r∧(∀ z,z∈Cr↔z∈C)∧
   (rot%2=1→ rev=false→∀ t (ht:t<Cr.length),(t%2=0→Cr[t]∈B)∧(t%2=1→Cr[t]∈A))∧
   (rot%2=0→ rev=true→∀ t (ht:t<Cr.length),(t%2=0→Cr[t]∈B)∧(t%2=1→Cr[t]∈A)):=by
  intro rot rev xa Cr
  have xb:IC G xa:=iCR hC.1 rot
  have xc:xa.length=2*r:=by dsimp [xa];simp [lAp,lDr,lTk];omega
  refine ⟨by dsimp [Cr];split_ifs<;>[exact iCRv xb;exact xb],
   by dsimp [Cr];split_ifs<;>simp [xc],
   fun z=>by dsimp [Cr];split_ifs<;>[exact mRv.trans (iCMR rot z);exact iCMR rot z],
   fun hp hr t ht=>by
    subst hr;dsimp [Cr,xa] at ht ⊢;have xd:t<C.length:=by rw [hClen,← xc];exact ht
    rw [iCGR rot t (by omega) xd];simp only [hClen]
    have xe:((rot+t)%(2*r))%2=(rot+t)%2:=mMD _ ⟨r,rfl⟩
    have xf:(rot+t)%(2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
    exact ⟨fun he=>(zk _ xf).2 (by omega),fun ho=>(zk _ xf).1 (by omega)⟩,
   fun hp hr t ht=>by
    subst hr;dsimp [Cr] at ht ⊢;rw [lRv] at ht;simp only [gRv,xc];dsimp [xa];rw [iCGR rot (2*r-1-t) (by omega) (by omega)];simp only [hClen]
    have xe:((rot+(2*r-1-t))%(2*r))%2=(rot+(2*r-1-t))%2:=mMD _ ⟨r,rfl⟩
    have xf:(rot+(2*r-1-t))%(2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
    exact ⟨fun he=>(zk _ xf).2 (by omega),fun ho=>(zk _ xf).1 (by omega)⟩⟩
 by_cases hs0:s=0
 · let i0:Fin r:=⟨0,by omega⟩;let i1:Fin r:=nxt i0
   have zf:∀ i:Fin r,2≤(Nx∩N i).card:=fun i=>by
    have h1:=cUAI Nx (N i);have h2:=cLE (uSb (fSb _ _) (fSb _ _):Nx∪N i⊆B');have:=zv i;omega
   obtain ⟨y,hy⟩:=cPs.mp (by have:=zf i0;omega:0<(Nx∩N i0).card)
   obtain ⟨z,hz⟩:=cPs.mp (by have h1:=lSd {y} (Nx∩N i1);have h2:=zf i1;rw [cSg] at h1;omega:0<((Nx∩N i1) \ {y}).card)
   have ⟨hyNx,hyN0⟩:=mIn.mp hy
   have ⟨hzI,hzy⟩:=sM hz;have ⟨hzNx,hzN1⟩:=mIn.mp hzI
   have xg:=(fM hyNx).1;have xh:=(fM hzNx).1;let Cr:=C.drop (2%C.length)++C.take (2%C.length);have xi:IC G Cr:=iCR hC.1 2;have xj:Cr.length=2*r:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
   let xk:=Cr.take (2*r-1);have xl:xk.length=2*r-1:=by simp [xk,lTk];omega
   have h0:xk[0]'(by omega)=w i1:=by
    dsimp [xk,Cr,w,i1,nxt,i0];rw [gTk,iCGR _ _ (by omega) (by omega)];simp only [hClen]
    congr 1;by_cases hl:1=r;· omega
    · rw [nML (by omega),nML (by omega)]
   have hl:xk[2*r-2]'(by omega)=w i0:=by
    dsimp [xk,Cr,w,i0];rw [gTk,iCGR _ _ (by omega) (by omega)];simp only [hClen]
    congr 1;rw [show 2+(2*r-2)=2*r by omega,nMS]
   have xm:IP G [y,x,z]:=⟨by simp [zb _ hxA y (sM xg).1 |>.symm,zb _ hxA z (sM xh).1,(by simp at hzy;exact Ne.symm hzy)],
    fun j hj=>match j with|0=>aS (fM hyNx).2|1=>(fM hzNx).2|_+2=>by simp only [lCs,lNl] at hj;omega⟩
   let C':=xk++[y,x,z];have zx:IP G C':=iPA (iPCT xi (by omega)) xm
    (fun u hu ht=>by
     have hm:=(iCMR 2 u).mp (mOT hu);simp at ht;rcases ht with rfl|rfl|rfl<;>[exact zt u xg hm;exact zr hm;exact zt u xh hm])
    (fun _ _=>by rw [gLE];simp [xl,show 2*r-1-1=2*r-2 by omega,hl,List.head_cons];exact (fM hyN0).2)
   have zy:C'.length=2*(r+1):=by simp [C',xl];omega
   have:=zl C' ⟨iCP zx (by omega) (by
    rw [show C'[C'.length-1]'(by omega)=z by rw [← gLE (by simp [C'])];simp [C'],
      gAL (by omega),h0];exact aS (fM hzN1).2),
    r+1,by omega,zy,fun t ht=>by
    dsimp [C'];by_cases h1:t< xk.length
    · rw [gAL h1];dsimp [xk,Cr];rw [gTk,iCGR _ _ (by omega) (by omega)]
      have xe:((2+t)%C.length)%2=(2+t)%2:=mMD _ ⟨r,hClen⟩
      have xf:(2+t)%C.length<C.length:=nLt _ (by omega)
      exact ⟨fun hp=>(zk _ xf).1 (by omega),fun hp=>(zk _ xf).2 (by omega)⟩
    · rw [gAR (by omega)]
      rcases (show t-xk.length=0∨t-xk.length=1∨t-xk.length=2 by omega) with h|h|h <;>
       simp [h,hxA,(sM xg).1,(sM xh).1]<;>omega⟩
   omega
 · have xn:∀ i∈I,Disjoint Nx (N i)∧Disjoint Nx (N (nxt i)):=fun i hi=>by
    have xo:G.Adj x (b i):=(fM hi).2
    constructor<;>refine dL.mpr fun y hyNx hyN=>?_
    · obtain ⟨hC0,hC0l,hC0m,hC0a,_⟩:=zz (2*i.val+1) false
      refine zw _ y hC0 hC0l hC0m (hC0a (by omega) rfl) (fM hyNx).1 (fM hyNx).2 ?_ ?_
      · dsimp;rw [iCGR (2*i.val+1) 0 (by omega) (by omega)];simp only [hClen,aZr,nML (show 2*i.val+1<2*r by omega)];exact xo
      · dsimp;rw [iCGR (2*i.val+1) (2*r-1) (by omega) (by omega)];simp only [hClen,show 2*i.val+1+(2*r-1)=2*i.val+2*r by omega,nAR,nML (show 2*i.val<2*r by omega)]
        exact (fM hyN).2
    · obtain ⟨hC0,hC0l,hC0m,_,hC0a⟩:=zz (2*i.val+2) true
      refine zw _ y hC0 hC0l hC0m (hC0a (by omega) rfl) (fM hyNx).1 (fM hyNx).2 ?_ ?_
      · have xp:(C.drop ((2*i.val+2)%C.length)++C.take ((2*i.val+2)%C.length)).length=2*r:=by simp [lAp,lDr,lTk];omega
        dsimp;simp only [gRv,xp,Nat.sub_zero];rw [iCGR (2*i.val+2) (2*r-1) (by omega) (by omega)];simp only [hClen,show 2*i.val+2+(2*r-1)=2*i.val+1+2*r by omega,nAR,nML (show 2*i.val+1<2*r by omega)]
        exact xo
      · have xp:(C.drop ((2*i.val+2)%C.length)++C.take ((2*i.val+2)%C.length)).length=2*r:=by simp [lAp,lDr,lTk];omega
        dsimp;simp only [gRv,xp,Nat.sub_self];rw [iCGR (2*i.val+2) 0 (by omega) (by omega)];simp only [hClen,aZr]
        have:(2*i.val+2)%(2*r)=2*((i.val+1)%r):=by
         by_cases hl:i.val+1=r;· rw [show 2*i.val+2=2*r by omega,nMS,hl,nMS]
         · rw [nML (by omega),nML (by omega)];omega
        simpa [w,nxt,this] using (fM hyN).2
   by_cases hs1:s=1
   · obtain ⟨i,hi⟩:=cPs.mp (by omega:0<I.card)
     have xq:=cLE (uSb (fSb _ _) (fSb _ _):Nx∪N i⊆B');rw [cUD (xn i hi).1] at xq;have:=zv i;omega
   · have xr:∀ i∈I,∀ j∈I,i≠j→Disjoint (N (nxt i)) (N (nxt j)):=fun i hi j hj hij=>
      dL.mpr fun z hz1 hz2=>by
       have xh:=(fM hz1).1;let d:=(j.val+r-i.val)%r
       have xs:d< r:=nLt _ (by omega)
       have xt:(i.val+d)%r=j.val:=by
        by_cases xq:i.val≤ j.val
        · have:d=j.val-i.val:=by dsimp [d];rw [show j.val+r-i.val=(j.val-i.val)+r by omega,nAR,nML (by omega)]
          rw [this,show i.val+(j.val-i.val)=j.val by omega,nML j.isLt]
        · have:d=j.val+r-i.val:=nML (by omega)
          rw [this,show i.val+(j.val+r-i.val)=j.val+r by omega,nAR,nML j.isLt]
       have xu:1≤ d:=by
        by_contra hc;have h0:d=0:=by omega
        exact hij (Fin.ext (by rw [h0,aZr,nML i.isLt] at xt;exact xt))
       let xa:=C.drop ((2*i.val+2)%C.length)++C.take ((2*i.val+2)%C.length);let xv:=xa.reverse
       have xw:IC G xv:=iCRv (iCR hC.1 (2*i.val+2));have xx:xv.length=2*r:=by simp [xv,xa,lAp,lDr,lTk];omega
       have xy:∀ t (ht:t<2*r),xv[t]'(by omega)=C[(2*i.val+1+2*r-t)%(2*r)]'(by rw [hClen];exact nLt _ (by omega)):=fun t ht=>by
        have xz:xa.length=2*r:=by simp [xa,lAp,lDr,lTk];omega
        dsimp [xv];simp only [gRv,xz];dsimp [xa];rw [iCGR (2*i.val+2) (2*r-1-t) (by omega) (by omega)];simp only [hClen];congr 1;congr 1;omega
       let s1:=xv.take (2*(r-d));let s2:=xv.drop (2*(r-d));have ya:s1.length=2*(r-d):=by simp [s1,lTk];omega
       have yb:s2.length=2*d:=by simp [s2,lDr];omega
       have yc:s1[0]'(by omega)=b i:=by
        dsimp [s1];rw [gTk,xy 0 (by omega)];dsimp [b];congr 1
        rw [nAR,nML (by omega)]
       have yd:s1[2*(r-d)-1]'(by omega)=w (nxt j):=by
        dsimp [s1];rw [gTk,xy _ (by omega)];dsimp [w,nxt];congr 1
        have h1:=nDM (i.val+d) r;have ye:2*r*((i.val+d) / r)=2*(r*((i.val+d) / r)):=Nat.mul_assoc 2 r _;rw [show 2*i.val+1+2*r-(2*(r-d)-1)=2*(j.val+1)+2*r*((i.val+d) / r) by omega,nAM,Nat.mul_mod_mul_left]
       have yf:s2[0]'(by omega)=b j:=by
        dsimp [s2];rw [gDr,xy _ (by omega)];dsimp [b];congr 1
        have h1:=nDM (i.val+d) r;have ye:2*r*((i.val+d) / r)=2*(r*((i.val+d) / r)):=Nat.mul_assoc 2 r _;rw [show 2*i.val+1+2*r-2*(r-d)=(2*j.val+1)+2*r*((i.val+d) / r) by omega,nAM,nML (by omega)]
       have yg:s2[2*d-1]'(by omega)=w (nxt i):=by
        dsimp [s2];rw [gDr,xy _ (by omega)];dsimp [w,nxt];congr 1
        rw [show 2*i.val+1+2*r-(2*(r-d)+(2*d-1))=2*(i.val+1) by omega]
        by_cases hl:i.val+1=r;· rw [hl,nMS,nMS]
        · rw [nML (by omega),nML (by omega)]
       have yh:∀ u∈s1,u∉s2:=fun u h1 h2=>by
        have hn:(xv.take (2*(r-d))++xv.drop (2*(r-d))).Nodup:=by simpa [tAD] using xw.2.1
        exact (nAp.mp hn).2.2 u h1 u h2 rfl
       have yi:z∉xv:=fun h=>zt z xh ((iCMR _ z).mp (mRv.mp h))
       have yj:x∉xv:=fun h=>zr ((iCMR _ x).mp (mRv.mp h))
       let C':=x::((s1++[z])++s2.reverse);have zx:IP G C':=iPC
        (iPA (iPN (iPCT xw (by omega)) (fun h=>yi (mOT h))
         (fun _=>by rw [gLE];simp [ya,yd];exact (fM hz2).2))
         (iPR (iPDr (by simpa using iPCT xw le_rfl) _))
         (fun u h1 h2=>by simp at h1;rcases h1 with h1'|rfl<;>[exact yh u h1' (mRv.mp h2);exact yi (mOD (mRv.mp h2))])
         (fun _ h2=>by rw [gLA _ (by simp),getLast_singleton,hGE,gRv];simp [yb,yg];exact aS (fM hz1).2))
        (fun h=>by simp at h;rcases h with h1|h1|h2<;>[exact yj (mOT h1);exact zb _ hxA z (sM xh).1 h1;exact yj (mOD h2)])
        (fun _=>by rw [hGE,gAL (by simp [ya]),gAL (by omega),yc];exact (fM hi).2)
       have zy:C'.length=2*(r+1):=by simp [C',ya,yb];omega
       have:=zl C' ⟨iCP zx (by omega) (by
        have hl:C'[C'.length-1]'(by omega)=b j:=by
         have yk:s2≠[]:=by intro h;simp [h] at yb;omega
         rw [← gLE (by simp [C'])];dsimp [C']
         rw [List.getLast_cons (by simp [yk]),gLA _ (by simpa using yk),List.getLast_reverse,hGE,yf]
        rw [hl];exact aS (fM hj).2),r+1,by omega,zy,fun t ht=>by
        cases t with
        | zero=>exact ⟨fun _=>hxA,by simp⟩
        | succ t'=>
         dsimp [C'];by_cases h1:t'< s1.length
         · rw [gAL (by simp;omega),gAL h1];dsimp [s1];rw [gTk,xy t' (by omega)]
           have xe:((2*i.val+1+2*r-t')%(2*r))%2=(2*i.val+1+2*r-t')%2:=mMD _ ⟨r,rfl⟩
           have xf:(2*i.val+1+2*r-t')%(2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
           exact ⟨fun hp=>(zk _ xf).1 (by omega),fun hp=>(zk _ xf).2 (by omega)⟩
         · by_cases h2:t'=s1.length
           · rw [gAL (by simp;omega),gAR (by omega)];simp [h2,gCZ]
             exact ⟨fun hp=>by omega,fun _=>(sM xh).1⟩
           · rw [gAR (by simp;omega),gRv];dsimp [s2]
             rw [gDr,xy _ (by simp [ya] at ht ⊢;omega)]
             simp [ya,xx,show 2*r-2*(r-d)=2*d by omega] at ht ⊢
             set yl:=2*i.val+1+2*r-(2*(r-d)+(2*d-1-(t'-(2*(r-d)+1))));have xe:(yl%(2*r))%2=yl%2:=mMD _ ⟨r,rfl⟩
             have xf:yl%(2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
             exact ⟨fun hp=>(zk _ xf).1 (by omega),fun hp=>(zk _ xf).2 (by omega)⟩⟩
       omega
     have ym:Nx.card+∑ i∈I,(N (nxt i)).card≤B'.card:=by
      have zd:Nx∪I.biUnion (fun i=>N (nxt i))⊆B':=uSb (fSb _ _) (biUnion_subset.mpr fun _ _=>fSb _ _)
      have yn:=cLE zd
      rw [cUD (dL.mpr fun z hz1 hz2=>by obtain ⟨i,hi,hzi⟩:=mBU.mp hz2;exact dL.mp (xn i hi).2 hz1 hzi),cBU xr] at yn;exact yn
     have yo:s*(k-r)≤∑ i∈I,(N (nxt i)).card:=by
      calc s*(k-r)=∑ _i∈I,(k-r):=by simp [s]
        _≤∑ i∈I,(N (nxt i)).card:=sLS fun i _=>zv (nxt i)
     have yp:s≤ r:=by have:=cLU I;simpa using this
     have yq:s-1≤(s-1)*(k-r):=Nat.le_mul_of_pos_right _ (by omega)
     have yr:s*(k-r)=(k-r)+(s-1)*(k-r):=by
      conv_lhs=>rw [show s=1+(s-1) by omega]
      rw [Nat.add_mul,Nat.one_mul]
     omega
lemma rC4 {V:Type*} [Fintype V] (G:sG V) (hN:6≤ fCd V):
  (∃ C:List V,IC G C∧C.length=4)∨(∃ C:List V,IC Gᶜ C∧C.length=4):=by
 obtain ⟨W,_,hWcard⟩:=exS (show 6≤(univ:Finset V).card by simpa using hN)
 obtain ⟨v,hv⟩:=cPs.mp (by omega:0<W.card)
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
       | i+4=>simp only [lCs,lNl] at hi;omega⟩,rfl⟩
   · push Not at hred_pair
     by_cases hS4:4≤S.card
     · obtain ⟨S4,hS4sub,hS4card⟩:=exS hS4
       let l:=S4.toList
       have m:l.length=4:=by simp [l,hS4card]
       have o:=nI (show l.Nodup from nTL S4);have q:∀ x y:Fin 4,x≠y→ l[x.val]'(by omega)≠l[y.val]'(by omega):=fun x y h he=>
        h (Fin.ext (by simpa using cFV (o (a₁:=⟨x.val,by omega⟩) (a₂:=⟨y.val,by omega⟩) he)))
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
           | i+4=>simp only [lCs,lNl] at hi;omega⟩,rfl⟩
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
        have:=cSd (fSb (H.Adj v) (W.erase v));rw [cEr hv,hWcard,zb] at this;omega
       obtain ⟨x,hx,y,hy,hxy⟩:=oLC.mp (by omega:1<T.card)
       let U:=insert v S
       have zd:U.card=4:=by rw [cIn f,zb]
       have ze:∀ z∈T,3≤ dIn Hᶜ U z:=fun z hz=>by
        have zf:z∈W.erase v:=(sM hz).1;have zg:z∉S:=(sM hz).2;have g:z≠v:=(eM zf).1;have zh:z∉U:=fun h=>(mIs.mp h).elim g zg
        have zi:dIn H U z≤1:=by
         by_contra hc;obtain ⟨u,hu,w,hw,huw⟩:=oLC.mp (by dsimp [dIn] at hc;omega:1<(U.filter (H.Adj z)).card)
         have zj:∀ a∈U,H.Adj z a→ a∈S:=fun a ha hza=>by
          rcases mIs.mp ha with rfl|haS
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
        rcases mIs.mp (he▸ha) with h|h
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
         | i+4=>simp only [lCs,lNl] at hi;omega⟩,rfl⟩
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
   rw [compl_compl] at h';exact h'.symm
lemma mCE {p:ℕ} (hp:3≤ p) {V:Type*} (G:sG V)
  {t:ℕ} (ht:2*p≤ t)
  (hc:(∃ C:List V,IC G C∧C.length=t)∨(∃ C:List V,IC Gᶜ C∧C.length=t)):
  (∃ C:List V,IC G C∧C.length=2*p)∨(∃ C:List V,IC Gᶜ C∧C.length=2*p):=by
 have e:∀ (H:sG V) (C:List V) (q:ℕ),p≤ q→IC H C→C.length=2*q+1→
   (∃ C':List V,IC H C'∧C'.length=2*q)∨(∃ C':List V,IC Hᶜ C'∧C'.length=2*q):=by
  intro H C q hq hC hClen
  by_cases h2:∃ (i:ℕ) (hi:i<2*q+1),H.Adj (C[i]) (C[(i+2)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega)))
  · obtain ⟨i,hi,hadj⟩:=h2
    let Cr:=C.drop ((i+2)%C.length)++C.take ((i+2)%C.length);have g:IC H Cr:=iCR hC (i+2);have k:Cr.length=2*q+1:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
    let P:=Cr.take (2*q);have m:P.length=2*q:=by simp [P,lTk];omega
    have h0:P[0]=C[(i+2)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega)):=by
     dsimp [P,Cr];rw [gTk,iCGR (i+2) 0 (by omega) (by omega)];simp only [hClen,aZr]
    have hl:P[2*q-1]=C[i]:=by
     dsimp [P,Cr];rw [gTk,iCGR (i+2) (2*q-1) (by omega) (by omega)];simp only [hClen]
     congr 1;rw [show i+2+(2*q-1)=i+(2*q+1) by omega,nAR,nML hi]
    left;exact ⟨P,iCP (iPCT g (by omega)) (by omega) (by simp only [m,hl,h0];exact hadj),m⟩
  · push Not at h2
    have o:∀ i (hi:i<2*q+1),Hᶜ.Adj (C[i]) (C[(i+2)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega))):=fun i hi=>
     ⟨fun he=>by
      have:=cFV ((nI hC.2.1) (a₁:=⟨i,by omega⟩)
       (a₂:=⟨(i+2)%(2*q+1),by rw [hClen];exact nLt _ (by omega)⟩) he);dsimp at this
      by_cases hlt:i+2<2*q+1
      · rw [nML hlt] at this;omega
      · rw [show i+2=(i+2-(2*q+1))+(2*q+1) by omega,nAR,nML (by omega)] at this;omega,h2 i hi⟩
    by_cases h4:∃ (i:ℕ) (hi:i<2*q+1),Hᶜ.Adj (C[i]) (C[(i+4)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega)))
    · obtain ⟨i,hi,hadj⟩:=h4
      let f:Fin (2*q)→V:=fun j=>C[(i+4+2*j.val)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega))
      have r:fI f:=fun a b hab=>by
       have:=cFV ((nI hC.2.1)
        (a₁:=⟨(i+4+2*a.val)%(2*q+1),by rw [hClen];exact nLt _ (by omega)⟩)
        (a₂:=⟨(i+4+2*b.val)%(2*q+1),by rw [hClen];exact nLt _ (by omega)⟩) hab);dsimp at this
       ext
       set ka:=(i+4+2*a.val) / (2*q+1) with hka_e;set kb:=(i+4+2*b.val) / (2*q+1) with hkb_e
       have h1:=nDM (i+4+2*a.val) (2*q+1);rw [← hka_e] at h1;have u:=nDM (i+4+2*b.val) (2*q+1);rw [← hkb_e] at u
       have v:ka<3:=Nat.div_lt_of_lt_mul (by omega)
       have w:kb<3:=Nat.div_lt_of_lt_mul (by omega)
       interval_cases ka<;>interval_cases kb<;>omega
      right;refine ⟨List.ofFn f,iCF (by omega) f r fun j hj=>?_,by simp⟩
      dsimp [f];by_cases hl:j+1<2*q
      · simp only [nML hl]
        have h:=o ((i+4+2*j)%(2*q+1)) (nLt _ (by omega))
        have x:((i+4+2*j)%(2*q+1)+2)%(2*q+1)=(i+4+2*(j+1))%(2*q+1):=by rw [nMM,show i+4+2*j+2=i+4+2*(j+1) by omega]
        simpa [x] using h
      · have y:j=2*q-1:=by omega
        simp only [show (j+1)%(2*q)=0 by rw [show j+1=2*q by omega,nMS]]
        have z:(i+4+2*j)%(2*q+1)=i:=by
         rw [show i+4+2*j=i+2*(2*q+1) by omega,Nat.add_mul_mod_self_right,nML hi]
        have za:(i+4+2*0)%(2*q+1)=(i+4)%(2*q+1):=by simp
        simp only [z,za];exact hadj
    · push Not at h4
      have zb:∀ i (hi:i<2*q+1),H.Adj (C[i]) (C[(i+4)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega))):=fun i hi=>by
       by_contra hc;exact h4 i hi ⟨fun he=>by
        have:=cFV ((nI hC.2.1)
         (a₁:=⟨i,by omega⟩) (a₂:=⟨(i+4)%(2*q+1),by rw [hClen];exact nLt _ (by omega)⟩) he);dsimp at this
        by_cases hlt:i+4<2*q+1
        · rw [nML hlt] at this;omega
        · rw [show i+4=(i+4-(2*q+1))+(2*q+1) by omega,nAR,nML (by omega)] at this;omega,hc⟩
      let zc:ℕ→ℕ:=fun j=>
       if j=0 then 0 else if j=1 then 1 else if j=2 then 2*q-2 else if j=3 then 2*q-1 else j-2
      let f:Fin (2*q)→V:=fun j=>C[zc j.val]'(by dsimp [zc];split_ifs<;>omega)
      have r:fI f:=fun a b hab=>by
       have:=cFV ((nI hC.2.1)
        (a₁:=⟨zc a.val,by dsimp [zc];split_ifs<;>omega⟩)
        (a₂:=⟨zc b.val,by dsimp [zc];split_ifs<;>omega⟩) hab);dsimp [zc] at this
       ext;split_ifs at this<;>omega
      left;refine ⟨List.ofFn f,iCF (by omega) f r fun j hj=>?_,by simp⟩
      dsimp [f];by_cases h0:j=0
      · subst h0;simpa [zc,nML (by omega:1<2*q),hClen,nML (by omega:1<2*q+1)] using hC.2.2 0 (by omega)
      · by_cases h1:j=1
        · subst h1;simpa [zc,nML (by omega:2<2*q),
          show (2*q-2+4)%(2*q+1)=1 by rw [show 2*q-2+4=1+(2*q+1) by omega,nAR,nML (by omega)]]
          using aS (zb (2*q-2) (by omega))
        · by_cases u:j=2
          · subst u;have h:=hC.2.2 (2*q-2) (by omega);simp only [hClen,show 2*q-2+1=2*q-1 by omega,nML (show 2*q-1<2*q+1 by omega)] at h;simpa [zc,nML (by omega:3<2*q)] using h
          · by_cases h3:j=3
            · subst h3;simpa [zc,nML (by omega:4<2*q),
              show (2*q-1+4)%(2*q+1)=2 by rw [show 2*q-1+4=2+(2*q+1) by omega,nAR,nML (by omega)]]
              using zb (2*q-1) (by omega)
            · by_cases hl:j+1<2*q
              · have:=hC.2.2 (j-2) (by omega)
                simp only [hClen,nML (by omega:j-2+1<2*q+1)] at this
                simpa [zc,h0,h1,u,h3,nML hl,
                 show ¬ j+1=0 by omega,show ¬ j+1=1 by omega,show ¬ j+1=2 by omega,show ¬ j+1=3 by omega,
                 show j+1-2=j-2+1 by omega] using this
              · have y:j=2*q-1:=by omega
                have:=zb (2*q-3) (by omega)
                simp only [show (2*q-3+4)%(2*q+1)=0 by rw [show 2*q-3+4=2*q+1 by omega,nMS]] at this
                simpa [zc,y,show 2*q-1≠0 by omega,show 2*q-1≠1 by omega,
                 show 2*q-1≠2 by omega,show 2*q-1≠3 by omega,
                 show (2*q-1+1)%(2*q)=0 by rw [show 2*q-1+1=2*q by omega,nMS],
                 show 2*q-1-2=2*q-3 by omega] using this
 have zd:∀ (H:sG V) (C:List V) (q:ℕ),p+1≤ q→IC H C→C.length=2*q→
   (∃ C':List V,IC H C'∧C'.length=2*q-1)∨
   (∃ C':List V,IC H C'∧C'.length=2*q-2)∨
   (∃ C':List V,IC Hᶜ C'∧C'.length=2*p):=by
  intro H C q hq hC hClen
  by_cases h2:∃ (i:ℕ) (hi:i<2*q),H.Adj (C[i]) (C[(i+2)%(2*q)]'(by rw [hClen];exact nLt _ (by omega)))
  · obtain ⟨i,hi,hadj⟩:=h2
    let Cr:=C.drop ((i+2)%C.length)++C.take ((i+2)%C.length);have g:IC H Cr:=iCR hC (i+2);have k:Cr.length=2*q:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
    let P:=Cr.take (2*q-1);have m:P.length=2*q-1:=by simp [P,lTk];omega
    have h0:P[0]=C[(i+2)%(2*q)]'(by rw [hClen];exact nLt _ (by omega)):=by
     dsimp [P,Cr];rw [gTk,iCGR (i+2) 0 (by omega) (by omega)];simp only [hClen,aZr]
    have hl:P[2*q-2]=C[i]:=by
     dsimp [P,Cr];rw [gTk,iCGR (i+2) (2*q-2) (by omega) (by omega)];simp only [hClen]
     congr 1;rw [show i+2+(2*q-2)=i+2*q by omega,nAR,nML hi]
    left;exact ⟨P,iCP (iPCT g (by omega)) (by omega) (by simp only [m,show 2*q-1-1=2*q-2 by omega,hl,h0];exact hadj),m⟩
  · push Not at h2
    by_cases h3:∃ (i:ℕ) (hi:i<2*q),H.Adj (C[i]) (C[(i+3)%(2*q)]'(by rw [hClen];exact nLt _ (by omega)))
    · obtain ⟨i,hi,hadj⟩:=h3
      let Cr:=C.drop ((i+3)%C.length)++C.take ((i+3)%C.length);have g:IC H Cr:=iCR hC (i+3);have k:Cr.length=2*q:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
      let P:=Cr.take (2*q-2);have m:P.length=2*q-2:=by simp [P,lTk];omega
      have h0:P[0]=C[(i+3)%(2*q)]'(by rw [hClen];exact nLt _ (by omega)):=by
       dsimp [P,Cr];rw [gTk,iCGR (i+3) 0 (by omega) (by omega)];simp only [hClen,aZr]
      have hl:P[2*q-3]=C[i]:=by
       dsimp [P,Cr];rw [gTk,iCGR (i+3) (2*q-3) (by omega) (by omega)];simp only [hClen]
       congr 1;rw [show i+3+(2*q-3)=i+2*q by omega,nAR,nML hi]
      right;left;exact ⟨P,iCP (iPCT g (by omega)) (by omega) (by simp only [m,show 2*q-2-1=2*q-3 by omega,hl,h0];exact hadj),m⟩
    · push Not at h3
      let zc:ℕ→ℕ:=fun j=>if j< p then 2*j else 2*(2*p-1-j)+3
      let f:Fin (2*p)→V:=fun j=>C[zc j.val]'(by dsimp [zc];split_ifs<;>omega)
      have r:fI f:=fun a b hab=>by
       have:=cFV ((nI hC.2.1)
        (a₁:=⟨zc a.val,by dsimp [zc];split_ifs<;>omega⟩)
        (a₂:=⟨zc b.val,by dsimp [zc];split_ifs<;>omega⟩) hab);dsimp [zc] at this
       ext;split_ifs at this<;>omega
      right;right;refine ⟨List.ofFn f,iCF (by omega) f r fun j hj=>?_,by simp⟩
      dsimp [f];have ze:∀ a b:ℕ,(ha:a<2*q)→(hb:b<2*q)→ a≠b→C[a]≠C[b]:=
       fun a b ha hb h he=>h (cFV ((nI hC.2.1)
        (a₁:=⟨a,by omega⟩) (a₂:=⟨b,by omega⟩) he))
      by_cases h1:j+1< p
      · refine ⟨ze _ _ (by dsimp [zc];split_ifs<;>omega) (by dsimp [zc];split_ifs<;>omega) (by simp [zc,h1,nML (by omega:j+1<2*p),show j< p by omega]),?_⟩
        simpa [zc,show j< p by omega,nML (by omega:j+1<2*p),h1,
         nML (by omega:2*j+2<2*q),show 2*(j+1)=2*j+2 by omega] using h2 (2*j) (by omega)
      · by_cases u:j=p-1
        · subst u
          refine ⟨ze _ _ (by dsimp [zc];split_ifs<;>omega) (by dsimp [zc];split_ifs<;>omega) (by simp [zc,show p-1< p by omega,nML (by omega:p-1+1<2*p),show ¬ p-1+1< p by omega];omega),?_⟩
          simpa [zc,show p-1< p by omega,nML (by omega:p-1+1<2*p),
           show ¬ p-1+1< p by omega,nML (by omega:2*(p-1)+3<2*q),
           show 2*(2*p-1-(p-1+1))+3=2*(p-1)+3 by omega] using h3 (2*(p-1)) (by omega)
        · by_cases hl:j+1<2*p
          · refine ⟨ze _ _ (by dsimp [zc];split_ifs<;>omega) (by dsimp [zc];split_ifs<;>omega) (by simp [zc,show ¬ j< p by omega,nML hl,show ¬ j+1< p by omega];omega),?_⟩
            have:=h2 (2*(2*p-1-(j+1))+3) (by omega)
            simp only [nML (by omega:2*(2*p-1-(j+1))+3+2<2*q)] at this
            have zf:2*(2*p-1-(j+1))+3+2=2*(2*p-1-j)+3:=by omega
            simp only [zf] at this;simpa [zc,show ¬ j< p by omega,nML hl,show ¬ j+1< p by omega] using fun hh=>this (aS hh)
          · have y:j=2*p-1:=by omega
            subst y;refine ⟨ze _ _ (by dsimp [zc];split_ifs<;>omega) (by dsimp [zc];split_ifs<;>omega) (by simp [zc,show 0< p by omega,show ¬ 2*p-1< p by omega,show (2*p-1+1)%(2*p)=0 by rw [show 2*p-1+1=2*p by omega,nMS]] <;> omega),?_⟩
            have:=h3 0 (by omega)
            simp only [nML (by omega:0+3<2*q)] at this
            simpa [zc,show 0< p by omega,show ¬ 2*p-1< p by omega,show (2*p-1+1)%(2*p)=0 by rw [show 2*p-1+1=2*p by omega,nMS]] using fun hh=>this (aS hh)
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
         (fun ⟨C',hC',hCl'⟩=>(⟨C',by rwa [compl_compl] at hC',hCl'⟩:∃ C':List V,IC G C'∧C'.length=2*q)))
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
        · rw [compl_compl] at h3;exact Or.inl h3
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
 have g:slots.length=cs.length+1:=by simp [slots,lDr];omega
 have k:=nI d
 have m:slots.Nodup:=by
  have o:(cs.drop 1).Nodup:=d.sublist (dSb 1 cs);have q:cs[0]∉cs.drop 1:=fun h=>by
   obtain ⟨j,hj,heq⟩:=gOM h;rw [gDr] at heq
   have:=cFV (k (a₁:=⟨1+j,by simp [lDr] at hj;omega⟩) (a₂:=⟨0,by omega⟩) heq);dsimp at this;omega
  have u:e≠cs[0]:=fun h=>f (h▸gM _)
  refine nAp.mpr ⟨o,by simp [u],fun a ha b hb=>?_⟩
  simp at hb;rcases hb with rfl|rfl
  · exact fun he=>f (he▸mOD ha)
  · exact fun he=>q (he▸ha)
 have v:∀ i j (hi:i< cs.length) (hj:j< cs.length),i≠j→ cs[i]'hi≠cs[j]'hj:=
  fun i j hi hj h he=>h (cFV (k (a₁:=⟨i,hi⟩) (a₂:=⟨j,hj⟩) he))
 refine ⟨g,m,?_,?_,?_⟩
 · dsimp [slots];rw [gAL (by simp [lDr];omega),gDr]
   exact v 1 0 (by omega) (by omega) (by omega)
 · intro r hr
   by_cases hlt:r+1< cs.length-1
   · dsimp [slots];rw [gAL (by simp [lDr];omega),gDr]
     exact ⟨v (1+(r+1)) r (by omega) (by omega) (by omega),
         v (1+(r+1)) (r+1) (by omega) hr (by omega)⟩
   · have w:r=cs.length-2:=by omega
     dsimp [slots];rw [gAR (by simp [lDr];omega)]
     simp [lDr,show r+1-(cs.length-1)=0 by omega,gCZ]
     exact ⟨fun h=>f (h▸gM _),fun h=>f (h▸gM _)⟩
 · dsimp [slots];rw [gAR (by simp [lDr])]
   simp [lDr,show cs.length-(cs.length-1)=1 by omega,gCS,gCZ]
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
   · rw [if_pos h1];simp only [nCs] at h ⊢
     exact ⟨fun hm=>by simp at hm;exact hm.elim (fun he=>h.1 (by simp [he])) h.2.1,fun hm=>h.1 (by simp [hm]),h.2.2⟩
   · rw [if_neg h1];exact h
lemma sHM {V:Type*} (l:List V) (c:Option V) (s:Bool) (x:V):
  x∈swH l c s↔x∈l:=by
 cases l with
 | nil=>rfl
 | cons a t=>cases t with
  | nil=>rfl
  | cons b r=>dsimp only [swH];split_ifs<;>simp [mCs]<;>tauto
lemma sHF {V:Type*} {l:List V} (h:l.Nodup) (c:Option V) (s:Bool)
  (h2:2≤(swH l c s).length):
  c≠some ((swH l c s)[if s then 1 else 0]'(by cases s<;>simp<;>omega)):=by
 cases l with
 | nil=>simp [swH] at h2
 | cons a t=>cases t with
  | nil=>simp [swH] at h2
  | cons b r=>
   have d:a≠b:=fun he=>(nCs.mp h).1 (by simp [he])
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
 have m:cs.Nodup:=sHN (nTL k) e true
 have o:∀ x,x∈cs↔x∈k:=fun x=>(sHM _ _ _ x).trans mTL
 have q:∀ (h2:2≤ cs.length),e≠some (cs[1]'(by omega)):=fun h2=>by
  simpa using sHF (nTL k) e true h2
 let v:=swH (U \ k).toList e false
 have z:v.Nodup:=sHN (nTL _) e false
 have za:∀ x,x∈v↔x∈U \ k:=fun x=>(sHM _ _ _ x).trans mTL
 have zb:∀ (h2:2≤ v.length),e≠some (v[0]'(by omega)):=fun h2=>by
  simpa using sHF (nTL _) e false h2
 have zc:∀ a∈cs,a∉v:=fun a ha hu=>
  (sM ((za a).mp hu)).2 ((o a).mp ha)
 have zd:cs.length=k.card:=by
  rw [← tFC m];congr 1;ext x;exact by simpa using o x
 have ze:v.length=(U \ k).card:=by
  rw [← tFC z];congr 1;ext x;exact by simpa using za x
 have zf:cs.length+v.length=U.card:=by
  have zg:k⊆U:=fSb _ U
  rw [zd,ze,cSd zg];have:k.card≤U.card:=cLE zg;omega
 let blk:V→List V:=fun c=>(D.filter fun y=>f y=some c).toList
 let zh:List V:=(D.filter fun y=>f y∉k.image some).toList
 have zi:∀ c,(blk c).Nodup:=fun c=>nTL _
 have zj:∀ c∈cs,0<(blk c).length:=fun c hc=>by
  obtain ⟨y,hyD,hyf⟩:=(fM ((o c).mp hc)).2
  have:0<(D.filter fun y=>f y=some c).card:=cPs.mpr ⟨y,mF.mpr ⟨hyD,hyf⟩⟩
  simpa [blk] using this
 have zk:(cs.flatMap blk).length+zh.length=D.card:=by
  have h1:(cs.flatMap blk).length=∑ c∈k,(D.filter fun y=>f y=some c).card:=by
   have:∀ (l:List V),l.Nodup→(l.flatMap blk).length=∑ c∈l.toFinset,(D.filter fun y=>f y=some c).card:=by
    intro l;induction l with
    | nil=>intro _;simp
    | cons c l ih=>
     intro hnd;rw [fMC,lAp,List.toFinset_cons,
      sum_insert (by simpa using (nCs.mp hnd).1),ih (nCs.mp hnd).2]
     simp [blk]
   have zl:cs.toFinset=k:=by ext x;simpa using o x
   rw [← zl];exact this cs m
  rw [h1];have h2:∑ c∈k,(D.filter fun y=>f y=some c).card=(D.filter fun y=>f y∈k.image some).card:=by
   have zm:k.biUnion (fun c=>D.filter fun y=>f y=some c)=D.filter fun y=>f y∈k.image some:=by
    ext y;simp [mBU,mF,mI];tauto
   rw [← zm,cBU]
   intro a _ b _ hab;exact dL.mpr fun y h1 h2=>
    hab (oSI ((fM h1).2.symm.trans (fM h2).2))
  rw [h2];simp only [zh,lTL];have zn:Disjoint (D.filter fun y=>f y∈k.image some) (D.filter fun y=>f y∉k.image some):=
   dL.mpr fun y h1 h2=>(fM h2).2 (fM h1).2
  rw [← cUD zn];congr 1;ext y;simp only [mU,mF];tauto
 have zo:(cs.flatMap blk++zh).Nodup:=by
  have zp:(cs.flatMap blk).Nodup:=by
   have:∀ (l:List V),l.Nodup→(l.flatMap blk).Nodup:=fun l=>by
    induction l with
    | nil=>intro _;simp
    | cons c l ih=>
     intro hnd;rw [fMC]
     refine nAp.mpr ⟨zi c,ih (nCs.mp hnd).2,fun a ha b hb he=>?_⟩
     subst he;obtain ⟨c',hc',hbc'⟩:=mem_flatMap.mp hb
     have h1:=(fM (tM ha)).2;have h2:=(fM (tM hbc')).2;exact (nCs.mp hnd).1 ((oSI (h1.symm.trans h2))▸hc')
   exact this cs m
  refine nAp.mpr ⟨zp,nTL _,fun a ha b hb he=>?_⟩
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
     have zu:(ws.take ((blk c).length-1)).length=(blk c).length-1:=by simp [lTk,mEqL zt]
     have zv:(s0::ws.take ((blk c).length-1)++[s1]).Nodup:=by
      have zw:s0≠s1:=fun he=>(nCs.mp hind).1 (by simp [he])
      have zx:s0∉ws.take ((blk c).length-1):=fun h=>hwi s0 (mOT h) (by simp)
      have zy:s1∉ws.take ((blk c).length-1):=fun h=>hwi s1 (mOT h) (by simp)
      refine nAp.mpr ⟨nCs.mpr ⟨zx,hwn.sublist (tSb _ _)⟩,
       nSg s1,fun a ha b hb he=>by simp at hb;subst hb;simp at ha;rcases ha with rfl|h<;>[exact zw he;exact zy (he▸h)]⟩
     refine ⟨by simp [bB],by simp [bB,zu];omega,zv,
      fun u hu=>by simp [bB] at hu;rcases hu with rfl|h|rfl<;>[exact Or.inr (by simp);exact Or.inl (mOT h);exact Or.inr (by simp)],
      fun i hi _ _=>by
       simp [bB,List.append_nil] at hi ⊢;have hf:f ((blk c)[i]'hi)=some c:=(fM (tM (gM hi))).2;rw [hf];constructor<;>intro he<;>have zz:=oSI he
       · cases i with
         | zero=>simp at zz;exact (hne 0 (by simp)).1 zz.symm
         | succ i'=>
          have:(s0::(ws.take ((blk c).length-1)++[s1]))[i' +1]'(by simp [zu];omega)=ws[i']'(by omega):=by
           rw [gCS,gAL (by simp [zu];omega),gTk]
          rw [this] at zz;exact hwne c (by simp) _ (gM _) zz.symm
       · by_cases hl:i+1<(blk c).length
         · rw [gAL (by simp [zu];omega),gTk] at zz;exact hwne c (by simp) _ (gM _) zz.symm
         · have:i=(blk c).length-1:=by omega
           rw [gAR (by simp [zu];omega)] at zz;simp [zu,this] at zz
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
        | cons a as iha=>intro hp';simp only [fMC,lAp,lCs];have:=hp' a (by simp);have:=iha (fun x hx=>hp' x (by simp [hx]));omega
       exact this (c' ::rest') xa
      have xd:(c::c' ::rest').length=(c' ::rest').length+1:=rfl
      omega
     have xe:=ih (ws.drop ((blk c).length-1)) irest (nCs.mp hnd).2 xa
      (by rw [lDr];have xd:(c::c' ::rest').length=(c' ::rest').length+1:=rfl;omega) (by simp at hilen ⊢;omega)
      (fun x hx w hw=>hwne x (by simp [hx]) w (mOD hw))
      (fun r hr=>by have:=hne (r+1) (by simp at hr ⊢;omega);simpa using this)
      (hwn.sublist (dSb _ _)) (nCs.mp hind).2
      (fun w hw hmem=>hwi w (mOD hw) (by simp [hmem]))
     obtain ⟨hds',hus'l,hus'n,hus'm,hus'a⟩:=xe
     have zu:(ws.take ((blk c).length-1)).length=(blk c).length-1:=by simp [lTk,mEqL zt]
     have zv:(s0::(ws.take ((blk c).length-1)++(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2)).Nodup:=by
      have xf:∀ a∈ws.take ((blk c).length-1),a∉(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2:=by
       intro a ha hb
       rcases hus'm a hb with hw|hi
       · have xg:(ws.take ((blk c).length-1)++ws.drop ((blk c).length-1)).Nodup:=by simpa [tAD] using hwn
         exact (nAp.mp xg).2.2 a ha a hw rfl
       · exact hwi a (mOT ha) (by simp [hi])
      have xh:s0∉ws.take ((blk c).length-1)++(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2:=fun h=>by
       rcases mAp.mp h with h1|h2
       · exact hwi s0 (mOT h1) (by simp)
       · rcases hus'm s0 h2 with hw|hi
         · exact hwi s0 (mOD hw) (by simp)
         · exact (nCs.mp hind).1 hi
      exact nCs.mpr ⟨xh,nAp.mpr ⟨hwn.sublist (tSb _ _),hus'n,fun a ha b hb he=>xf a ha (he▸hb)⟩⟩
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
       · exact Or.inl (mOT h1)
       · rcases hus'm u h2 with hw|hi
         · exact Or.inl (mOD hw)
         · exact Or.inr (by simp [hi]),
      fun i hi _ _=>by
       simp [bB,fMC] at hi ⊢;by_cases hlt:i<(blk c).length
       · rw [gAL hlt]
         have hf:f ((blk c)[i]'hlt)=some c:=(fM (tM (gM hlt))).2;rw [hf];constructor<;>intro he<;>have zz:=oSI he
         · cases i with
           | zero=>simp at zz;exact (hne 0 (by simp)).1 zz.symm
           | succ i'=>
            have:(s0::(ws.take ((blk c).length-1)++(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2))[i' +1]'(by simp [zu,hus'l,hds'];omega)=ws[i']'(by omega):=by
             rw [gCS,gAL (by omega),gTk]
            rw [this] at zz;exact hwne c (by simp) _ (gM _) zz.symm
         · by_cases hl:i+1<(blk c).length
           · rw [gAL (by simp [zu];omega),gTk] at zz;exact hwne c (by simp) _ (gM _) zz.symm
           · have xk:i=(blk c).length-1:=by omega
             rw [gAR (by simp [zu];omega)] at zz
             have xl:(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2[i-(ws.take ((blk c).length-1)).length]'(by rw [zu,hus'l,hds'];omega)=irest.head xj:=by
              simp [zu,xk,Nat.sub_self];exact xi xj
             rw [xl,hGE] at zz;exact (hne 0 (by simp)).2 zz.symm
       · rw [gAR (by omega)];rw [hds'] at hi
         have ha:=hus'a (i-(blk c).length) (by rw [hds'];omega) (by rw [hus'l,hds'];omega) (by rw [hus'l,hds'];omega)
         have h1:(s0::(ws.take ((blk c).length-1)++(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2))[i]'(by simp only [lCs,lAp,zu,hus'l,hds'];omega)=
           (bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2[i-(blk c).length]'(by rw [hus'l,hds'];omega):=by
          have xm:0< i:=by omega
          cases i with
          | zero=>omega
          | succ i'=>
           rw [gCS,gAR (by omega)];congr 1;omega
         have h2:(ws.take ((blk c).length-1)++(bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2)[i]'(by simp only [lAp,zu,hus'l,hds'];omega)=
           (bB blk (c' ::rest') (ws.drop ((blk c).length-1)) irest).2[i-(blk c).length+1]'(by rw [hus'l,hds'];omega):=by
          rw [gAR (by omega)];congr 1;omega
         simpa [hds',h1,h2] using ha⟩
 have xn:∀ y∈cs.flatMap blk++zh,y∈D:=fun y hy=>by
  rcases mAp.mp hy with h1|h2
  · obtain ⟨c,_,hc⟩:=mem_flatMap.mp h1;exact (fM (tM hc)).1
  · exact (fM (tM h2)).1
 have xo:∀ y∈zh,∀ u∈U,f y≠some u:=fun y hy u hu he=>
  (fM (tM hy)).2
   (mI.mpr ⟨u,mF.mpr ⟨hu,y,(fM (tM hy)).1,he⟩,he.symm⟩)
 have xp:∀ c∈cs,c∈U:=fun c hc=>(fM ((o c).mp hc)).1
 have xq:∀ u∈v,u∈U:=fun u hu=>(sM ((za u).mp hu)).1
 by_cases hk0:cs.length=0
 · have xr:cs=[]:=eNL hk0
   refine ⟨zh,v,nTL _,z,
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
      have:=j c1 xu;simp [blk,lTL] at zs;omega
     have xx:v.length=D.card:=by omega
     have xy:(blk c1).length+zh.length=D.card:=by simpa [hc1_eq] using zk
     let ds:=blk c1++zh
     let us:=v++[c1];refine ⟨ds,us,by simpa [hc1_eq] using zo,
      nAp.mpr ⟨z,nSg c1,fun a ha b hb=>by simp at hb;subst hb;exact fun he=>zc b xt (he▸ha)⟩,
      by simpa [ds,hc1_eq] using zk,by simp [us,xx,hcard],
      fun y hy=>xn y (by rw [hc1_eq,fMC,List.flatMap_nil,List.append_nil];exact hy),
      fun u hu=>by simp [us] at hu;rcases hu with h|rfl<;>[exact xq u h;exact xu],
      fun _=>by dsimp [us];rw [gAL (by omega)];exact zb (by omega),
      fun i hi _=>by
       dsimp [ds,us] at hi ⊢;rw [lAp] at hi;by_cases h1:i<(blk c1).length
       · rw [gAL h1,gAL (by omega)]
         rw [(fM (tM (gM h1))).2];exact fun he=>zc c1 xt (oSI he▸gM _)
       · rw [gAR (by omega),gAL (by omega)]
         exact xo _ (gM _) _ (xq _ (gM _)),
      fun i hi _=>by
       dsimp [ds,us] at hi ⊢;rw [lAp] at hi;by_cases h1:i<(blk c1).length
       · rw [gAL h1,gAL (by omega)]
         rw [(fM (tM (gM h1))).2];exact fun he=>zc c1 xt (oSI he▸gM _)
       · rw [gAR (by omega)]
         by_cases hl:i+1< v.length
         · rw [gAL hl];exact xo _ (gM _) _ (xq _ (gM _))
         · have:i+1-v.length=0:=by omega
           rw [gAR (by omega)];simp [this,gCZ]
           exact xo _ (gM _) c1 xu⟩
   ·
     have xz:2≤ cs.length:=by omega
     have ya:cs.length≤(cs.flatMap blk).length:=by
      have:∀ (ys:List V),(∀ x∈ys,0<(blk x).length)→ ys.length≤(ys.flatMap blk).length:=fun ys=>by
       induction ys with
       | nil=>intro _;simp
       | cons a as iha=>intro hp';simp only [fMC,lAp,lCs];have:=hp' a (by simp);have:=iha (fun x hx=>hp' x (by simp [hx]));omega
      exact this cs zj
     have yb:(cs.flatMap blk).length≤D.card:=by omega
     have yc:(cs.flatMap blk).length-cs.length+1≤ v.length:=by omega
     obtain ⟨uStar,ws,hws_eq⟩:=eCN (by intro h;simp [h] at yc:v≠[])
     have yd:uStar∉cs:=fun h=>zc uStar h (by simp [hws_eq])
     have ⟨hslen,hsnod,hs0,hs_mid,hslast⟩:=bSA cs m xz uStar yd
     let ye:=(cs.drop 1)++[uStar,cs[0]'(by omega)]
     have yf:ye.length=cs.length+1:=hslen
     have yg:ws.Nodup:=(nCs.mp (hws_eq▸z)).2;have yh:∀ c∈cs,∀ w∈ws,w≠c:=fun c hc w hw he=>
      zc c hc (he▸by simp [hws_eq,hw])
     have yi:∀ w∈ws,w∉ye:=fun w hw hs=>by
      simp [ye,mAp,mCs,nMN,or_false] at hs;rcases hs with h1|rfl|rfl
      · exact yh w (mOTl h1) w hw rfl
      · exact (nCs.mp (hws_eq▸z)).1 hw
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
      (by rw [hws_eq,lCs] at yc;omega) hslen yh yj yg hsnod yi
     let yl:=(bB blk cs ws ye).1;let ym:=(bB blk cs ws ye).2;have yn:yl=cs.flatMap blk:=hds1;have yo:ym.length=yl.length+1:=hus1_l
     have yp:(U \ ym.toFinset).card=zh.length:=by
      have zg:ym.toFinset⊆U:=fun u hu=>by
       rcases hus1_m u (mTF.mp hu) with hw|hs
       · exact xq u (by simp [hws_eq,hw])
       · simp [ye,mAp,mCs,nMN,or_false] at hs
         rcases hs with h1|rfl|rfl<;>[exact xp _ (mOTl h1);exact xq u (by simp [hws_eq]);exact xp _ (gM _)]
      rw [cSd zg,tFC hus1_n,yo,yn];omega
     let yq:=(U \ ym.toFinset).toList
     let ds:=yl++zh
     let us:=ym++yq
     refine ⟨ds,us,by dsimp [ds,yl];rwa [hds1],
      nAp.mpr ⟨hus1_n,nTL _,fun a ha b hb he=>
       (sM (tM (he▸hb))).2 (tP ha)⟩,
      by simp only [ds,lAp,yn];exact zk,
      by simp only [us,yq,lAp,lTL,yo,yp,yn];omega,
      fun y hy=>xn y (by dsimp [ds,yl] at hy;rwa [← hds1]),
      fun u hu=>by
       rcases mAp.mp hu with h1|h2
       · rcases hus1_m u h1 with hw|hs
         · exact xq u (by simp [hws_eq,hw])
         · simp [ye,mAp,mCs,nMN,or_false] at hs
           rcases hs with h'|rfl|rfl<;>[exact xp _ (mOTl h');exact xq u (by simp [hws_eq]);exact xp _ (gM _)]
       · exact (sM (tM h2)).1,
      fun _=>by
       have yr:ym[0]'(by omega)=cs[1]'(by omega):=by
        obtain ⟨a,t,hcs_e⟩:=eCN (by intro h;simp [h] at xz:cs≠[])
        obtain ⟨b,rest,hcs_t⟩:=eCN (by intro h;simp [hcs_e,h] at xz:t≠[])
        dsimp [ym];simp [bB,ye,hcs_e,hcs_t]
       dsimp [us];rw [gAL (by omega),yr];exact q xz,
      fun i hi _=>by
       dsimp [ds,us] at hi ⊢;by_cases h1:i< yl.length
       · rw [gAL h1,gAL (by omega)]
         exact (hus1_a i h1 (by rw [yo];omega) (by rw [yo];omega)).1
       · rw [gAR (by omega)]
         exact xo _ (gM _) _ (by
          by_cases h2:i< ym.length
          · rw [gAL h2]
            rcases hus1_m _ (gM h2) with hw|hs
            · exact xq _ (by simp [hws_eq,hw])
            · simp [ye,mAp,mCs,nMN,or_false] at hs
              rcases hs with h'|he|he<;>[exact xp _ (mOTl h');exact he▸xq _ (by simp [hws_eq]);exact he▸xp _ (gM _)]
          · rw [gAR (by omega)];exact (sM (tM (gM _))).1),
      fun i hi _=>by
       dsimp [ds,us] at hi ⊢;by_cases h1:i< yl.length
       · rw [gAL h1,gAL (by omega)]
         exact (hus1_a i h1 (by rw [yo];omega) (by rw [yo];omega)).2
       · rw [gAR (by omega)]
         exact xo _ (gM _) _ (by
          by_cases h2:i+1< ym.length
          · rw [gAL h2]
            rcases hus1_m _ (gM h2) with hw|hs
            · exact xq _ (by simp [hws_eq,hw])
            · simp [ye,mAp,mCs,nMN,or_false] at hs
              rcases hs with h'|he|he<;>[exact xp _ (mOTl h');exact he▸xq _ (by simp [hws_eq]);exact he▸xp _ (gM _)]
          · rw [gAR (by omega)];exact (sM (tM (gM _))).1)⟩
lemma cFF {V:Type*} (G:sG V) {x:V} {U X':Finset V}
  (d:Disjoint (insert x X') U) (e:x∉X') (k:3≤U.card) (m:X'.card=U.card+1)
  (f:V→Option V) (o:∀ y∈X',∀ u∈U,f y≠some u→G.Adj y u)
  (q:∀ u∈U,G.Adj x u)
  (r:∀ u∈U,(X'.filter fun y=>f y=some u).card≤U.card-1):
  ∃ C:List V,IC G C∧C.length=2*U.card:=by
 obtain ⟨a,ha⟩:=cPs.mp (by omega:0<X'.card)
 have v:∃ b∈X'.erase a,∀ u∈U,¬ (f a=some u∧f b=some u):=by
  cases hfa:f a with
  | none=>
   obtain ⟨b,hb⟩:=cPs.mp (by rw [cEr ha];omega:0<(X'.erase a).card)
   exact ⟨b,hb,fun u _ ⟨h,_⟩=>by simp at h⟩
  | some u0=>
   by_cases hu0:u0∈U
   · have w:0<(X' \ (X'.filter fun y=>f y=some u0)).card:=by
      have:=cSd (fSb (fun y=>f y=some u0) X');have:=r u0 hu0;omega
     obtain ⟨b,hb⟩:=cPs.mp w
     have ⟨hbX,hbf⟩:=sM hb
     exact ⟨b,mE.mpr ⟨fun he=>by subst he;exact hbf (mF.mpr ⟨ha,hfa⟩),hbX⟩,
      fun u _ ⟨h1,h2⟩=>hbf (mF.mpr ⟨hbX,by rw [oSI h1];exact h2⟩)⟩
   · obtain ⟨b,hb⟩:=cPs.mp (by rw [cEr ha];omega:0<(X'.erase a).card)
     exact ⟨b,hb,fun u hu ⟨h,_⟩=>hu0 (oSI h▸hu)⟩
 obtain ⟨b,hb,hab_ne⟩:=v
 obtain ⟨E,hEsub,hEcard⟩:=exS (show U.card-3≤((X'.erase a).erase b).card by
  rw [cEr hb,cEr ha];omega)
 let D:=insert a (insert b E)
 have z:D⊆X':=fun y hy=>by
  simp [D] at hy;rcases hy with rfl|rfl|h'
  · exact ha
  · exact fE hb
  · exact fE (fE (hEsub h'))
 have za:a∉insert b E:=fun h=>by
  rcases mIs.mp h with rfl|h'
  · exact (eM hb).1 rfl
  · exact (eM (fE (hEsub h'))).1 rfl
 have zb:b∉E:=fun h=>(eM (hEsub h)).1 rfl
 have zc:D.card=U.card-1:=by
  rw [cIn za,cIn zb,hEcard];omega
 have zd:∀ u∈U,(D.filter fun y=>f y=some u).card<D.card:=fun u hu=>by
  by_contra hc;have ze:=eSC (fSb (fun y=>f y=some u) D) (by omega)
  have zf:=(fM (ze.symm▸(show a∈D from mIS a (insert b E)))).2
  have zg:=(fM (ze.symm▸(show b∈D from mIO (mIS b E)))).2;exact hab_ne u hu ⟨zf,zg⟩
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
    · exact absurd (hij▸husU _ (gM _)) (dL.mp d (mIS x X'))
    · exact absurd (hij.symm▸z (hdsD _ (gM _))) e
  · simp [h1,h2] at hij;split_ifs at hij
    · exact absurd (hij.symm▸husU _ (gM _)) (dL.mp d (mIS x X'))
    · exact absurd (hij▸z (hdsD _ (gM _))) e
  · simp [h1,h2] at hij
    by_cases p1:i.val%2=1<;>by_cases p2:j.val%2=1
    · simp [p1,p2] at hij
      have:=cFV ((nI husn) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij);dsimp at this;omega
    · simp [p1,p2] at hij
      exact absurd (hij▸husU _ (gM _)) (dL.mp d (mIO (z (hdsD _ (gM _)))))
    · simp [p1,p2] at hij
      exact absurd (hij.symm▸husU _ (gM _)) (dL.mp d (mIO (z (hdsD _ (gM _)))))
    · simp [p1,p2] at hij
      have:=cFV ((nI hdsn) (a₁:=⟨i.val / 2-1,by omega⟩) (a₂:=⟨j.val / 2-1,by omega⟩) hij);dsimp at this;omega
 refine ⟨List.ofFn g,iCF (by omega) g zh fun i hi=>?_,by simp⟩
 dsimp [g];by_cases h0:i=0
 · subst h0;simp [nML (by omega:1<2*U.card),q _ (husU _ (gM _))]
 · by_cases hl:i+1=2*U.card
   · simp [h0,show i%2=1 by omega,hl,nMS]
     exact aS (q _ (husU _ (gM _)))
   · simp only [nML (by omega:i+1<2*U.card)]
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
 obtain ⟨a,ha⟩:=cPs.mp (by omega:0<X'.card)
 have zc:∃ b∈X'.erase a,∀ u∈U,¬ (f a=some u∧f b=some u):=by
  cases hfa:f a with
  | none=>
   obtain ⟨b,hb⟩:=cPs.mp (by rw [cEr ha];omega:0<(X'.erase a).card)
   exact ⟨b,hb,fun u _ ⟨h,_⟩=>by simp at h⟩
  | some u0=>
   by_cases hu0:u0∈U
   · have zd:0<(X' \ (X'.filter fun y=>f y=some u0)).card:=by
      have:=cSd (fSb (fun y=>f y=some u0) X');have:=zb u0 hu0;omega
     obtain ⟨b,hb⟩:=cPs.mp zd
     have ⟨hbX,hbf⟩:=sM hb
     exact ⟨b,mE.mpr ⟨fun he=>by subst he;exact hbf (mF.mpr ⟨ha,hfa⟩),hbX⟩,
      fun u _ ⟨h1,h2⟩=>hbf (mF.mpr ⟨hbX,by rw [oSI h1];exact h2⟩)⟩
   · obtain ⟨b,hb⟩:=cPs.mp (by rw [cEr ha];omega:0<(X'.erase a).card)
     exact ⟨b,hb,fun u hu ⟨h,_⟩=>hu0 (oSI h▸hu)⟩
 obtain ⟨b,hb,hab_ne⟩:=zc
 obtain ⟨E,hEsub,hEcard⟩:=exS (show U.card-3≤((X'.erase a).erase b).card by
  rw [cEr hb,cEr ha];omega)
 let D:=insert a (insert b E)
 have ze:D⊆X':=fun y hy=>by
  simp [D] at hy;rcases hy with rfl|rfl|h'
  · exact ha
  · exact fE hb
  · exact fE (fE (hEsub h'))
 have zf:a∉insert b E:=fun h=>by
  rcases mIs.mp h with rfl|h'
  · exact (eM hb).1 rfl
  · exact (eM (fE (hEsub h'))).1 rfl
 have zg:b∉E:=fun h=>(eM (hEsub h)).1 rfl
 have zh:D.card=U.card-1:=by
  rw [cIn zf,cIn zg,hEcard];omega
 have zi:∀ u∈U,(D.filter fun y=>f y=some u).card<D.card:=fun u hu=>by
  by_contra hc;have zj:=eSC (fSb (fun y=>f y=some u) D) (by omega)
  have zk:a∈D.filter (fun y=>f y=some u):=zj.symm▸mIS a (insert b E)
  have zl:b∈D.filter (fun y=>f y=some u):=zj.symm▸mIO (mIS b E)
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
     have:=cFV ((nI husn) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij);dsimp at this;omega
   · simp [p1,p2] at hij
     exact absurd (hij▸husU _ (gM _)) (dL.mp d (mIO (mIO (mIO (ze (hdsD _ (gM _)))))))
   · simp [p1,p2] at hij
     exact absurd (hij.symm▸husU _ (gM _)) (dL.mp d (mIO (mIO (mIO (ze (hdsD _ (gM _)))))))
   · simp [p1,p2] at hij
     have:=cFV ((nI hdsn) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij);dsimp at this;omega)
  (fun i hi=>by
   by_cases hp:i%2=0
   · simp [hp,show (i+1)%2≠0 by omega,show (i+1) / 2=i / 2 by omega]
     exact aS (r _ (mIO (ze (hdsD _ (gM _)))) _ (husU _ (gM _)) (hav0 (i / 2) (by omega) (by omega)))
   · simp [hp,show (i+1)%2=0 by omega]
     exact r _ (mIO (ze (hdsD _ (gM _)))) _ (husU _ (gM _)) (by simpa [show (i+1) / 2=i / 2+1 by omega] using hav1 (i / 2) (by omega) (by omega)))
 have zo:∀ z∈({x,r1,r2}:Finset V),z∉rest:=fun z hz hm=>by
  obtain ⟨i,rfl⟩:=mFn.mp hm
  simp [mIs,mSg] at hz
  split_ifs at hz
  · rcases hz with h|h|h
    · exact dL.mp d (mIS x _) (h▸husU _ (gM _))
    · exact dL.mp d (mIO (mIS r1 _)) (h▸husU _ (gM _))
    · exact dL.mp d (mIO (mIO (mIS r2 _))) (h▸husU _ (gM _))
  · rcases hz with h|h|h
    · exact m (h▸ze (hdsD _ (gM _)))
    · exact hr1X (h▸ze (hdsD _ (gM _)))
    · exact hr2X (h▸ze (hdsD _ (gM _)))
 have zp:IP G C:=iPC
  (iPC (iPC zn (zo r2 (by simp)) (fun _=>by
   rw [hGE];simp [rest];exact r r2 (mIS r2 X') _ (husU _ (gM _)) (hforb (by omega))))
   (fun h=>by simp at h;rcases h with rfl|h'<;>[exact k rfl;exact zo r1 (by simp) h'])
   (fun _=>za))
  (fun h=>by simp at h;rcases h with rfl|rfl|h'<;>[exact e rfl;exact g rfl;exact zo x (by simp) h'])
  (fun _=>w)
 have zq:C.length=2*U.card+2:=by simp [C,zm];omega
 refine ⟨C,iCP zp (by omega) (by
  have zr:C[C.length-1]'(by omega)=us[U.card-1]'(by omega):=by
   have he:C[C.length-1]'(by omega)=C[(2*U.card-2)+3]'(by omega):=by congr 1;omega
   rw [he];dsimp [C];simp [rest,show (2*U.card-2)%2=0 by omega,show (2*U.card-2) / 2=U.card-1 by omega]
  rw [zr];exact aS (v _ (husU _ (gM _)))),zq⟩
set_option maxHeartbeats 800000 in
lemma rEC_core {V:Type*} [Fintype V] {q L:ℕ} (e:3≤ q) (o:2*q-2≤L) (v:L≤2*q-1)
  (hN:fCd V=3*q+1) (H:sG V) (C:List V) (hC:IC H C) (za:C.length=L)
  (zb:∀ t,L< t→¬ ∃ C',IC H C'∧C'.length=t)
  (zc:∀ t,2*q≤ t→¬ ∃ C',IC Hᶜ C'∧C'.length=t):False:=by
 let zd:=C.toFinset
 have ze:zd.card=L:=by rw [tFC hC.2.1,za]
 let X:=univ \ zd
 have zf:X.card=3*q+1-L:=by rw [cSd (sUv _),cUv,hN,ze]
 have zg:∀ (C':List V) (xe:IC H C') (xf:C'.length=L),(∀ z,z∈C'↔z∈C)→
   ∀ y∈X,∀ i (hi:i<L),¬ (H.Adj y (C'[i]'(by omega))∧H.Adj y (C'[(i+1)%L]'(by rw [xf];exact nLt _ (by omega)))):=by
  intro C' xe xf xg y hy i hi ⟨h1,h2⟩
  obtain ⟨Cy,hCy,hCyl⟩:=cIA xe (iPS y) (by simp) (a:=(i+1)%L) (b:=i) (by rw [xf];exact nLt _ (by omega)) (by omega)
   (by intro he;exact (lt_or_eq_of_le (show i+1≤L by omega)).elim (fun h=>by rw [nML h] at he;omega) (fun h=>by rw [h,nMS] at he;omega))
   (fun z hz hm=>by simp at hz;subst hz;exact (sM hy).2 (tP ((xg z).mp hm)))
   (aS h1) h2
  have hd:(i+C'.length-(i+1)%L)%C'.length=L-1:=by
   rw [xf];by_cases hl:i+1=L
   · rw [hl,nMS,Nat.sub_zero,show i+L=(L-1)+L by omega,nAR,nML (by omega)]
   · rw [nML (by omega:i+1<L),show i+L-(i+1)=L-1 by omega,nML (by omega)]
  exact zb (L+1) (by omega) ⟨Cy,hCy,by rw [hCyl,hd];simp;omega⟩
 have zh:∀ x∈X,dIn H zd x≤ q-1:=fun x hx=>by
  let zi:=(univ:Finset (Fin L)).filter fun i=>H.Adj x (C[i.val]'(by omega))
  have zj:dIn H zd x=zi.card:=by
   have zk:zi.image (fun i=>C[i.val]'(by omega))=zd.filter (H.Adj x):=by
    ext w;simp [zi,mI,mF,mUv,true_and,zd,mTF]
    exact ⟨fun ⟨i,ha,he⟩=>he▸⟨gM _,ha⟩,fun ⟨hw,ha⟩=>by obtain ⟨i,hi,rfl⟩:=gOM hw;exact ⟨⟨i,by omega⟩,ha,rfl⟩⟩
   rw [dIn,← zk,cII];intro i j he;ext
   exact Fin.mk.inj ((nI hC.2.1) (a₁:=⟨i.val,by omega⟩) (a₂:=⟨j.val,by omega⟩) he)
  let sh:=zi.image fun i:Fin L=>(⟨(i.val+1)%L,nLt _ (by omega)⟩:Fin L)
  have hd:Disjoint zi sh:=dL.mpr fun j h1 h2=>by
   obtain ⟨i,hi,hji⟩:=mI.mp h2
   exact zg C hC za (fun _=>Iff.rfl) x hx i.val i.isLt ⟨(fM hi).2,by simpa [← cFV hji] using (fM h1).2⟩
  have zl:sh.card=zi.card:=cII _ fun i j he=>by
   have hv:=cFV he;dsimp at hv;ext;by_cases hi:i.val+1<L<;>by_cases hj:j.val+1<L<;>[rw [nML hi,nML hj] at hv;rw [nML hi,show j.val+1=L by omega,nMS] at hv;rw [show i.val+1=L by omega,nMS,nML hj] at hv;rw [show i.val+1=L by omega,show j.val+1=L by omega] at hv]<;>omega
  have zm:(zi∪sh).card≤L:=by simpa using cLU (zi∪sh)
  rw [cUD hd,zl] at zm;omega
 have zn:∃ x∈X,dIn H zd x=q-1:=by
  by_contra hall;push Not at hall
  obtain ⟨A,hAs,hAc⟩:=exS (show q≤X.card by omega)
  obtain ⟨Cy,hCy,hCyl,_⟩:=jBC Hᶜ A zd (L-(q-2))
   (dL.mpr fun a ha hb=>(sM (hAs ha)).2 hb) (by omega) (by omega) (by omega)
   (fun a ha=>by have:=dCN H zd (fun h=>(sM (hAs ha)).2 h);have:=zh a (hAs ha);have:=hall a (hAs ha);omega)
  exact zc (2*q) le_rfl ⟨Cy,hCy,by omega⟩
 obtain ⟨x,hxX,hxd⟩:=zn
 have zo:x∉C:=fun h=>(sM hxX).2 (tP h)
 let I:Finset (Fin L):=univ.filter fun i=>H.Adj x (C[i.val]'(by omega))
 have zp:I.card=q-1:=by
  have zk:I.image (fun i=>C[i.val]'(by omega))=zd.filter (H.Adj x):=by
   ext w;simp [I,mI,mF,mUv,true_and,zd,mTF]
   exact ⟨fun ⟨i,ha,he⟩=>he▸⟨gM _,ha⟩,fun ⟨hw,ha⟩=>by obtain ⟨i,hi,rfl⟩:=gOM hw;exact ⟨⟨i,by omega⟩,ha,rfl⟩⟩
  have hc:=hxd;rw [dIn,← zk,cII] at hc
  · exact hc
  · intro i j he;ext;exact Fin.mk.inj ((nI hC.2.1) (a₁:=⟨i.val,by omega⟩) (a₂:=⟨j.val,by omega⟩) he)
 let zq:Finset (Fin L):=I∪I.image fun i=>(⟨(i.val+1)%L,nLt _ (by omega)⟩:Fin L)
 have zr:zq.card=2*q-2:=by
  have hd:Disjoint I (I.image fun i:Fin L=>(⟨(i.val+1)%L,nLt _ (by omega)⟩:Fin L)):=
   dL.mpr fun j h1 h2=>by obtain ⟨i,hi,hji⟩:=mI.mp h2;exact zg C hC za (fun _=>Iff.rfl) x hxX i.val i.isLt ⟨(fM hi).2,by simpa [← cFV hji] using (fM h1).2⟩
  rw [cUD hd,cII];· omega
  · intro i j he;have hv:=cFV he;dsimp at hv;ext;by_cases hi:i.val+1<L<;>by_cases hj:j.val+1<L<;>[rw [nML hi,nML hj] at hv;rw [nML hi,show j.val+1=L by omega,nMS] at hv;rw [show i.val+1=L by omega,nMS,nML hj] at hv;rw [show i.val+1=L by omega,show j.val+1=L by omega] at hv]<;>omega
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
      · obtain ⟨i,hi,he⟩:=mI.mp h2;have hv:=cFV he;dsimp at hv
        have zw:(r+L-1)%L=(r%L+L-1)%L:=by rw [show r+L-1=r+(L-1) by omega,show r%L+L-1=r%L+(L-1) by omega,nMM]
        have zx:i.val=(r+L-1)%L:=by
         rw [zw];have zy:r%L<L:=nLt _ (by omega)
         by_cases hi1:i.val+1<L
         · rw [nML hi1] at hv
           by_cases hr0:r%L=0
           · rw [hr0] at hv ⊢;simp [nML (by omega:L-1<L)] at *
           · rw [show r%L+L-1=(r%L-1)+L by omega,nAR,nML (by omega)];omega
         · rw [show i.val+1=L by omega,nMS] at hv
           by_cases hr0:r%L=0
           · rw [hr0,Nat.zero_add,nML (by omega)];omega
           · rw [show r%L+L-1=(r%L-1)+L by omega,nAR,nML (by omega)];omega
        have:i=⟨(r+L-1)%L,nLt _ (by omega)⟩:=Fin.ext zx
        exact absurd (this▸hi) hnlast
     exact ⟨by simpa using h0,fun h1=>zg C hC za (fun _=>Iff.rfl) x hxX (r%L) (nLt _ (by omega)) ⟨h0,by simpa [nAdM,nMdM] using h1⟩⟩
    | succ k ihk=>
     intro hk;have ⟨_,hprev⟩:=ihk (by omega)
     have h0:H.Adj x (C[(r+2*(k+1))%L]'(by rw [za];exact nLt _ (by omega))):=by
      rcases mU.mp (show (⟨(r+2*(k+1))%L,nLt _ (by omega)⟩:Fin L)∈I∪I.image (fun i=>(⟨(i.val+1)%L,nLt _ (by omega)⟩:Fin L)) from hmem (k+1) hk) with h1|h2
      · exact (fM h1).2
      · obtain ⟨i,hi,he⟩:=mI.mp h2;have hv:=cFV he;dsimp at hv
        have h1:(r+2*(k+1))%L=((r+2*k+1)%L+1)%L:=by rw [nMM];exact congrArg (·%L) (by omega)
        rw [h1] at hv;have:i.val=(r+2*k+1)%L:=by have zy:(r+2*k+1)%L<L:=nLt _ (by omega);by_cases hi:i.val+1<L<;>by_cases hr:(r+2*k+1)%L+1<L<;>[rw [nML hi,nML hr] at hv;rw [nML hi,show (r+2*k+1)%L+1=L by omega,nMS] at hv;rw [show i.val+1=L by omega,nMS,nML hr] at hv;rw [show i.val+1=L by omega,show (r+2*k+1)%L+1=L by omega] at hv]<;>omega
        exact (hprev (by simpa only [this] using (fM hi).2)).elim
     exact ⟨h0,fun h1=>zg C hC za (fun _=>Iff.rfl) x hxX ((r+2*(k+1))%L) (nLt _ (by omega)) ⟨h0,by simpa [nAdM,nMdM] using h1⟩⟩
   exact fun hk=>(zu k hk).1
  by_cases hLo:L=2*q-1
  · obtain ⟨s,hs⟩:=cPs.mp (by have:=cSd (sUv zq);simp at this;omega:0<(univ \ zq).card)
    have zz:s∉zq:=(sM hs).2;refine ⟨s.val+1,zt (s.val+1) (fun k hk=>by
     by_contra hc;have xa:zq⊆(univ.erase s).erase ⟨(s.val+1+2*k)%L,nLt _ (by omega)⟩:=fun a ha=>
      mE.mpr ⟨fun h=>hc (h▸ha),mE.mpr ⟨fun h=>zz (h▸ha),mUv _⟩⟩
     have xb:(⟨(s.val+1+2*k)%L,nLt _ (by omega)⟩:Fin L)≠s:=fun h=>by
      have:=cFV h;dsimp at this;exact (lt_or_ge (s.val+1+2*k) L).elim (fun h1=>by rw [nML h1] at this;omega) (fun h1=>by rw [nSM h1,nML (by omega)] at this;omega)
     have:=cLE xa;rw [cEr (mE.mpr ⟨xb,mUv _⟩),cEr (mUv _)] at this;simp at this;omega)
     (fun h=>by have xc:(⟨(s.val+1+L-1)%L,nLt _ (by omega)⟩:Fin L)=s:=Fin.ext (by dsimp;rw [show s.val+1+L-1=s.val+L by omega,nAR,nML s.isLt]);exact zz (mUL _ (xc▸h)))⟩
  · have xd:zq=univ:=eq_univ_of_card zq (by simp [zr];omega)
    obtain ⟨i0,hi0⟩:=cPs.mp (by omega:0<I.card)
    exact ⟨i0.val,zt i0.val (fun _ _=>xd.symm▸mUv _) (fun hlast=>
     zg C hC za (fun _=>Iff.rfl) x hxX ((i0.val+L-1)%L) (nLt _ (by omega))
      ⟨(fM hlast).2,by simpa [show ((i0.val+L-1)%L+1)%L=i0.val by rw [nMM,show i0.val+L-1+1=i0.val+L by omega,nAR,nML i0.isLt]] using (fM hi0).2⟩)⟩
 obtain ⟨rot,hrot⟩:=zs
 let C':=C.drop (rot%C.length)++C.take (rot%C.length);have xe:IC H C':=iCR hC rot
 have xf:C'.length=L:=by dsimp [C'];simp [lAp,lDr,lTk];omega
 have xg:=iCMR (l:=C) rot
 have xh:=nI xe.2.1;have xi:∀ j (hj:j< q-1),H.Adj x (C'[2*j]'(by omega)):=fun j hj=>by
  dsimp [C'];rw [iCGR _ _ (by omega) (by omega)];simpa only [za] using hrot j hj
 have xj:=zg C' xe xf xg
 have xk:∀ y∈X,y∉C':=fun y hy hm=>(sM hy).2 (tP ((xg y).mp hm))
 let U:Finset V:=(univ:Finset (Fin (q-1))).image fun j=>C'[2*j.val+1]'(by omega)
 have xl:U.card=q-1:=by
  rw [cII];· simp
  · intro a b he;ext;have:=cFV (xh (a₁:=⟨2*a.val+1,by omega⟩) (a₂:=⟨2*b.val+1,by omega⟩) he);dsimp at this;omega
 have xm:U⊆zd:=fun u hu=>by obtain ⟨j,_,rfl⟩:=mI.mp hu;exact tP ((xg _).mp (gM _))
 have xn:∀ a b (ha:a< q-1) (hb:b< q-1),a≠b→Hᶜ.Adj (C'[2*a+1]'(by omega)) (C'[2*b+1]'(by omega)):=by
  intro a b ha hb hab
  have xo:C'[2*a+1]'(by omega)≠C'[2*b+1]'(by omega):=fun h=>hab (by have:=cFV (xh (a₁:=⟨2*a+1,by omega⟩) (a₂:=⟨2*b+1,by omega⟩) h);dsimp at this;omega)
  refine ⟨xo,fun wa=>?_⟩
  have hc:∀ a' b' (wa:a'< q-1) (hb':b'< q-1),a'< b'→H.Adj (C'[2*a' +1]'(by omega)) (C'[2*b' +1]'(by omega))→False:=fun a' b' wa hb' hlt hadj=>by
   obtain ⟨Cy,hCy,hCyl⟩:=cCA (M:=[]) xe iPNl (a:=2*a') (b:=2*b') (by omega) (by omega)
    (xk x hxX) (by simp) (by simp) (xi a' wa) (xi b' hb')
    (fun _=>by simpa [xf,nML (by omega:2*b' +1<L)] using aS hadj)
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
    (fun _=>by simpa [xf,nML (by omega:2*b' +1<L)] using aS hb1)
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
  exact ⟨fun h=>zo ((xg x).mp (h▸gM _)),fun ha=>xj x hxX (2*j.val) (by omega) ⟨xi j.val j.isLt,by simpa only [nML (by omega:2*j.val+1<L)] using ha⟩⟩
 let XR:=(X.erase x).filter (Hᶜ.Adj x);let XB:=(X.erase x).filter (H.Adj x);have xt:XR∪XB=X.erase x:=by
  ext y;simp [XR,XB,mU,mF,cpAd]
  exact ⟨fun h=>h.elim And.left And.left,fun hy=>if ha:H.Adj x y then Or.inr ⟨hy,ha⟩ else Or.inl ⟨hy,Ne.symm hy.1,ha⟩⟩
 have xu:∀ y∈XB,∀ u∈U,Hᶜ.Adj y u:=fun y hy u hu=>by
  obtain ⟨vp,vq⟩:=fM hy;obtain ⟨j,_,rfl⟩:=mI.mp hu
  refine ⟨fun h=>(sM (fE vp)).2 (tP ((xg _).mp (h▸gM _))),fun wg=>?_⟩
  obtain ⟨Cy,hCy,hCyl⟩:=cIA xe (iPC (iPS y) (by simp [(eM vp).1.symm]) (fun _=>vq)) (by simp)
   (a:=2*j.val+1) (b:=2*j.val) (by omega) (by omega) (by omega)
   (fun z hz=>by simp at hz;rcases hz with rfl|rfl<;>[exact zo ∘ (xg _).mp;exact xk _ (fE vp)])
   (aS (xi j.val j.isLt)) wg
  have hd:(2*j.val+C'.length-(2*j.val+1))%C'.length=L-1:=by
   rw [xf,show 2*j.val+L-(2*j.val+1)=L-1 by omega,nML (by omega)]
  exact zb (L+2) (by omega) ⟨Cy,hCy,by rw [hCyl,hd];simp;omega⟩
 by_cases hLo:L=2*q-1
 · let T:=insert (C'[2*q-2]'(by omega)) U
   have xv:C'[2*q-2]'(by omega)∉U:=fun h=>by obtain ⟨j,_,he⟩:=mI.mp h;have:=cFV (xh (a₁:=⟨2*j.val+1,by omega⟩) (a₂:=⟨2*q-2,by omega⟩) he);dsimp at this;omega
   have xw:T.card=q:=by rw [cIn xv,xl];omega
   have xx:T⊆zd:=iSb (tP ((xg _).mp (gM _))) xm
   have xy:∀ y∈X.erase x,∀ t1∈T,∀ t2∈T,t1≠t2→¬ (H.Adj y t1∧H.Adj y t2):=fun y hy t1 ht1 t2 ht2 xo ⟨h1,h2⟩=>by
    have xz:∀ a (ha:a< q-2),¬ (H.Adj y (C'[2*q-2]'(by omega))∧H.Adj y (C'[2*a+1]'(by omega))):=fun a ha ⟨ha1,ha2⟩=>by
     obtain ⟨Cy,hCy,hCyl⟩:=cCA (M:=[x]) xe (iPS x) (a:=2*a+1) (b:=2*q-2) (by omega) (by omega)
      (xk y (fE hy)) (by simp [(eM hy).1]) (fun z hz=>by simp at hz;subst hz;exact xk z hxX)
      ha2 ha1 (fun h=>by simp at h)
      (fun _=>by simpa [xf,show (2*q-2+1)%L=0 by rw [show 2*q-2+1=L by omega,nMS]] using aS (xi 0 (by omega)))
      (fun _=>by simpa [show 2*(a+1)=2*a+2 by omega] using xi (a+1) (by omega))
     exact zb (L+2) (by omega) ⟨Cy,hCy,by simp [xf] at hCyl;omega⟩
    rcases mIs.mp ht1 with rfl|h1U<;>rcases mIs.mp ht2 with rfl|h2U
    · exact xo rfl
    · obtain ⟨a,_,rfl⟩:=mI.mp h2U
      by_cases hl:a.val=q-2
      · exact xj y (fE hy) (2*q-3) (by omega) ⟨by simpa [show 2*a.val+1=2*q-3 by omega] using h2,by simpa only [show 2*q-3+1=2*q-2 by omega,nML (by omega:2*q-2<L)] using h1⟩
      · exact xz a.val (by omega) ⟨h1,h2⟩
    · obtain ⟨a,_,rfl⟩:=mI.mp h1U
      by_cases hl:a.val=q-2
      · exact xj y (fE hy) (2*q-3) (by omega) ⟨by simpa [show 2*a.val+1=2*q-3 by omega] using h1,by simpa only [show 2*q-3+1=2*q-2 by omega,nML (by omega:2*q-2<L)] using h2⟩
      · exact xz a.val (by omega) ⟨h2,h1⟩
    · obtain ⟨a,_,rfl⟩:=mI.mp h1U;obtain ⟨b,_,rfl⟩:=mI.mp h2U
      exact xp y hy a.val b.val a.isLt b.isLt (fun h=>xo (by simp [h])) ⟨h1,h2⟩
   let fT:V→Option V:=fun y=>if h:∃ t∈T,H.Adj y t then some h.choose else none
   have ya:∀ y∈X.erase x,∀ t∈T,fT y≠some t→Hᶜ.Adj y t:=fun y hy t ht xo=>by
    refine ⟨fun he=>(sM (fE hy)).2 (he▸xx ht),fun ha=>?_⟩
    have xr:∃ t'∈T,H.Adj y t':=⟨t,ht,ha⟩
    have xc:xr.choose=t:=by by_contra h';exact xy y hy xr.choose xr.choose_spec.1 t ht h' ⟨xr.choose_spec.2,ha⟩
    exact xo (by simp [fT,xr,xc])
   have yb:∀ t∈T,Hᶜ.Adj x t:=fun t ht=>(mIs.mp ht).elim
    (fun he=>he▸⟨fun h=>zo ((xg x).mp (h▸gM _)),fun ha=>xj x hxX (2*q-2) (by omega) ⟨ha,by simpa only [show (2*q-2+1)%L=0 by rw [show 2*q-2+1=L by omega,nMS]] using xi 0 (by omega)⟩⟩)
    (xs t)
   by_cases hbig:∃ t0∈T,q≤((X.erase x).filter fun y=>fT y=some t0).card
   · obtain ⟨t0,ht0,hfib⟩:=hbig
     let F0:=(X.erase x).filter fun y=>fT y=some t0
     have yc:F0⊆XR:=fun y hy=>by
      have ⟨vp,hyf⟩:=fM hy
      refine mF.mpr ⟨vp,(eM vp).1.symm,fun vq=>?_⟩
      have xr:∃ t'∈T,H.Adj y t':=by by_contra hc;simp [fT,hc] at hyf
      have yd:H.Adj y t0:=by simp [fT,xr,Option.some.injEq] at hyf;rw [← hyf];exact xr.choose_spec.2
      rcases mIs.mp ht0 with rfl|htU
      · obtain ⟨Cy,hCy,hCyl⟩:=cIA xe (iPC (iPS x) (by simp [(eM vp).1]) (fun _=>aS vq)) (by simp)
         (a:=0) (b:=2*q-2) (by omega) (by omega) (by omega)
         (fun z hz=>by simp at hz;rcases hz with rfl|rfl<;>[exact xk _ (fE vp);exact zo ∘ (xg _).mp])
         (aS yd) (xi 0 (by omega))
        have hd:(2*q-2+C'.length-0)%C'.length=L-1:=by rw [xf,Nat.sub_zero,show 2*q-2+L=(L-1)+L by omega,nAR,nML (by omega)]
        exact zb (L+2) (by omega) ⟨Cy,hCy,by rw [hCyl,hd];simp;omega⟩
      · exact (xu y (mF.mpr ⟨vp,vq⟩) t0 htU).2 yd
     have ye:∃ tl∈T.erase t0,Hᶜ.Adj t0 tl:=by
      rcases mIs.mp ht0 with rfl|htU
      · have xo:C'[2*q-2]'(by omega)≠C'[1]'(by omega):=fun h=>by have:=cFV (xh (a₁:=⟨2*q-2,by omega⟩) (a₂:=⟨1,by omega⟩) h);dsimp at this;omega
        refine ⟨C'[1]'(by omega),mE.mpr ⟨xo.symm,mIO (mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩)⟩,⟨xo,fun ha=>?_⟩⟩
        let yf:=(C'.drop 2).reverse
        have yg:yf.length=L-2:=by simp [yf,lDr,xf]
        have yh:∀ k (hk:k<2),C'[k]'(by omega)∉yf:=fun k hk hm=>by
         obtain ⟨j,hj,he⟩:=gOM (mRv.mp hm);rw [gDr] at he
         have:=cFV (xh (a₁:=⟨2+j,by simp [lDr] at hj;omega⟩) (a₂:=⟨k,by omega⟩) he);dsimp at this;omega
        let Cy:=x::C'[0]'(by omega)::C'[1]'(by omega)::yf
        have yi:IP H Cy:=iPC
         (iPC (iPC (iPR (iPDr (by simpa using iPCT xe le_rfl) 2))
          (yh 1 (by omega)) (fun _=>by rw [hGE];dsimp [yf];rw [gRv];simp [lDr,gDr,xf];exact aS (by convert ha using 2;congr 1;omega)))
          (fun h=>by simp at h;rcases h with he|hm<;>[exact absurd (cFV (xh (a₁:=⟨0,by omega⟩) (a₂:=⟨1,by omega⟩) he)) (by dsimp;omega);exact yh 0 (by omega) hm])
          (fun _=>by simpa [xf,nML (by omega:1<L)] using xe.2.2 0 (by omega)))
         (fun h=>by simp at h;rcases h with he|he|hm<;>[exact xk x hxX (he▸gM _);exact xk x hxX (he▸gM _);exact xk x hxX (mOD (mRv.mp hm))])
         (fun _=>xi 0 (by omega))
        exact zb (L+1) (by omega) ⟨Cy,iCP yi (by simp [Cy,yg]) (by
         rw [show Cy[Cy.length-1]'(by simp [Cy,yg])=C'[2]'(by omega) by
          have he:Cy[Cy.length-1]'(by simp [Cy,yg])=Cy[(L-3)+3]'(by simp [Cy,yg];omega):=by congr 1;simp [Cy,yg];omega
          rw [he];dsimp [Cy,yf];rw [gRv];simp [lDr,gDr,xf];congr 1;omega]
         exact aS (xi 1 (by omega))),by simp [Cy,yg];omega⟩
      · obtain ⟨a,_,rfl⟩:=mI.mp htU
        let b:Fin (q-1):=⟨if a.val=0 then 1 else 0,by split_ifs<;>omega⟩
        have yj:=xn a.val b.val a.isLt b.isLt (by dsimp [b];split_ifs<;>omega)
        exact ⟨C'[2*b.val+1]'(by omega),mE.mpr ⟨yj.1.symm,mIO (mI.mpr ⟨b,mUv _,rfl⟩)⟩,yj⟩
     obtain ⟨tl,htl_m,ht0_tl⟩:=ye
     let yk:=(T.erase t0).erase tl
     have yl:yk.card=q-2:=by rw [cEr htl_m,cEr ht0,xw];omega
     obtain ⟨Rset,hRs,hRc⟩:=exS (show q-1≤F0.card by dsimp [F0];omega)
     let rL:=Rset.toList;let tL:=yk.toList
     have ym:rL.length=q-1:=by simp [rL,hRc]
     have yn:tL.length=q-2:=by simp [tL,yl]
     have yo:∀ r∈Rset,∀ t∈T.erase t0,Hᶜ.Adj r t:=fun r hr t ht=>
      ya r (fM (hRs hr)).1 t (fE ht) (by rw [(fM (hRs hr)).2];exact fun h=>(eM ht).1 (oSI h).symm)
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
       · have:=cFV ((nI (show rL.Nodup from nTL Rset)) (a₁:=⟨a.val / 2-1,by omega⟩) (a₂:=⟨b.val / 2-1,by omega⟩) he');dsimp at this;omega
       · exact yr _ (fE (fE (yq _ (by omega)))) _ (fE (yp _ (by omega))) he'.symm
       · exact (eM (yq (a.val / 2-1) (by omega))).1 he'
       · exact yr _ (fE (fE (yq _ (by omega)))) _ (fE (yp _ (by omega))) he'
       · have:=cFV ((nI (show tL.Nodup from nTL yk)) (a₁:=⟨a.val / 2-1,by omega⟩) (a₂:=⟨b.val / 2-1,by omega⟩) he');dsimp at this;omega
      exact (lt_trichotomy i.val j.val).elim (fun h=>(hp i j h he).elim) (fun h=>h.elim Fin.ext (fun h'=>(hp j i h' he.symm).elim))
     exact zc (2*q) le_rfl ⟨List.ofFn g,iCF (by omega) g ys (fun i hi=>by
      dsimp [g];by_cases h0:i=0
      · subst h0;simp [nML (by omega:1<2*q),aS (yb t0 ht0)]
      by_cases h1:i=1
      · subst h1;simp [nML (by omega:2<2*q),show 2≠2*q-1 by omega];exact (fM (yc (hRs (tM (gM _))))).2
      by_cases hl1:i=2*q-2
      · subst hl1;simp [show 2*q-2≠0 by omega,show 2*q-2≠1 by omega,show 2*q-2≠2*q-1 by omega,show (2*q-2)%2=0 by omega,nML (by omega:2*q-2+1<2*q),show 2*q-2+1=2*q-1 by omega,show 2*q-1≠0 by omega,show q≠1 by omega];exact yo _ (tM (gM _)) tl htl_m
      by_cases hl:i=2*q-1
      · subst hl;simp [show 2*q-1≠0 by omega,show 2*q-1≠1 by omega,show (2*q-1+1)%(2*q)=0 by rw [show 2*q-1+1=2*q by omega,nMS]];exact aS ht0_tl
      simp only [nML (by omega:i+1<2*q)];simp [h0,h1,hl,show i+1≠0 by omega,show i+1≠1 by omega,show i+1≠2*q-1 by omega]
      by_cases he:i%2=0
      · simp [he,show (i+1)%2≠0 by omega,show (i+1) / 2=i / 2 by omega];exact yo _ (tM (gM _)) _ (fE (yq _ (by omega)))
      · simp [he,show (i+1)%2=0 by omega];exact aS (yo _ (tM (gM _)) _ (fE (yq _ (by omega))))),by simp⟩
   · push Not at hbig
     obtain ⟨Cy,hCy,hCyl⟩:=cFF Hᶜ (x:=x) (U:=T) (X':=X.erase x)
      (dL.mpr fun a ha ht=>(sM ((mIs.mp ha).elim (·▸hxX) (fE))).2 (xx ht))
      (nME x X) (by omega) (by rw [cEr hxX,zf,xw];omega)
      fT ya yb (fun t ht=>by have:=hbig t ht;omega)
     exact zc (2*q) le_rfl ⟨Cy,hCy,by omega⟩
 ·
   have yt:L=2*q-2:=by omega
   let W:Finset V:=(univ:Finset (Fin (q-1))).image fun j=>C'[2*j.val]'(by omega)
   have yu:W.card=q-1:=by
    rw [cII];· simp
    · intro a b he;ext;have:=cFV (xh (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨2*b.val,by omega⟩) he);dsimp at this;omega
   have yv:Disjoint W U:=dL.mpr fun z h1 h2=>by
    obtain ⟨i,_,rfl⟩:=mI.mp h1;obtain ⟨j,_,he⟩:=mI.mp h2
    have:=cFV (xh (a₁:=⟨2*j.val+1,by omega⟩) (a₂:=⟨2*i.val,by omega⟩) he);dsimp at this;omega
   have yw:W⊆zd:=fun z hz=>by obtain ⟨j,_,rfl⟩:=mI.mp hz;exact tP ((xg _).mp (gM _))
   have yx:∀ (M:List V) (hM:IP H M) (hMne:M≠[]),2≤M.length→(∀ a∈M,a∈X)→
     M.head hMne=x→∀ j (hj:j< q-1),¬ H.Adj (M.getLast hMne) (C'[2*j]'(by omega)):=fun M hM hMne hM2 hMX hMh j hj hlast=>by
    let a:=(2*j+2)%L
    have yy:a=2*((j+1)%(q-1)):=by
     exact (lt_or_eq_of_le (show j+1≤ q-1 by omega)).elim (fun h=>by dsimp [a];rw [nML h,nML (by omega)];omega) (fun h=>by dsimp [a];rw [h,nMS,show 2*j+2=L by omega,nMS])
    obtain ⟨Cy,hCy,hCyl⟩:=cIA xe (iPR hM) (by simp [hMne]) (a:=a) (b:=2*j) (by rw [xf];exact nLt _ (by omega)) (by omega)
     (by exact (lt_or_eq_of_le (show 2*j+2≤L by omega)).elim (fun h=>by dsimp [a];rw [nML h];omega) (fun h=>by dsimp [a];rw [h,nMS];omega))
     (fun z hz=>xk z (hMX z (mRv.mp hz))) (by rw [List.head_reverse];exact aS hlast)
     (by rw [List.getLast_reverse,hMh];simpa only [yy] using xi ((j+1)%(q-1)) (nLt _ (by omega)))
    have hd:(2*j+C'.length-a)%C'.length=L-2:=by
     rw [xf];by_cases hl:j+1=q-1
     · have yz:a=0:=by dsimp [a];rw [show 2*j+2=L by omega,nMS]
       rw [yz,Nat.sub_zero,show 2*j+L=(L-2)+L by omega,nAR,nML (by omega)]
     · have wa:a=2*j+2:=nML (by omega)
       rw [wa,show 2*j+L-(2*j+2)=L-2 by omega,nML (by omega)]
    exact zb (L-1+M.length) (by omega) ⟨Cy,hCy,by rw [hCyl,hd,lRv];omega⟩
   have wb:∀ u∈U,((X.erase x).filter fun y=>f y=some u).card≤ q-1:=fun u hu=>by
    by_contra hc;obtain ⟨a,_,rfl⟩:=mI.mp hu
    let F0:=(X.erase x).filter fun y=>f y=some (C'[2*a.val+1]'(by omega))
    let T':=insert (C'[2*a.val]'(by omega)) (insert (C'[(2*a.val+2)%L]'(by rw [xf];exact nLt _ (by omega))) (U.erase (C'[2*a.val+1]'(by omega))))
    have wc:C'[2*a.val]'(by omega)≠C'[(2*a.val+2)%L]'(by rw [xf];exact nLt _ (by omega)):=fun he=>by
     have:=cFV (xh (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨(2*a.val+2)%L,by rw [xf];exact nLt _ (by omega)⟩) he);dsimp at this;exact (lt_or_eq_of_le (show 2*a.val+2≤L by omega)).elim (fun h=>by rw [nML h] at this;omega) (fun h=>by rw [h,nMS] at this;omega)
    have wd:T'.card=q:=by
     rw [cIn (fun h=>(mIs.mp h).elim wc fun hU'=>by obtain ⟨j,_,he⟩:=mI.mp (fE hU');have:=cFV (xh (a₁:=⟨2*j.val+1,by omega⟩) (a₂:=⟨2*a.val,by omega⟩) he);dsimp at this;omega),
       cIn (fun hU'=>by obtain ⟨j,_,he⟩:=mI.mp (fE hU');have:=cFV (xh (a₁:=⟨2*j.val+1,by omega⟩) (a₂:=⟨(2*a.val+2)%L,by rw [xf];exact nLt _ (by omega)⟩) he);dsimp at this;exact (lt_or_eq_of_le (show 2*a.val+2≤L by omega)).elim (fun h=>by rw [nML h] at this;omega) (fun h=>by rw [h,nMS] at this;omega)),
       cEr hu,xl];omega
    have we:T'⊆zd:=fun z hz=>by
     simp [T'] at hz;rcases hz with rfl|rfl|hU'<;>[exact tP ((xg _).mp (gM _));exact tP ((xg _).mp (gM _));exact xm hU'.2]
    have wf:Disjoint F0 T':=dL.mpr fun y h1 h2=>(sM (fE (fM h1).1)).2 (we h2)
    obtain ⟨Cy,hCy,hCyl,_,_⟩:=iCB (G:=Hᶜ) (k:=q) (by omega) (by dsimp [F0];omega) (by omega) wf fun y hy t ht=>by
     have ⟨vp,hyf⟩:=fM hy
     have xr:∃ u'∈U,H.Adj y u':=by by_contra hc';simp [f,hc'] at hyf
     have wg:H.Adj y (C'[2*a.val+1]'(by omega)):=by simp [f,xr,Option.some.injEq] at hyf;rw [← hyf];exact xr.choose_spec.2
     rcases mIs.mp ht with rfl|ht'
     · exact ⟨fun he=>dL.mp wf hy (he▸ht),fun hyw=>xj y (fE vp) (2*a.val) (by omega) ⟨hyw,by simpa only [nML (by omega:2*a.val+1<L)] using wg⟩⟩
     rcases mIs.mp ht' with rfl|htU
     · exact ⟨fun he=>dL.mp wf hy (he▸ht),fun hyw=>xj y (fE vp) (2*a.val+1) (by omega) ⟨wg,hyw⟩⟩
     exact xq y vp t (fE htU) (by rw [hyf];exact fun h=>(eM htU).1 (oSI h).symm)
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
        f (fun y hy u hu xo=>xq y ((mIs.mp hy).elim (·▸wi) (fun h'=>fE (fE h'))) u hu xo)
        xs (fM hr1).2 hr12 (fun u hu=>(cLE (fSF _ fun y hy=>fE (fE hy))).trans ((wb u hu).trans xl.ge))
       exact zc (2*q) le_rfl ⟨Cy,hCy,by omega⟩
     · have wj:q=3:=by omega
       let u1:=C'[1]'(by omega);let u2:=C'[3]'(by omega)
       let w1:=C'[0]'(by omega);let w2:=C'[2]'(by omega)
       have wk:u1∈U:=mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩
       have wl:u2∈U:=mI.mpr ⟨⟨1,by omega⟩,mUv _,rfl⟩
       have wm:u1≠u2:=fun h=>by have:=cFV (xh (a₁:=⟨1,by omega⟩) (a₂:=⟨3,by omega⟩) h);dsimp at this;omega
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
        rw [cUD (dL.mpr fun y h1 h2=>(mU.mp h1).elim (fun h'=>by have wp:=(fM h').2;have wq:=(fM h2).2;rw [wp] at wq;cases wq) (fun h'=>wm (oSI ((fM h').2.symm.trans (fM h2).2)))),
          cUD (dL.mpr fun y h1 h2=>by have wp:=(fM h1).2;have wq:=(fM h2).2;rw [wp] at wq;cases wq),
          cEr hxX,zf] at hc;omega
       by_cases hz_ex:∃ z∈Z,z≠r1∧z≠r2
       · obtain ⟨z,hz,hzr1,hzr2⟩:=hz_ex
         have wr:=(fM hz).1;have ws:=(fM hz).2;obtain ⟨a,b,wo,hbU,hab,hfa⟩:∃ a b,a∈U∧b∈U∧a≠b∧f r2≠some a:=
          if h1:f r2=some u1 then ⟨u2,u1,wl,wk,wm.symm,by rw [h1];exact fun h=>wm (oSI h)⟩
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
           | 5=>by simpa using aS (xs b hbU)|_+6=>by simp only [lCs,lNl] at hi;omega⟩,by simp [wj]⟩
       · push Not at hz_ex
         have wu:Z.card≤2:=(cLE (show Z⊆{r1,r2} from fun z hz=>by simp [mIs,mSg];exact (em (z=r1)).elim Or.inl (fun h1=>Or.inr (hz_ex z hz h1)))).trans ((cILe _ _).trans (by simp))
         have wv:F1.card≤ q-1:=wb u1 wk;have ww:F2.card≤ q-1:=wb u2 wl
         have wx:∀ (j1 j2:ℕ) (hj1:j1<2) (hj2:j2<2),j1≠j2→
           2≤((X.erase x).filter fun y=>f y=some (C'[2*j1+1]'(by omega))).card→
           1≤((X.erase x).filter fun y=>f y=some (C'[2*j2+1]'(by omega))).card→False:=fun j1 j2 hj1 hj2 hjne h1 h2=>by
          let ua:=C'[2*j1+1]'(by omega);let ub:=C'[2*j2+1]'(by omega)
          have wy:ua≠ub:=fun h=>hjne (by have:=cFV (xh (a₁:=⟨2*j1+1,by omega⟩) (a₂:=⟨2*j2+1,by omega⟩) h);dsimp at this;omega)
          have wz:ub∈U:=mI.mpr ⟨⟨j2,by omega⟩,mUv _,rfl⟩
          obtain ⟨a1,ha1,a2,ha2,ha12⟩:=oLC.mp (by dsimp [ua];omega:1<((X.erase x).filter fun y=>f y=some ua).card)
          obtain ⟨b1,hb1⟩:=cPs.mp (by dsimp [ub];omega:0<((X.erase x).filter fun y=>f y=some ub).card)
          have va:∀ y∈X.erase x,∀ m (hm:m<2),f y=some (C'[2*m+1]'(by omega))→∀ w∈W,Hᶜ.Adj y w:=fun y hy m hm hyf w hw=>by
           obtain ⟨t,_,rfl⟩:=mI.mp hw
           have xr:∃ u'∈U,H.Adj y u':=by by_contra hc';simp [f,hc'] at hyf
           have wg:H.Adj y (C'[2*m+1]'(by omega)):=by simp [f,xr,Option.some.injEq] at hyf;rw [← hyf];exact xr.choose_spec.2
           refine ⟨fun he=>xk y (fE hy) (he▸gM _),fun hyw=>?_⟩
           rcases (show t.val=m∨t.val=(m+1)%2 by omega) with h0|h1
           · exact xj y (fE hy) (2*m) (by omega) ⟨by simpa [h0] using hyw,by simpa only [nML (by omega:2*m+1<L)] using wg⟩
           · exact xj y (fE hy) (2*m+1) (by omega) ⟨wg,by simpa [show (2*m+1+1)%L=2*((m+1)%2) by rcases (show m=0∨m=1 by omega) with rfl|rfl<;>simp [yt,wj],h1] using hyw⟩
          have vb:w1∈W:=mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩
          have vc:w2∈W:=mI.mpr ⟨⟨1,by omega⟩,mUv _,rfl⟩
          have vd:w1≠w2:=fun h=>by have:=cFV (xh (a₁:=⟨0,by omega⟩) (a₂:=⟨2,by omega⟩) h);dsimp at this;omega
          have ve:=(fM ha1).1;have vf:=(fM ha1).2;have vg:=(fM ha2).1;have vh:=(fM ha2).2;have vi:=(fM hb1).1;have vj:=(fM hb1).2;have vk:∀ y∈X,∀ c∈zd,y≠c:=fun y hy c hc he=>(sM hy).2 (he▸hc)
          have vl:w1≠ub:=fun h=>dL.mp yv vb (h.symm▸wz)
          have vm:w2≠ub:=fun h=>dL.mp yv vc (h.symm▸wz)
          have vn:a1≠b1:=fun h=>wy (oSI (vf.symm.trans (h▸vj)))
          have vo:a2≠b1:=fun h=>wy (oSI (vh.symm.trans (h▸vj)))
          exact zc 6 (by omega) ⟨[w1,a1,ub,a2,w2,b1],⟨by simp,by simp [
           (vk a1 (fE ve) w1 (yw vb)).symm,vl,
           (vk a2 (fE vg) w1 (yw vb)).symm,vd,(vk b1 (fE vi) w1 (yw vb)).symm,
           vk a1 (fE ve) ub (xm wz),ha12,vk a1 (fE ve) w2 (yw vc),vn,
           (vk a2 (fE vg) ub (xm wz)).symm,vm.symm,
           (vk b1 (fE vi) ub (xm wz)).symm,vk a2 (fE vg) w2 (yw vc),
           vo,(vk b1 (fE vi) w2 (yw vc)).symm],
           fun i hi=>match i with
            | 0=>aS (va a1 ve j1 hj1 vf w1 vb)|1=>xq a1 ve ub wz (by rw [vf];exact fun h=>wy (oSI h))
            | 2=>aS (xq a2 vg ub wz (by rw [vh];exact fun h=>wy (oSI h)))|3=>va a2 vg j1 hj1 vh w2 vc
            | 4=>aS (va b1 vi j2 hj2 vj w2 vc)|5=>by simpa using va b1 vi j2 hj2 vj w1 vb|_+6=>by simp only [lCs,lNl] at hi;omega⟩,by simp [wj]⟩
         exact if h1:2≤F1.card then wx 0 1 (by omega) (by omega) (by omega) h1 (show 1≤F2.card by omega) else wx 1 0 (by omega) (by omega) (by omega) (show 2≤F2.card by omega) (show 1≤F1.card by omega)
   · push Not at hred_edge
     by_cases hXB_ne:XB.Nonempty
     · obtain ⟨y,hy⟩:=hXB_ne;have vp:=(fM hy).1;have vq:=(fM hy).2
       have vr:∀ z∈X.erase x,∀ w∈W,Hᶜ.Adj z w:=fun z hz w hw=>by
        obtain ⟨j,_,rfl⟩:=mI.mp hw
        refine ⟨fun he=>xk z (fE hz) (he▸gM _),fun hzw=>?_⟩
        by_cases hzB:z∈XB
        · exact yx [x,z] (iPC (iPS z) (by simp [(eM hz).1.symm]) (fun _=>(fM hzB).2)) (by simp) (by simp)
           (fun a ha=>by simp at ha;rcases ha with rfl|rfl<;>[exact hxX;exact fE hz]) rfl j.val j.isLt hzw
        · have vs:z∈XR:=(mU.mp (xt.symm▸hz)).resolve_right hzB
          have vt:y≠z:=fun he=>hzB (he▸hy)
          have vu:H.Adj y z:=by by_contra hc;exact hred_edge z vs y (mE.mpr ⟨vt,vp⟩) ⟨vt.symm,fun h=>hc (aS h)⟩
          exact yx [x,y,z] ⟨by simp [(eM vp).1.symm,(eM hz).1.symm,vt],
           fun i hi=>match i with|0=>vq|1=>vu|_+2=>by simp only [lCs,lNl] at hi;omega⟩ (by simp) (by simp)
           (fun a ha=>by simp at ha;rcases ha with rfl|rfl|rfl<;>[exact hxX;exact fE vp;exact fE hz]) rfl j.val j.isLt hzw
       let u1:=C'[1]'(by omega);have wk:u1∈U:=mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩
       let g1:=(X.erase x) \ ((X.erase x).filter fun z=>f z=some u1)
       have vv:2≤ g1.card:=by dsimp [g1];have h1:=cSd (fSb (fun z=>f z=some u1) (X.erase x));have:=wb u1 wk;rw [cEr hxX,zf] at h1;omega
       obtain ⟨a1,ha1,a2,ha2,ha12⟩:=oLC.mp (by omega:1< g1.card)
       obtain ⟨Ar,hArs,hArc⟩:=exS (show q-2≤(((X.erase x).erase a1).erase a2).card by
        rw [cEr (mE.mpr ⟨ha12.symm,(sM ha2).1⟩),cEr (sM ha1).1,cEr hxX,zf];omega)
       let aL:=a1::(Ar.toList++[a2]);let wL:=W.toList
       have vw:aL.length=q:=by simp [aL,hArc];omega
       have vx:wL.length=q-1:=by simp [wL,yu]
       have vy:aL.Nodup:=nCs.mpr ⟨fun h=>by simp at h;rcases h with h'|rfl<;>[exact (eM (fE (hArs h'))).1 rfl;exact ha12 rfl],
        nAp.mpr ⟨nTL _,nSg _,fun a ha b hb he=>by simp at hb;exact (eM (hArs (tM (hb▸he▸ha)))).1 rfl⟩⟩
       have vz:∀ z∈aL,z∈X.erase x:=fun z hz=>by simp [aL] at hz;rcases hz with rfl|h'|rfl<;>[exact (sM ha1).1;exact fE (fE (hArs h'));exact (sM ha2).1]
       let g:Fin (2*q)→V:=fun i=>if i.val=0 then u1 else if i.val%2=1 then aL[i.val / 2]'(by omega) else wL[i.val / 2-1]'(by omega)
       have ys:fI g:=fun i j he=>by
        ext;dsimp [g] at he;split_ifs at he
        · omega
        · exact absurd (he▸xm wk) (sM (fE (vz _ (gM _)))).2
        · exact absurd (he▸wk) (dL.mp yv (tM (gM _)))
        · exact absurd (he.symm▸xm wk) (sM (fE (vz _ (gM _)))).2
        · have:=cFV ((nI vy) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) he);dsimp at this;omega
        · exact absurd (he▸yw (tM (gM _))) (sM (fE (vz _ (gM _)))).2
        · exact absurd (he.symm▸wk) (dL.mp yv (tM (gM _)))
        · exact absurd (he.symm▸yw (tM (gM _))) (sM (fE (vz _ (gM _)))).2
        · have:=cFV ((nI (show wL.Nodup from nTL W)) (a₁:=⟨i.val / 2-1,by omega⟩) (a₂:=⟨j.val / 2-1,by omega⟩) he);dsimp at this;omega
       exact zc (2*q) le_rfl ⟨List.ofFn g,iCF (by omega) g ys (fun i hi=>by
        dsimp [g];by_cases h0:i=0
        · subst h0;simp [nML (by omega:1<2*q),aL];exact aS (xq a1 (sM ha1).1 u1 wk (fun h=>(sM ha1).2 (mF.mpr ⟨(sM ha1).1,h⟩)))
        by_cases hl:i=2*q-1
        · subst hl;simp [show 2*q-1≠0 by omega,show (2*q-1)%2=1 by omega,show (2*q-1+1)%(2*q)=0 by rw [show 2*q-1+1=2*q by omega,nMS]]
          rw [show aL[(2*q-1) / 2]'(by omega)=a2 from (show aL[(2*q-1) / 2]'(by omega)=aL[Ar.toList.length+1]'(by simp [aL]) by congr 1;simp [hArc];omega).trans (by dsimp only [aL];rw [gCS,gAR (by omega)];simp)]
          exact xq a2 (sM ha2).1 u1 wk (fun h=>(sM ha2).2 (mF.mpr ⟨(sM ha2).1,h⟩))
        simp only [nML (by omega:i+1<2*q)];simp [h0,show i+1≠0 by omega]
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
         obtain ⟨mid,hms,hmc⟩:=exS (show 2*d-2≤((XR.erase ra).erase rb).card by
          rw [cEr (mE.mpr ⟨xo.symm,hrb⟩),cEr hra,qa,cEr hxX,zf];omega)
         let pR:=ra::(mid.toList++[rb]);have qe:pR.length=2*d:=by simp [pR,hmc];omega
         have qf:∀ z∈pR,z∈XR:=fun z hz=>by simp [pR] at hz;rcases hz with rfl|h'|rfl<;>[exact hra;exact fE (fE (hms h'));exact hrb]
         have qg:pR.Nodup:=nCs.mpr ⟨fun h=>by simp at h;rcases h with h'|rfl<;>[exact (eM (fE (hms h'))).1 rfl;exact xo rfl],
          nAp.mpr ⟨nTL _,nSg _,fun a' wa b' hb' he=>by simp at hb';exact (eM (hms (tM (hb' ▸he▸wa)))).1 rfl⟩⟩
         obtain ⟨Cy,hCy,hCyl⟩:=cIA xe ⟨qg,fun i hi=>qb _ (qf _ (gM _)) _ (qf _ (gM _)) (fun he=>by have:=cFV ((nI qg) (a₁:=⟨i,by omega⟩) (a₂:=⟨i+1,hi⟩) he);dsimp at this;omega)⟩
          (by simp [pR]) (a:=2*b) (b:=2*a) (by omega) (by omega) (by intro he;exact (lt_or_ge (a+d) (q-1)).elim (fun h=>by rw [nML h] at habd;omega) (fun h=>by rw [nSM h,nML (by omega)] at habd;omega))
          (fun z hz=>xk z (fE (qa▸qf z hz))) (aS hra')
          (by rw [show pR.getLast (by simp [pR])=rb by simp [pR]];exact hrb')
         have qh:(2*a+C'.length-2*b)%C'.length=L-2*d:=by
          rw [xf];by_cases h:a+d< q-1
          · rw [nML h] at habd;rw [show 2*a+L-2*b=L-2*d by omega,nML (by omega)]
          · rw [nSM (by omega),nML (by omega)] at habd;rw [show 2*a+L-2*b=(L-2*d)+L by omega,nAR,nML (by omega)]
         exact zb (L+1) (by omega) ⟨Cy,hCy,by rw [hCyl,qh,qe];omega⟩
        refine ⟨XR.erase r0,eSb _ _,W.erase (C'[2*j0]'(by omega)),eSb _ _,
         by rw [cEr hr0,qa,cEr hxX,zf];omega,
         by rw [cEr (show C'[2*j0]'(by omega)∈W from mI.mpr ⟨⟨j0,hj0⟩,mUv _,rfl⟩),yu];omega,fun r hr w hw=>?_⟩
        obtain ⟨hwne,qy⟩:=eM hw;obtain ⟨j,_,rfl⟩:=mI.mp qy
        refine ⟨fun he=>xk r (fE (qa▸fE hr)) (he▸gM _),fun hrj=>?_⟩
        let d1:=(j.val+(q-1)-j0)%(q-1);have qi:d1< q-1:=nLt _ (by omega)
        have qj:1≤ d1:=by
         by_contra hc;have h0:d1=0:=by omega
         exact (lt_or_ge j.val j0).elim (fun h=>by rw [show d1=j.val+(q-1)-j0 from nML (by omega)] at h0;omega) (fun h=>by rw [show d1=j.val-j0 by dsimp [d1];rw [show j.val+(q-1)-j0=(j.val-j0)+(q-1) by omega,nAR,nML (by omega)]] at h0;exact hwne (by congr 1;omega))
        have qk:=(eM hr).1;have ql:=fE hr
        exact if h2d:2*d1≤ q-1 then qd j0 j.val hj0 j.isLt r0 r hr0 ql qk.symm hr0j0 hrj d1 qj h2d
         (by rw [show (j0+d1)%(q-1)=j.val%(q-1) by dsimp [d1];rw [nAdM,nMdM,← nAdM,show j0+(j.val+(q-1)-j0)=j.val+(q-1) by omega,nAR],nML j.isLt])
        else qd j.val j0 j.isLt hj0 r r0 ql hr0 qk hrj hr0j0 (q-1-d1) (by omega) (by omega)
         (by dsimp [d1];exact (lt_or_ge j.val j0).elim (fun h=>by rw [nML (by omega:j.val+(q-1)-j0< q-1),show j.val+(q-1-(j.val+(q-1)-j0))=j0 by omega,nML hj0]) (fun h=>by rw [show j.val+(q-1)-j0=(j.val-j0)+(q-1) by omega,nAR,nML (by omega:j.val-j0< q-1),show j.val+(q-1-(j.val-j0))=j0+(q-1) by omega,nAR,nML hj0]))
       obtain ⟨XR',hXR's,W',hW's,hXR'c,hW'c,hXW'⟩:=qc
       let u1:=C'[1]'(by omega);let u2:=C'[3]'(by omega)
       have wk:u1∈U:=mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩
       have wl:u2∈U:=mI.mpr ⟨⟨1,by omega⟩,mUv _,rfl⟩
       have wm:u1≠u2:=fun h=>by have:=cFV (xh (a₁:=⟨1,by omega⟩) (a₂:=⟨3,by omega⟩) h);dsimp at this;omega
       obtain ⟨a1,ha1⟩:=cPs.mp (by have:=lSd ((X.erase x).filter fun z=>f z=some u1) XR';have:=wb u1 wk;omega:0<(XR' \ ((X.erase x).filter fun z=>f z=some u1)).card)
       obtain ⟨aL',haL'⟩:=cPs.mp (by have:=lSd ((X.erase x).filter fun z=>f z=some u2) XR';have:=wb u2 wl;exact (em (a1∈XR' \ ((X.erase x).filter fun z=>f z=some u2))).elim (fun h1=>by rw [cEr h1];omega) (fun h1=>by rw [eENM h1];omega):0<((XR' \ ((X.erase x).filter fun z=>f z=some u2)).erase a1).card)
       have qm:=(eM haL').1;have qn:=fE haL'
       obtain ⟨Am,hAms,hAmc⟩:=exS (show q-3≤((XR'.erase a1).erase aL').card by rw [cEr (mE.mpr ⟨qm,(sM qn).1⟩),cEr (sM ha1).1];omega)
       obtain ⟨W1,hW1s,hW1c⟩:=exS hW'c
       let qo:=a1::(Am.toList++[aL']);let qp:=W1.toList
       have qq:qo.length=q-1:=by simp [qo,hAmc];omega
       have qr:qp.length=q-2:=by simp [qp,hW1c]
       have qs:∀ z∈qo,z∈XR':=fun z hz=>by simp [qo] at hz;rcases hz with rfl|h'|rfl<;>[exact (sM ha1).1;exact fE (fE (hAms h'));exact (sM qn).1]
       have qt:qo.Nodup:=nCs.mpr ⟨fun h=>by simp at h;rcases h with h'|rfl<;>[exact (eM (fE (hAms h'))).1 rfl;exact qm rfl],
        nAp.mpr ⟨nTL _,nSg _,fun a ha b hb he=>by simp at hb;exact (eM (hAms (tM (hb▸he▸ha)))).1 rfl⟩⟩
       let qu:List V:=List.ofFn fun i:Fin (2*q-3)=>if h:i.val%2=0 then qo[i.val / 2]'(by omega) else qp[i.val / 2]'(by omega)
       have qv:qu.length=2*q-3:=by simp [qu]
       have qw:IP Hᶜ qu:=iPF _ (fun i j he=>by
        ext;by_cases p1:i.val%2=0<;>by_cases p2:j.val%2=0<;>simp [p1,p2] at he
        · have:=cFV ((nI qt) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) he);dsimp at this;omega
        · exact absurd (he▸yw (hW's (hW1s (tM (gM _))))) (sM (fE (qa▸hXR's (qs _ (gM _))))).2
        · exact absurd (he.symm▸yw (hW's (hW1s (tM (gM _))))) (sM (fE (qa▸hXR's (qs _ (gM _))))).2
        · have:=cFV ((nI (show qp.Nodup from nTL W1)) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) he);dsimp at this;omega)
        (fun i hi=>by
         by_cases he:i%2=0
         · simp [he,show (i+1)%2≠0 by omega,show (i+1) / 2=i / 2 by omega];exact hXW' _ (qs _ (gM _)) _ (hW1s (tM (gM _)))
         · simp [he,show (i+1)%2=0 by omega];exact aS (hXW' _ (qs _ (gM _)) _ (hW1s (tM (gM _)))))
       have qx:∀ z,(z=x∨z=u1∨z=u2)→ z∉qu:=fun z hz hm=>by
        obtain ⟨i,rfl⟩:=mFn.mp hm;split_ifs at hz
        · have hX:qo[i.val / 2]'(by omega)∈X.erase x:=qa▸hXR's (qs _ (gM _))
          rcases hz with h|h|h<;>[exact (eM hX).1 h;exact (sM (fE hX)).2 (h▸xm wk);exact (sM (fE hX)).2 (h▸xm wl)]
        · have qy:qp[i.val / 2]'(by omega)∈W:=hW's (hW1s (tM (gM _)))
          rcases hz with h|h|h<;>[exact zo (mTF.mp (h▸yw qy));exact dL.mp yv qy (h▸wk);exact dL.mp yv qy (h▸wl)]
       let Cy:=x::u1::(qu++[u2]);have yi:IP Hᶜ Cy:=iPC
        (iPC (iPN qw (qx u2 (Or.inr (Or.inr rfl))) (fun _=>by
         rw [gLE];simp [qv,qu,gFn,show (2*q-3-1)%2=0 by omega]
         rw [show qo[(2*q-3-1) / 2]'(by omega)=aL' from (show qo[(2*q-3-1) / 2]'(by omega)=qo[Am.toList.length+1]'(by simp [qo]) by congr 1;simp [hAmc];omega).trans (by dsimp only [qo];rw [gCS,gAR (by omega)];simp)]
         exact xq aL' (qa▸hXR's (sM qn).1) u2 wl (fun h=>(sM qn).2 (mF.mpr ⟨qa▸hXR's (sM qn).1,h⟩))))
         (fun h=>by simp at h;rcases h with h'|he<;>[exact qx u1 (Or.inr (Or.inl rfl)) h';exact wm he])
         (fun _=>by rw [hGE,gAL (by omega)];simp [qu,gFn,Nat.zero_mod,qo];exact aS (xq a1 (qa▸hXR's (sM ha1).1) u1 wk (fun h=>(sM ha1).2 (mF.mpr ⟨qa▸hXR's (sM ha1).1,h⟩)))))
        (fun h=>by simp at h;rcases h with he|h'|he<;>[exact (sM hxX).2 (he.symm▸xm wk);exact qx x (Or.inl rfl) h';exact (sM hxX).2 (he.symm▸xm wl)])
        (fun _=>xs u1 wk)
       exact zc (2*q) le_rfl ⟨Cy,iCP yi (by simp [Cy,qv]) (by
        rw [show Cy[Cy.length-1]'(by simp [Cy,qv])=u2 from (show Cy[Cy.length-1]'(by simp [Cy,qv])=Cy[((2*q-3)+1)+1]'(by simp [Cy,qv]) by congr 1;simp [Cy,qv]).trans (by dsimp only [Cy];rw [gCS,gCS,gAR (by omega)];simp [qv])]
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
    obtain ⟨W0,_,hW0c⟩:=exS (show 3*(q-1)+1≤(univ:Finset V).card by rw [cUv,hN];omega)
    have f:(∃ C:List V,IC G C∧C.length=2*q-2)∨(∃ C:List V,IC Gᶜ C∧C.length=2*q-2):=by
     rcases ih (by omega) (G.induce (W0:Set V)) (by simpa [q] using hW0c) with ⟨C,hC,hCl⟩|⟨C,hC,hCl⟩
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
    · exact rEC_core d m o hN G C hC hCl (fun t ht h=>r t ht (Or.inl h)) (fun t ht h=>e t ht (Or.inr h))
    · exact rEC_core d m o hN Gᶜ C hC hCl (fun t ht h=>r t ht (Or.inr h)) (fun t ht h=>by rw [compl_compl] at h;exact e t ht (Or.inl h))
lemma dLv {V:Type*} {Su Sv:Finset V} {n m:ℕ}
   (hn:n≤Su.card) (hm:m≤Sv.card) (d:n+m≤(Su∪Sv).card):
   ∃ L M:Finset V,L⊆Su∧M⊆Sv∧L.card=n∧M.card=m∧Disjoint L M:=by
 by_cases h:m≤(Sv \ Su).card
 · obtain ⟨M,j,i⟩:=exS h
   obtain ⟨L,hLs,hLc⟩:=exS hn
   exact ⟨L,M,hLs,j.trans (sdSb),hLc,i,
     dL.mpr fun a ha hb=>(sM (j hb)).2 (hLs ha)⟩
 · have e:m-(Sv \ Su).card≤(Su∩Sv).card:=by
     have h1:=cSd (iSR:Su∩Sv⊆Sv);have f:Sv \ (Su∩Sv)=Sv \ Su:=by ext z;simp only [mS,mIn];tauto
     rw [f] at h1;omega
   obtain ⟨M2,hM2s,hM2c⟩:=exS e
   let M:=(Sv \ Su)∪M2;have g:Disjoint (Sv \ Su) M2:=dL.mpr fun a ha hb=>(sM ha).2 (mIn.mp (hM2s hb)).1
   have i:M.card=m:=by rw [cUD g,hM2c];omega
   have j:M⊆Sv:=uSb sdSb (hM2s.trans iSR);have k:n≤(Su \ M2).card:=by
     have h1:=cSd (hM2s.trans iSL:M2⊆Su);have h2:=cUD (show Disjoint Su (Sv \ Su) from dL.mpr fun a ha hb=>(sM hb).2 ha)
     rw [show Su∪(Sv \ Su)=Su∪Sv by ext z;simp only [mU,mS];tauto] at h2
     omega
   obtain ⟨L,hLs,hLc⟩:=exS k
   exact ⟨L,M,hLs.trans sdSb,j,hLc,i,
     dL.mpr fun a ha hb=>(mU.mp hb).elim
       (fun h1=>(sM h1).2 (sM (hLs ha)).1)
       (fun h2=>(sM (hLs ha)).2 h2)⟩
noncomputable def neSet {V:Type*} (S:Finset V) (H:sG V):Finset (V × V):=
 (S ×ˢ S).filter fun q=>q.1≠q.2∧¬ H.Adj q.1 q.2
lemma mNe {V:Type*} {S:Finset V} {H:sG V} {q:V × V}:
   q∈neSet S H↔q∈S ×ˢ S∧q.1≠q.2∧¬ H.Adj q.1 q.2:=by
 dsimp [neSet];simp
set_option maxHeartbeats 400000 in
lemma oHC {V:Type*} {G:sG V} {S:Finset V} {u v:V}
   (d:2≤S.card) (hu:u∈S) (hv:v∈S) (e:u≠v)
   (f:∀ a∈S,∀ b∈S,a≠b→¬ G.Adj a b→S.card+1≤ dIn G S a+dIn G S b):
   ∃ P:List V,IP G P∧P.length=S.card∧(∀ x,x∈P↔x∈S)∧
     (∀ h0:0<P.length,P[0]'h0=u)∧
     (∀ hl:P.length-1<P.length,P[P.length-1]'hl=v):=by
 suffices hmain:∀ t:ℕ,∀ H:sG V,(neSet S H).card=t→
     (∀ a∈S,∀ b∈S,a≠b→¬ H.Adj a b→S.card+1≤ dIn H S a+dIn H S b)→
     ∃ P:List V,IP H P∧P.length=S.card∧(∀ x,x∈P↔x∈S)∧
       (∀ h0:0<P.length,P[0]'h0=u)∧
       (∀ hl:P.length-1<P.length,P[P.length-1]'hl=v) by
   exact hmain (neSet S G).card G rfl f
 intro t
 induction t using Nat.strongRecOn with
 | ind t ih=>
   intro H ht hOre
   by_cases h0:t=0
   · subst h0
     have g:∀ a∈S,∀ b∈S,a≠b→H.Adj a b:=fun a ha b hb zc=>by
       by_contra hna
       have k:(a,b)∈neSet S H:=mNe.mpr ⟨mPrd.mpr ⟨ha,hb⟩,zc,hna⟩
       have:=cPs.mpr ⟨(a,b),k⟩;omega
     let mid:=((S.erase u).erase v).toList
     let P:=u :: (mid ++ [v]);have m:mid.Nodup:=nTL _;have o:v∉mid:=fun h=>(eM (tM h)).1 rfl
     have r:u∉mid:=fun h=>(eM (fE (tM h))).1 rfl
     have w:P.Nodup:=nCs.mpr ⟨fun h=>(mAp.mp h).elim r (fun h'=>e (mLSg.mp h')),
       nAp.mpr ⟨m,nSg v,fun x hx y hy he=>o (mLSg.mp hy ▸ he ▸ hx)⟩⟩
     have za:∀ x,x∈P↔x∈S:=fun x=>by
       simp only [P,mCs,mAp,mLSg,nMN,or_false,mid,mTL,mE]
       constructor
       · rintro (rfl|⟨_,_,hx⟩|rfl) <;> assumption
       · intro hx
         by_cases hxu:x=u
         · exact Or.inl hxu
         · by_cases hxv:x=v
           · exact Or.inr (Or.inr hxv)
           · exact Or.inr (Or.inl ⟨hxv,hxu,hx⟩)
     have zb:P.length=S.card:=by
       simp only [P,lCs,lAp,lNl,mid,lTL];rw [cEr (mE.mpr ⟨e.symm,hv⟩),cEr hu];omega
     refine ⟨P,⟨w,fun i hi=>g _ ((za _).mp (gM _)) _ ((za _).mp (gM _)) (fun he=>by
       have:=cFV ((nI w) (a₁:=⟨i,by omega⟩) (a₂:=⟨i+1,hi⟩) he);dsimp at this;omega)⟩,
       zb,za,fun _=>rfl,fun hl=>by
         have he:P[P.length-1]'hl=P[mid.length+1]'(by simp [P]):=by
           congr 1;simp [P]
         rw [he];dsimp only [P];rw [gCS,gAR (by omega)];simp⟩
   · have zc:(neSet S H).Nonempty:=cPs.mp (by omega)
     obtain ⟨⟨a,b⟩,hab_mem⟩:=zc
     obtain ⟨habS,hab_ne,hab_na⟩:=mNe.mp hab_mem
     obtain ⟨haS,hbS⟩:=mPrd.mp habS
     let H':sG V:=
       { Adj:=fun x y=>H.Adj x y∨(x=a∧y=b)∨(x=b∧y=a)
         symm:=⟨fun x y h=>h.elim (fun h1=>Or.inl (aS h1))
           (fun h2=>h2.elim (fun ⟨hx,hy⟩=>Or.inr (Or.inr ⟨hy,hx⟩))
             (fun ⟨hx,hy⟩=>Or.inr (Or.inl ⟨hy,hx⟩)))⟩
         loopless:=⟨fun x h=>h.elim (H.loopless.irrefl x)
           (fun h2=>h2.elim (fun ⟨hx,hy⟩=>hab_ne (hx.symm.trans hy))
             (fun ⟨hx,hy⟩=>hab_ne (hy.symm.trans hx)))⟩ }
     have zd:neSet S H' ⊂ neSet S H:=by
       rw [Finset.ssubset_iff_subset_ne]
       refine ⟨fun q hq=>by
         obtain ⟨hqS,hqne,hqna⟩:=mNe.mp hq
         exact mNe.mpr ⟨hqS,hqne,fun h=>hqna (Or.inl h)⟩,?_⟩
       intro heq
       have:(a,b)∈neSet S H':=heq ▸ hab_mem
       exact (mNe.mp this).2.2 (Or.inr (Or.inl ⟨rfl,rfl⟩))
     have ze:(neSet S H').card< t:=by rw [← ht];exact Finset.card_lt_card zd
     have zf:∀ x,dIn H S x≤ dIn H' S x:=fun x=>by
       rw [← dEq H,← dEq H'];exact cLE fun y hy=>mF.mpr ⟨(fM hy).1,Or.inl (fM hy).2⟩
     have zg:∀ x∈S,∀ y∈S,x≠y→¬ H'.Adj x y→S.card+1≤ dIn H' S x+dIn H' S y:=
       fun x hx y hy zc hna=>by
         have:=hOre x hx y hy zc (fun h=>hna (Or.inl h))
         have:=zf x;have:=zf y;omega
     obtain ⟨P,hP,zb,za,hP0,hPlast⟩:=ih (neSet S H').card ze H' rfl zg
     by_cases hall:∀ (i:ℕ) (hi:i+1<P.length),H.Adj P[i] P[i+1]
     · exact ⟨P,⟨hP.1,hall⟩,zb,za,hP0,hPlast⟩
     · push Not at hall
       obtain ⟨i0,hi0,hbad⟩:=hall
       have zh:H'.Adj P[i0] P[i0+1]:=hP.2 i0 hi0;have zi:(P[i0]=a∧P[i0+1]=b)∨(P[i0]=b∧P[i0+1]=a):=
         zh.resolve_left hbad
       let x:=P[i0];let y:=P[i0+1]'hi0;have zj:x≠y:=fun h=>by
         have:=cFV ((nI hP.1) (a₁:=⟨i0,by omega⟩) (a₂:=⟨i0+1,hi0⟩) h);dsimp at this;omega
       have zk:¬ H.Adj x y:=hbad
       have zl:x∈S:=(za x).mp (gM _);have zm:y∈S:=(za y).mp (gM _);have zn:S.card+1≤ dIn H S x+dIn H S y:=hOre x zl y zm zj zk
       have zo:∀ (i:ℕ) (hi:i+1<P.length),i≠i0→H.Adj P[i] P[i+1]:=
         fun i hi zc=>by
           by_contra hna
           have k:(P[i]=a∧P[i+1]=b)∨(P[i]=b∧P[i+1]=a):=(hP.2 i hi).resolve_left hna
           have zp:∀ j1 j2 (h1:j1<P.length) (h2:j2<P.length),P[j1]'h1=P[j2]'h2→ j1=j2:=
             fun j1 j2 h1 h2 he=>by simpa using cFV ((nI hP.1) (a₁:=⟨j1,h1⟩) (a₂:=⟨j2,h2⟩) he)
           rcases zi with ⟨ha0,hb0⟩|⟨hb0,ha0⟩
           · rcases k with ⟨ha1,hb1⟩|⟨hb1,ha1⟩
             · exact zc (zp i i0 (by omega) (by omega) (ha1.trans ha0.symm))
             · have e1:=zp i (i0+1) (by omega) hi0 (hb1.trans hb0.symm)
               have e2:=zp (i+1) i0 hi (by omega) (ha1.trans ha0.symm);omega
           · rcases k with ⟨ha1,hb1⟩|⟨hb1,ha1⟩
             · have e1:=zp i (i0+1) (by omega) hi0 (ha1.trans ha0.symm)
               have e2:=zp (i+1) i0 hi (by omega) (hb1.trans hb0.symm);omega
             · exact zc (zp i i0 (by omega) (by omega) (hb1.trans hb0.symm))
       let P1:=P.take (i0+1);let P2:=P.drop (i0+1);have zq:P1.length=i0+1:=by simp [P1,lTk];omega
       have zr:P2.length=P.length-(i0+1):=by simp [P2,lDr]
       have zs:IP H P1:=⟨hP.1.sublist (tSb _ _),fun i hi=>by
         rw [zq] at hi;simp only [P1,gTk];exact zo i (by omega) (by omega)⟩
       have zt:IP H P2:=⟨hP.1.sublist (dSb _ _),fun i hi=>by
         rw [zr] at hi;simp only [P2,gDr];have:=zo (i0+1+i) (by omega) (by omega)
         simpa [Nat.add_assoc] using this⟩
       have zu:∀ z∈P1,z∉P2:=fun z hz1 hz2=>by
         obtain ⟨j1,hj1,rfl⟩:=gOM hz1
         obtain ⟨j2,hj2,he⟩:=gOM hz2
         rw [zq] at hj1;rw [zr] at hj2;simp only [P1,gTk,P2,gDr] at he;have:=cFV ((nI hP.1) (a₁:=⟨i0+1+j2,by omega⟩) (a₂:=⟨j1,by omega⟩) he)
         dsimp at this;omega
       have zv:P1[i0]=x:=by simp [P1,gTk,x]
       have zw:P2[0]=y:=by simp [P2,gDr,y]
       have zx:P1[0]=u:=by simp [P1,gTk,hP0 (by omega)]
       have zy:P2[P2.length-1]=v:=by
         simp only [P2,gDr];have:=hPlast (by omega)
         rw [← this];congr 1;simp only [lDr];omega
       have zz:∀ z,z∈P1∨z∈P2↔z∈S:=fun z=>by
         rw [← mAp,show P1 ++ P2=P from tAD (i0+1) P,za]
       by_cases hsw1:∃ (i:ℕ) (hi:i+1<P1.length),H.Adj x P1[i]∧H.Adj y P1[i+1]
       · obtain ⟨i,hi,hax,hby⟩:=hsw1
         let L1:=P1.take (i+1);let L2:=(P1.drop (i+1)).reverse
         have xa:L1.length=i+1:=by simp [L1,lTk];omega
         have xb:L2.length=P1.length-(i+1):=by simp [L2,lRv,lDr]
         have xc:IP H L1:=iPTk zs (i+1);have xd:IP H L2:=iPR (iPDr zs (i+1));have xe:∀ z∈L1,z∉L2:=fun z hz1 hz2=>by
           obtain ⟨j1,hj1,rfl⟩:=gOM hz1
           obtain ⟨j2,hj2,he⟩:=gOM (mRv.mp hz2)
           rw [xa] at hj1;rw [lDr] at hj2;simp only [L1,gTk,gDr] at he;have:=cFV ((nI zs.1) (a₁:=⟨i+1+j2,by omega⟩) (a₂:=⟨j1,by omega⟩) he)
           dsimp at this;omega
         have xf:IP H (L1 ++ L2):=iPA xc xd xe fun h1 h2=>by
           rw [gLE,hGE];simp only [L1,lTk,gTk,L2,lRv,gRv,lDr,gDr];have e1:P1[min (i+1) P1.length-1]=P1[i]:=by congr 1;omega
           have e2:P1[i+1+(P1.length-(i+1)-1-0)]=P1[i0]:=by congr 1;omega
           rw [e1,e2,zv];exact aS hax
         have xg:IP H ((L1 ++ L2) ++ P2):=iPA xf zt
           (fun z hz=>zu z ((mAp.mp hz).elim mOT (fun h=>mOD (mRv.mp h))))
           (fun h1 h2=>by
             rw [gLE,hGE,gAR (by simp [xa,xb];omega)]
             simp only [L2,gRv,lDr,gDr,zw];have e1:P1[i+1+(P1.length-(i+1)-1-((L1 ++ L2).length-1-L1.length))]'(by simp [lAp,xa,xb];omega)=P1[i+1]:=by
               congr 1;simp [lAp,xa,xb];omega
             rw [e1];exact aS hby)
         let Q:=(L1 ++ L2) ++ P2;have xh:Q.length=S.card:=by simp [Q,lAp,xa,xb,zq,zr,zb];omega
         have xi:∀ z,z∈Q↔z∈S:=fun z=>by
           rw [← zz z];simp only [Q,mAp,L1,L2,mRv]
           constructor
           · rintro ((h|h)|h)
             · exact Or.inl (mOT h)
             · exact Or.inl (mOD h)
             · exact Or.inr h
           · rintro (h|h)
             · have:=(mAp.mp (show z∈P1.take (i+1) ++ P1.drop (i+1) by rw [tAD];exact h))
               exact Or.inl this
             · exact Or.inr h
         exact ⟨Q,xg,xh,xi,
           fun _=>by
             simp only [Q];rw [gAL (by simp [xa,xb]),gAL (by omega)]
             simp [L1,gTk,zx],
           fun hl=>by
             simp only [Q];rw [gAR (by simp [xa,xb,zq,zr,zb] at hl ⊢;omega)]
             rw [← zy];congr 1;simp [xa,xb,zq,zr,zb] at hl ⊢;omega⟩
       · by_cases hsw2:∃ (j:ℕ) (hj:j+1<P2.length),H.Adj x P2[j]∧H.Adj y P2[j+1]
         · obtain ⟨j,hj,hax,hby⟩:=hsw2
           let R1:=(P2.take (j+1)).reverse
           let R2:=P2.drop (j+1);have xj:R1.length=j+1:=by simp [R1,lRv,lTk];omega
           have xk:R2.length=P2.length-(j+1):=by simp [R2,lDr]
           have xl:IP H R1:=iPR (iPTk zt (j+1));have xm:IP H R2:=iPDr zt (j+1);have xn:∀ z∈R1,z∉R2:=fun z hz1 hz2=>by
             obtain ⟨j1,hj1,rfl⟩:=gOM (mRv.mp hz1)
             obtain ⟨j2,hj2,he⟩:=gOM hz2
             rw [lTk] at hj1;rw [xk] at hj2;simp only [gTk,R2,gDr] at he;have:=cFV ((nI zt.1) (a₁:=⟨j+1+j2,by omega⟩) (a₂:=⟨j1,by omega⟩) he)
             dsimp at this;omega
           have xo:IP H (R1 ++ R2):=iPA xl xm xn fun h1 h2=>by
             rw [gLE,hGE];simp only [R1,lRv,gRv,lTk,gTk,R2,gDr];have e1:P2[min (j+1) P2.length-1-(min (j+1) P2.length-1)]=P2[0]:=by congr 1;omega
             have e2:P2[j+1+0]=P2[j+1]:=by congr 1
             rw [e1,e2,zw];exact hby
           have xg:IP H (P1 ++ (R1 ++ R2)):=iPA zs xo
             (fun z hz1 hz2=>zu z hz1 ((mAp.mp hz2).elim (fun h=>mOT (mRv.mp h)) mOD))
             (fun h1 h2=>by
               rw [gLE,hGE,gAL (by simp [xj])]
               simp only [R1,gRv,lTk,gTk];have e1:P1[P1.length-1]=P1[i0]:=by congr 1;omega
               have e2:P2[min (j+1) P2.length-1-0]=P2[j]:=by congr 1;omega
               rw [e1,zv,e2];exact hax)
           let Q:=P1 ++ (R1 ++ R2);have xh:Q.length=S.card:=by simp [Q,lAp,xj,xk,zq,zr,zb];omega
           have xi:∀ z,z∈Q↔z∈S:=fun z=>by
             rw [← zz z];simp only [Q,mAp,R1,R2,mRv]
             constructor
             · rintro (h|h|h)
               · exact Or.inl h
               · exact Or.inr (mOT h)
               · exact Or.inr (mOD h)
             · rintro (h|h)
               · exact Or.inl h
               · have:=mAp.mp (show z∈P2.take (j+1) ++ P2.drop (j+1) by rw [tAD];exact h)
                 exact Or.inr this
           exact ⟨Q,xg,xh,xi,
             fun _=>by simp only [Q];rw [gAL (by omega)];exact zx,
             fun hl=>by
               simp only [Q];rw [gAR (by simp [xj,xk,zq,zr,zb] at hl ⊢;omega),
                 gAR (by simp [xj,xk,zq,zr,zb] at hl ⊢;omega)]
               simp only [R2,gDr];rw [← zy];congr 1;simp [xj,xk,zq,zr,zb] at hl ⊢;omega⟩
         · push Not at hsw1 hsw2
           have xp:dIn H P1.toFinset x+dIn H P1.toFinset y≤P1.length:=by
             let Ix:Finset (Fin (P1.length-1)):=univ.filter fun i=>H.Adj x (P1[i.val])
             let Iy:Finset (Fin (P1.length-1)):=univ.filter fun i=>H.Adj y (P1[i.val+1])
             have xq:Disjoint Ix Iy:=dL.mpr fun i hi1 hi2=>hsw1 i.val (by omega) (fM hi1).2 (fM hi2).2
             have xr:Ix.card+Iy.card≤P1.length-1:=by
               rw [← cUD xq];exact (cLU _).trans (by simp)
             have xs:dIn H P1.toFinset x≤Ix.card:=by
               rw [← dEq H];have xt:Ix.image (fun i=>P1[i.val])=P1.toFinset.filter (H.Adj x):=by
                 ext z;simp only [Ix,mI,mF,mUv,true_and,mTF]
                 constructor
                 · rintro ⟨i,ha,rfl⟩;exact ⟨gM _,ha⟩
                 · rintro ⟨hz,ha⟩
                   obtain ⟨j,hj,rfl⟩:=gOM hz
                   have xu:j≠i0:=fun he=>H.loopless.irrefl x (by subst he;rwa [zv] at ha)
                   exact ⟨⟨j,by omega⟩,ha,rfl⟩
               rw [← xt];exact cIL
             have xv:dIn H P1.toFinset y≤Iy.card+1:=by
               rw [← dEq H];have xw:P1.toFinset.filter (H.Adj y)⊆Iy.image (fun i=>P1[i.val+1])∪{P1[0]}:=by
                 intro z hz;obtain ⟨hz1,ha⟩:=fM hz
                 obtain ⟨j,hj,rfl⟩:=gOM (mTF.mp hz1)
                 by_cases xy:j=0
                 · subst xy;exact mUR _ (mSg.mpr rfl)
                 · exact mUL _ (mI.mpr ⟨⟨j-1,by omega⟩,mF.mpr ⟨mUv _,by
                    have:P1[(j-1)+1]=P1[j]'hj:=by congr 1;omega
                    rwa [this]⟩,by dsimp;congr 1;omega⟩)
               exact (cLE xw).trans ((cUL _ _).trans (by rw [cSg];exact aLAR cIL 1))
             omega
           have xx:dIn H P2.toFinset x+dIn H P2.toFinset y≤P2.length:=by
             let Jx:Finset (Fin (P2.length-1)):=univ.filter fun j=>H.Adj x (P2[j.val])
             let Jy:Finset (Fin (P2.length-1)):=univ.filter fun j=>H.Adj y (P2[j.val+1])
             have xq:Disjoint Jx Jy:=dL.mpr fun j hj1 hj2=>hsw2 j.val (by omega) (fM hj1).2 (fM hj2).2
             have xr:Jx.card+Jy.card≤P2.length-1:=by
               rw [← cUD xq];exact (cLU _).trans (by simp)
             have xv:dIn H P2.toFinset y≤Jy.card:=by
               rw [← dEq H];have xt:Jy.image (fun j=>P2[j.val+1])=P2.toFinset.filter (H.Adj y):=by
                 ext z;simp only [Jy,mI,mF,mUv,true_and,mTF]
                 constructor
                 · rintro ⟨j,ha,rfl⟩;exact ⟨gM _,ha⟩
                 · rintro ⟨hz,ha⟩
                   obtain ⟨j,hj,rfl⟩:=gOM hz
                   have xy:j≠0:=fun he=>H.loopless.irrefl y (by subst he;rwa [zw] at ha)
                   exact ⟨⟨j-1,by omega⟩,by
                    have:P2[(j-1)+1]=P2[j]'hj:=by congr 1;omega
                    rwa [this],by dsimp;congr 1;omega⟩
               rw [← xt];exact cIL
             have xs:dIn H P2.toFinset x≤Jx.card+1:=by
               rw [← dEq H];have xw:P2.toFinset.filter (H.Adj x)⊆Jx.image (fun j=>P2[j.val])∪{P2[P2.length-1]}:=by
                 intro z hz;obtain ⟨hz2,ha⟩:=fM hz
                 obtain ⟨j,hj,rfl⟩:=gOM (mTF.mp hz2)
                 by_cases hjl:j=P2.length-1
                 · subst hjl;exact mUR _ (mSg.mpr rfl)
                 · exact mUL _ (mI.mpr ⟨⟨j,by omega⟩,mF.mpr ⟨mUv _,ha⟩,rfl⟩)
               exact (cLE xw).trans ((cUL _ _).trans (by rw [cSg];exact aLAR cIL 1))
             omega
           have xz:P1.toFinset∪P2.toFinset=S:=by
             ext z;simp only [mU,mTF];exact zz z
           have ya:Disjoint P1.toFinset P2.toFinset:=
             dL.mpr fun z h1 h2=>zu z (mTF.mp h1) (mTF.mp h2)
           have yb:=dUD H ya x
           have yc:=dUD H ya y
           rw [xz] at yb yc;omega
lemma hEH {n m p:ℕ} {V:Type} [Fintype V] (G:sG V)
   (hm:2≤ m) (d:m≤ n) (hp:2≤ p) (e:n+m≤ p+1)
   (hN:fCd V=3*(p+1)+(n+m)-2)
   (f:¬ oL n m p ⊑ G∧¬ oL n m p ⊑ Gᶜ):
   (∃ C:List V,IC G C∧C.length=2*(p+1)∧
     ∃ h0:0<C.length,n+m-1≤ dIn G (univ \ C.toFinset) (C[0]'h0))∨
   (∃ C:List V,IC Gᶜ C∧C.length=2*(p+1)∧
     ∃ h0:0<C.length,n+m-1≤ dIn Gᶜ (univ \ C.toFinset) (C[0]'h0)):=by
 set k:=p+1;set s:=n+m
 by_contra hnone
 push Not at hnone
 have g:∀ C:List V,IC G C→C.length=2*k→∀ v∈C,
     dIn G (univ \ C.toFinset) v≤ s-2:=fun C hC hCl v hv=>by
   obtain ⟨i,hi,rfl⟩:=gOM hv
   let Cr:=C.drop (i%C.length) ++ C.take (i%C.length);have o:IC G Cr:=iCR hC i
   have q:Cr.length=2*k:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
   have r:Cr.toFinset=C.toFinset:=by
     ext x;simp only [mTF];exact iCMR i x
   have u:Cr[0]=C[i]'hi:=by
     dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];congr 1;simp [nML hi]
   have hlt:=hnone.1 Cr o q (by omega)
   rw [r,u] at hlt;omega
 have w:∀ C:List V,IC Gᶜ C→C.length=2*k→∀ v∈C,
     dIn Gᶜ (univ \ C.toFinset) v≤ s-2:=fun C hC hCl v hv=>by
   obtain ⟨i,hi,rfl⟩:=gOM hv
   let Cr:=C.drop (i%C.length) ++ C.take (i%C.length);have o:IC Gᶜ Cr:=iCR hC i
   have q:Cr.length=2*k:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
   have r:Cr.toFinset=C.toFinset:=by
     ext x;simp only [mTF];exact iCMR i x
   have u:Cr[0]=C[i]'hi:=by
     dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];congr 1;simp [nML hi]
   have hlt:=hnone.2 Cr o q (by omega)
   rw [r,u] at hlt;omega
 have y:∀ (H:sG V),
     (∀ C:List V,IC H C→C.length=2*k→∀ v∈C,dIn H (univ \ C.toFinset) v≤ s-2)→
     (∀ C:List V,IC Hᶜ C→C.length=2*k→∀ v∈C,dIn Hᶜ (univ \ C.toFinset) v≤ s-2)→
     ∀ C:List V,IC H C→C.length=2*k→∀ v∈C,2*k-1≤ dIn H univ v:=
   fun H xe xf C hC hCl v hv=>by
     let za:=C.toFinset
     let Z:=univ \ za
     have zb:za.card=2*k:=by rw [tFC hC.2.1,hCl]
     have zc:Z.card=k+s-2:=by
       have:=cSd (sUv za);rw [cUv,hN,zb] at this;dsimp [Z];omega
     have zd:dIn H Z v≤ s-2:=xe C hC hCl v hv
     have ze:dIn Hᶜ za v≤ dIn H Z v:=by
       by_contra hc
       have zf:dIn H Z v+1≤(za.filter (Hᶜ.Adj v)).card:=by rw [dEq Hᶜ];omega
       obtain ⟨F,hFs,hFc⟩:=exS zf
       have zg:v∉F:=fun h=>Hᶜ.loopless.irrefl v (fM (hFs h)).2
       have zh:k-1≤((za \ F).erase v).card:=by
         have h1:=cSd (hFs.trans (fSb _ _):F⊆za);rw [cEr (mS.mpr ⟨tP hv,zg⟩)];rw [h1];omega
       obtain ⟨X0,hX0s,hX0c⟩:=exS zh
       let X:=insert v X0
       have zi:v∉X0:=fun h=>(eM (hX0s h)).1 rfl
       have zj:X.card=k:=by rw [cIn zi,hX0c];omega
       have zk:X⊆za:=iSb (tP hv) (hX0s.trans (eSb _ _ |>.trans sdSb))
       have zl:Disjoint X F:=dL.mpr fun a ha hb=>
         (mIs.mp ha).elim (fun he=>zg (he ▸ hb)) (fun h=>(sM (fE (hX0s h))).2 hb)
       have zm:Disjoint X Z:=dL.mpr fun a ha hb=>(sM hb).2 (zk ha)
       obtain ⟨CX,hCX,hCXl,hCXalt⟩:=jBC Hᶜ X Z k zm (by omega) (by omega) (by omega)
         (fun a ha=>by
           have:=dCN H Z (fun h=>(sM h).2 (zk ha))
           have zn:=xe C hC hCl a (mTF.mp (zk ha));change dIn H Z a≤ s-2 at zn;omega)
       have zo:∀ x,x∈CX→ x∈X∨x∈Z:=fun x hx=>by
         obtain ⟨j,hj,rfl⟩:=gOM hx
         by_cases he:j%2=0
         · exact Or.inl ((hCXalt j hj).1 he)
         · exact Or.inr ((hCXalt j hj).2 (by omega))
       have zp:v∈CX:=by
         have zq:(univ.filter fun j:Fin k=>True).image (fun j=>CX[2*j.val])=X:=by
           refine eSC (fun x hx=>?_) ?_
           · obtain ⟨j,_,rfl⟩:=mI.mp hx;exact (hCXalt (2*j.val) (by omega)).1 (by omega)
           · rw [cII]
             · simp [zj]
             · intro i j hij;ext
               have:=cFV ((nI hCX.2.1) (a₁:=⟨2*i.val,by omega⟩) (a₂:=⟨2*j.val,by omega⟩) hij)
               dsimp at this;omega
         have zr:v∈(univ.filter fun j:Fin k=>True).image (fun j=>CX[2*j.val]):=
           zq.symm ▸ mIS v X0
         obtain ⟨j,_,hjv⟩:=mI.mp zr;rw [← hjv];exact gM _
       have zs:dIn Hᶜ (univ \ CX.toFinset) v≤ s-2:=xf CX hCX (by omega) v zp
       have zt:F⊆univ \ CX.toFinset:=fun a ha=>mS.mpr ⟨mUv a,fun h=>by
         rcases zo a (mTF.mp h) with hX|hZ
         · exact dL.mp zl hX ha
         · exact (sM hZ).2 (fM (hFs ha)).1⟩
       have zu:Z \ CX.toFinset⊆univ \ CX.toFinset:=
         fun a ha=>mS.mpr ⟨mUv a,(sM ha).2⟩
       have zv:Disjoint F (Z \ CX.toFinset):=
         dL.mpr fun a ha hb=>(sM (sM hb).1).2 (fM (hFs ha)).1
       have zw:s-2-dIn H Z v≤ dIn Hᶜ (Z \ CX.toFinset) v:=by
         have h1:=dDG Hᶜ Z (CX.toFinset∩Z) v
         rw [show Z \ (CX.toFinset∩Z)=Z \ CX.toFinset by ext z;simp only [mS,mIn];tauto] at h1
         have zx:(CX.toFinset∩Z).card≤ k:=by
           let img:=(univ:Finset (Fin k)).image fun j=>CX[2*j.val+1]
           have zq:CX.toFinset∩Z⊆img:=fun x hx=>by
             obtain ⟨j,hj,rfl⟩:=gOM (mTF.mp (mIn.mp hx).1)
             by_cases he:j%2=0
             · exact absurd ((hCXalt j hj).1 he) (fun hX=>(sM (mIn.mp hx).2).2 (zk hX))
             · exact mI.mpr ⟨⟨j / 2,by omega⟩,mUv _,by dsimp;congr 1;omega⟩
           exact (cLE zq).trans (cIL.trans (by simp))
         have zy:=dCN H Z (fun h=>(sM h).2 (tP hv))
         omega
       have zz:F.card≤ dIn Hᶜ F v:=by
         rw [← dEq Hᶜ];exact cLE fun a ha=>mF.mpr ⟨ha,(fM (hFs ha)).2⟩
       have xa:=dMn Hᶜ (uSb zt zu) v
       rw [dUD Hᶜ zv v] at xa;omega
     have xa:=dCN H Z (fun h=>(sM h).2 (tP hv))
     have xb:=dUD Hᶜ (show Disjoint za Z from dL.mpr fun a ha hb=>(sM hb).2 ha) v
     rw [uSd (sUv za)] at xb;have xc:=dCM H univ (mUv v);rw [cUv,hN] at xc;omega
 obtain ⟨W0,_,hW0c⟩:=exS (show 3*k+1≤(univ:Finset V).card by rw [cUv,hN];omega)
 have xd:∃ (H:sG V) (C:List V),(H=G∨H=Gᶜ)∧IC H C∧C.length=2*k:=by
   rcases rEC k (by omega) (G.induce (W0:Set V)) (by simpa using hW0c) with ⟨C,hC,hCl⟩|⟨C,hC,hCl⟩
   · exact ⟨G,C.map Subtype.val,Or.inl rfl,
       ⟨by simpa using hC.1,hC.2.1.map Subtype.val_injective,fun i hi=>by simpa using hC.2.2 i (by simpa using hi)⟩,
       by simp [hCl]⟩
   · exact ⟨Gᶜ,C.map Subtype.val,Or.inr rfl,
       ⟨by simpa using hC.1,hC.2.1.map Subtype.val_injective,fun i hi=>by
         have:=hC.2.2 i (by simpa using hi);simp [lMp,gMp] at this ⊢;exact ⟨this.1,this.2⟩⟩,
       by simp [hCl]⟩
 obtain ⟨H,C,hHG,hC,hCl⟩:=xd
 have xe:∀ C',IC H C'→C'.length=2*k→∀ v∈C',dIn H (univ \ C'.toFinset) v≤ s-2:=by
   rcases hHG with rfl|rfl <;> assumption
 have xf:∀ C',IC Hᶜ C'→C'.length=2*k→∀ v∈C',dIn Hᶜ (univ \ C'.toFinset) v≤ s-2:=by
   rcases hHG with rfl|rfl
   · exact w
   · intro C' hC' hC'l v hv;rw [compl_compl] at hC' ⊢;exact g C' hC' hC'l v hv
 let za:=C.toFinset
 let Z:=univ \ za
 have zb:za.card=2*k:=by rw [tFC hC.2.1,hCl]
 have zc:Z.card=k+s-2:=by
   have:=cSd (sUv za);rw [cUv,hN,zb] at this;dsimp [Z];omega
 obtain ⟨X,hXs,zj⟩:=exS (show k≤ za.card by omega)
 have xg:Disjoint X Z:=dL.mpr fun a ha hb=>(sM hb).2 (hXs ha)
 obtain ⟨CX,hCX,hCXl,hCXalt⟩:=jBC Hᶜ X Z k xg (by omega) (by omega) (by omega)
   (fun a ha=>by
     have:=dCN H Z (fun h=>(sM h).2 (hXs ha))
     have zn:=xe C hC hCl a (mTF.mp (hXs ha));change dIn H Z a≤ s-2 at zn;omega)
 let v:=CX[0];have zp:v∈CX:=gM _;have xh:v∈X:=(hCXalt 0 (by omega)).1 rfl
 have xi:v∈C:=mTF.mp (hXs xh);have xj:=y H xe xf C hC hCl v xi
 have xk:=y Hᶜ xf (fun C' hC'=>by rw [compl_compl] at hC' ⊢;exact xe C' hC') CX hCX (by omega) v zp
 have zy:=dCM H univ (mUv v);rw [cUv,hN] at zy
 omega
lemma hP2 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
   (hm:2≤ m) (d:m≤ n) (hp:2≤ p)
   (e:¬ oL n m p ⊑ G)
   (C:List V) (hC:IC G C) (f:C.length=2*(p+1))
   (g:n+m-1≤ dIn G (univ \ C.toFinset) (C[0])):
   dIn G (univ \ C.toFinset) (C[2])≤ m-2:=by
 set k:=p+1;by_contra hc
 let Z:=univ \ C.toFinset
 have j:IC G (C.drop (2%C.length) ++ C.take (2%C.length)):=iCR hC 2;have o:IP G ((C.drop (2%C.length) ++ C.take (2%C.length)).take (2*k-1)):=
   iPCT j (by simp [lAp,lDr,lTk];omega)
 let Q:=((C.drop (2%C.length) ++ C.take (2%C.length)).take (2*k-1)).reverse
 have hQ:IP G Q:=iPR o
 have q:Q.length=2*p+1:=by simp [Q,lRv,lTk,lAp,lDr];omega
 have r:∀ (i:ℕ) (hi:i<2*k-1),
     Q[i]=C[(2+(2*k-2-i))%(2*k)]'(mLt f (by omega)):=fun i hi=>by
   dsimp [Q];rw [gRv,gTk,iCGR _ _ (by omega) (by simp [lAp,lDr,lTk];omega)]
   congr 1;simp only [lTk,lAp,lDr,f,mEqL (show 2≤2*k by omega),nML (show 2<2*k by omega),mEqL (show 2*k-1≤2*k-2+2 by omega),show 2*k-1-1=2*k-2 by omega]
 have u:Q[0]=C[0]:=by
   rw [r 0 (by omega)];congr 1;rw [show 2+(2*k-2-0)=2*k by omega,nMS]
 have v:Q[2*p]=C[2]:=by
   rw [r (2*p) (by omega)];congr 1;rw [show 2+(2*k-2-2*p)=2 by omega,nML (by omega)]
 have w:C[1]∉Q:=fun hm=>by
   obtain ⟨i,hi,he⟩:=gOM hm
   rw [r i (by omega)] at he
   have:=cFV ((nI hC.2.1) (a₁:=⟨(2+(2*k-2-i))%(2*k),mLt f (by omega)⟩) (a₂:=⟨1,by omega⟩) he)
   dsimp at this;by_cases h0:i=0
   · subst h0;rw [show 2+(2*k-2-0)=2*k by omega,nMS] at this;omega
   · rw [nML (by omega)] at this;omega
 have y:∀ x∈Q,x∈C:=fun x hx=>(iCMR 2 x).mp (mOT (mRv.mp hx))
 have z:C[1]∉Z:=fun h=>(sM h).2 (tP (gM _))
 obtain ⟨M0,hM0s,hM0c⟩:=exS (show m-1≤(Z.filter (G.Adj (C[2]))).card by rw [dEq];dsimp [Z];omega)
 let M:=insert (C[1]) M0
 have za:C[1]∉M0:=fun h=>z (fM (hM0s h)).1
 have zb:M.card=m:=by rw [cIn za,hM0c];omega
 let L:=(Z.filter (G.Adj (C[0]))) \ M0;have zc:n≤L.card:=by
   have h1:=lSd M0 (Z.filter (G.Adj (C[0])));rw [dEq,hM0c] at h1;dsimp [L,Z] at h1 ⊢;omega
 exact e (bCp Q hQ q L M zc (by omega)
   (fun a ha hp=>(sM (fM (sM ha).1).1).2 (tP (y a hp)))
   (fun b hb hp=>(mIs.mp hb).elim
     (fun h2=>w (h2 ▸ hp))
     (fun h1=>(sM (fM (hM0s h1)).1).2 (tP (y b hp))))
   (dL.mpr fun a ha hb=>(mIs.mp hb).elim
     (fun h2=>z (h2 ▸ (fM (sM ha).1).1))
     (fun h1=>(sM ha).2 h1))
   (fun a ha=>by rw [u];exact (fM (sM ha).1).2)
   (fun b hb=>by
     rw [v];rcases mIs.mp hb with rfl|h1
     · have h:=hC.2.2 1 (by omega)
       have zd:(1+1)%C.length=2:=nML (by omega)
       rw [show C[(1+1)%C.length]'(nLt _ (show 0<C.length by omega))=C[2] by congr 1] at h
       exact aS h
     · exact (fM (hM0s h1)).2))
lemma hP2R {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
   (hm:2≤ m) (d:m≤ n) (hp:2≤ p)
   (e:¬ oL n m p ⊑ G)
   (C:List V) (hC:IC G C) (f:C.length=2*(p+1))
   (g:n+m-1≤ dIn G (univ \ C.toFinset) (C[0])):
   dIn G (univ \ C.toFinset) (C[2*(p+1)-2])≤ m-2:=by
 set k:=p+1;obtain ⟨Cr,hCrl,hCr,hCr_set,hCr_el⟩:=hRC (by omega) C hC f
 have i:Cr[0]=C[0]:=by rw [hCr_el 0 (by omega)];congr 1;simp [nMS]
 have j:Cr[2]=C[2*k-2]:=by
   rw [hCr_el 2 (by omega)];congr 1;exact nML (by omega)
 have:=hP2 hm d hp e Cr hCr hCrl (by rw [hCr_set,i];exact g)
 rwa [hCr_set,j] at this
lemma hPB {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
   (hm:2≤ m) (d:m≤ n) (hp:2≤ p) (e:n+m≤ p+1)
   (hN:fCd V=3*(p+1)+(n+m)-2)
   (f:¬ oL n m p ⊑ Gᶜ)
   (C:List V) (hC:IC G C) (g:C.length=2*(p+1))
   {u v:V} {X:Finset V}
   (o:X⊆C.toFinset) (q:X.card=p+1)
   (r:u∈X) (za:v∈X) (zb:u≠v)
   (zc:dIn G (univ \ C.toFinset) u≤ m-1)
   (zd:dIn G (univ \ C.toFinset) v≤ m-1)
   (ze:∀ w∈X,dIn G (univ \ C.toFinset) w≤ n+m-2):
   ((C.toFinset \ X).filter fun w=>Gᶜ.Adj u w∨Gᶜ.Adj v w).card≤
     ((univ \ C.toFinset).filter fun z=>G.Adj u z∧G.Adj v z).card:=by
 set k:=p+1;set s:=n+m
 let zf:=C.toFinset
 let Z:=univ \ zf
 have zg:zf.card=2*k:=by rw [tFC hC.2.1,g]
 have zh:Z.card=k+s-2:=by
   have:=cSd (sUv zf);rw [cUv,hN,zg] at this;dsimp [Z];omega
 let zi:sG V:=
   { Adj:=fun x y=>Gᶜ.Adj x y∧(x=u∧y∈Z→Gᶜ.Adj v y)∧(y=u∧x∈Z→Gᶜ.Adj v x)
     symm:=⟨fun _ _ ⟨h1,h2,h3⟩=>⟨aS h1,h3,h2⟩⟩
     loopless:=⟨fun x h=>Gᶜ.loopless.irrefl x h.1⟩ }
 let X':=X.erase v
 have zj:X'.card=k-1:=by rw [cEr za,q]
 have zk:u∈X':=mE.mpr ⟨zb,r⟩
 have zl:Disjoint X' Z:=dL.mpr fun a ha hb=>(sM hb).2 (o (fE ha))
 have zm:∀ w∈X',k≤ dIn zi Z w:=fun w hw=>by
   have zn:w∈zf:=o (fE hw);have zo:w∉Z:=fun h=>(sM h).2 zn
   by_cases hwu:w=u
   · subst hwu
     have zp:Z.filter (zi.Adj w)=Z.filter (fun z=>Gᶜ.Adj w z∧Gᶜ.Adj v z):=by
       ext z;simp only [mF,zi]
       constructor
       · rintro ⟨hz,h1,h2,_⟩;exact ⟨hz,h1,h2 ⟨trivial,hz⟩⟩
       · rintro ⟨hz,h1,h2⟩;exact ⟨hz,h1,fun _=>h2,fun ⟨he,_⟩=>absurd (he ▸ hz) zo⟩
     rw [← dEq zi,zp];have zq:=cNG Gᶜ Z w v;have zr:=dCN G Z zo;have zs:=dCN G Z (fun h=>(sM h).2 (o za))
     change dIn G Z w≤ m-1 at zc;change dIn G Z v≤ m-1 at zd
     calc k≤ dIn Gᶜ Z w+dIn Gᶜ Z v-Z.card:=by omega
       _≤_:=zq
       _=_:=congrArg Finset.card (by ext z;simp)
   · have zp:Z.filter (zi.Adj w)=Z.filter (Gᶜ.Adj w):=by
       ext z;simp only [mF,zi]
       constructor
       · rintro ⟨hz,h1,_,_⟩;exact ⟨hz,h1⟩
       · rintro ⟨hz,h1⟩;exact ⟨hz,h1,fun ⟨he,_⟩=>absurd he hwu,fun ⟨he,_⟩=>absurd (he ▸ hz) (fun h=>(sM h).2 (o r))⟩
     rw [← dEq zi,zp,dEq Gᶜ];have zr:=dCN G Z zo;have zt:=ze w (fE hw);change dIn G Z w≤ s-2 at zt;omega
 obtain ⟨Q,hQ,hQl,hQalt⟩:=jBC zi X' Z k zl (by omega) (by omega) (by omega) zm
 have zu:Q.length=2*k-2:=by omega
 have zv:u∈Q:=by
   let img:=(univ:Finset (Fin (k-1))).image fun j=>Q[2*j.val]
   have zw:img=X':=eSC
     (fun x hx=>by obtain ⟨j,_,rfl⟩:=mI.mp hx;exact (hQalt (2*j.val) (by omega)).1 (by omega))
     (by rw [cII]
         · simp [zj]
         · intro i j hij;ext
           have:=cFV ((nI hQ.2.1) (a₁:=⟨2*i.val,by omega⟩) (a₂:=⟨2*j.val,by omega⟩) hij)
           dsimp at this;omega)
   obtain ⟨j,_,hj⟩:=mI.mp (zw.symm ▸ zk);rw [← hj];exact gM _
 obtain ⟨iu,hiu,hiu_eq⟩:=gOM zv
 have zx:iu%2=0:=by
   by_contra hc
   exact (sM ((hQalt iu hiu).2 (by omega))).2 (o (fE (hiu_eq ▸ zk)))
 let Qr:=Q.drop (iu%Q.length) ++ Q.take (iu%Q.length);have zy:IC zi Qr:=iCR hQ iu
 have zz:Qr.length=2*k-2:=by dsimp [Qr];simp [lAp,lDr,lTk];omega
 have xa:Qr[0]=u:=by
   dsimp [Qr];rw [iCGR _ _ (by omega) (by omega),← hiu_eq];congr 1;exact nML hiu
 have xb:Qr[2*k-3]∈Z:=by
   dsimp [Qr];rw [iCGR _ _ (by omega) (by omega)]
   exact (hQalt _ (by rw [zu];exact nLt _ (show 0<2*k-2 by omega))).2 (by
     rw [zu];exact (lt_or_ge (iu+(2*k-3)) (2*k-2)).elim
       (fun h=>by rw [nML h];omega)
       (fun h=>by rw [nSM h,nML (by omega:iu+(2*k-3)-(2*k-2)<2*k-2)];omega))
 have xc:Gᶜ.Adj (Qr[2*k-3]) v:=by
   have xd:=zy.2.2 (2*k-3) (by omega)
   rw [show Qr[(2*k-3+1)%Qr.length]'(nLt _ (show 0<Qr.length by omega))=Qr[0] by
     congr 1;rw [zz,show 2*k-3+1=2*k-2 by omega,nMS]] at xd
   rw [xa] at xd;exact aS (xd.2.2 ⟨rfl,xb⟩)
 have xe:IP Gᶜ Qr:=⟨zy.2.1,fun i hi=>by
   have h:=(iPCT zy le_rfl).2 i (by simpa [List.take_length] using hi)
   simp only [List.getElem_take] at h;exact h.1⟩
 have xf:v∉Qr:=fun hv=>by
   obtain ⟨j,hj,rfl⟩:=gOM ((iCMR iu v).mp hv)
   by_cases he:j%2=0
   · exact (eM ((hQalt j hj).1 he)).1 rfl
   · exact (sM ((hQalt j hj).2 (by omega))).2 (o za)
 let P:=Qr ++ [v];have hP:IP Gᶜ P:=iPN xe xf fun _=>by
   rw [gLE];simp [zz];exact xc
 have xg:P.length=2*p+1:=by simp [P,zz];omega
 have xh:P[0]=u:=by dsimp [P];rw [gAL (by omega)];exact xa
 have xi:P[2*p]=v:=by
   dsimp [P];rw [gAR (by omega)];simp [zz]
 have xj:∀ x∈P,x∈X∨x∈Z:=fun x hx=>by
   rcases mAp.mp hx with h1|h2
   · obtain ⟨j,hj,rfl⟩:=gOM ((iCMR iu x).mp h1)
     by_cases he:j%2=0
     · exact Or.inl (fE ((hQalt j hj).1 he))
     · exact Or.inr ((hQalt j hj).2 (by omega))
   · rw [mLSg.mp h2];exact Or.inl za
 let ZP:=Qr.toFinset∩Z
 have xk:ZP.card=k-1:=by
   let img:=(univ:Finset (Fin (k-1))).image fun j=>Q[2*j.val+1]
   have zp:ZP=img:=by
     ext z;simp only [ZP,mIn,mTF,img,mI,mUv,true_and]
     rw [show z∈Qr↔z∈Q from iCMR iu z]
     constructor
     · rintro ⟨hzQ,hzZ⟩
       obtain ⟨j,hj,rfl⟩:=gOM hzQ
       by_cases he:j%2=0
       · exact absurd ((hQalt j hj).1 he) (fun h=>(sM hzZ).2 (o (fE h)))
       · exact ⟨⟨j / 2,by omega⟩,by dsimp;congr 1;omega⟩
     · rintro ⟨j,rfl⟩
       exact ⟨gM _,(hQalt (2*j.val+1) (by omega)).2 (by omega)⟩
   rw [zp,cII]
   · simp
   · intro i j hij;ext
     have:=cFV ((nI hQ.2.1) (a₁:=⟨2*i.val+1,by omega⟩) (a₂:=⟨2*j.val+1,by omega⟩) hij)
     dsimp at this;omega
 let xl:=Z \ ZP
 have xm:xl.card=s-1:=by
   have h1:=cSd (iSR:ZP⊆Z);rw [zh,xk] at h1;exact h1.trans (by omega)
 let xn:=(zf \ X)∪xl
 have xo:∀ x∈xn,x∉P:=fun x hx hp=>by
   rcases mU.mp hx with h1|h2
   · rcases xj x hp with hX|hZ
     · exact (sM h1).2 hX
     · exact (sM hZ).2 (sM h1).1
   · rcases mAp.mp hp with hQ'|hv'
     · exact (sM h2).2 (mIn.mpr ⟨tP hQ',(sM h2).1⟩)
     · exact (sM (sM h2).1).2 (o (mLSg.mp hv' ▸ za))
 let Su:=xn.filter (Gᶜ.Adj u);let Sv:=xn.filter (Gᶜ.Adj v);have xp:n≤Su.card:=by
   have h1:=dDG Gᶜ Z ZP u;rw [xk] at h1;change dIn Gᶜ Z u-(k-1)≤ dIn Gᶜ xl u at h1;have h2:dIn Gᶜ xl u≤Su.card:=by
     have:=dMn Gᶜ (sbUR:xl⊆xn) u
     rwa [show dIn Gᶜ xn u=Su.card from (dEq Gᶜ xn u).symm] at this
   have h3:=dCN G Z (fun h=>(sM h).2 (o r))
   change dIn G Z u≤ m-1 at zc;omega
 have xq:m≤Sv.card:=by
   have h1:=dDG Gᶜ Z ZP v;rw [xk] at h1;change dIn Gᶜ Z v-(k-1)≤ dIn Gᶜ xl v at h1;have h2:dIn Gᶜ xl v≤Sv.card:=by
     have:=dMn Gᶜ (sbUR:xl⊆xn) v
     rwa [show dIn Gᶜ xn v=Sv.card from (dEq Gᶜ xn v).symm] at this
   have h3:=dCN G Z (fun h=>(sM h).2 (o za))
   change dIn G Z v≤ m-1 at zd;omega
 have xr:(Su∪Sv).card≤ s-1:=by
   by_contra hc
   obtain ⟨L,M,hLs,hMs,hLc,hMc,hdj⟩:=dLv xp xq (by omega)
   exact f (bCp P hP xg L M (by omega) (by omega)
     (fun a ha=>xo a (fM (hLs ha)).1)
     (fun b hb=>xo b (fM (hMs hb)).1)
     hdj
     (fun a ha=>by rw [xh];exact (fM (hLs ha)).2)
     (fun b hb=>by rw [xi];exact (fM (hMs hb)).2))
 let Cu:=(zf \ X).filter fun w=>Gᶜ.Adj u w∨Gᶜ.Adj v w
 let Zu:=xl.filter fun z=>Gᶜ.Adj u z∨Gᶜ.Adj v z
 have xs:Cu∪Zu=Su∪Sv:=by
   ext z;simp only [Cu,Zu,Su,Sv,xn,mU,mF];tauto
 have xt:Disjoint Cu Zu:=dL.mpr fun z h1 h2=>
   (sM (sM (fM h2).1).1).2 (sM (fM h1).1).1
 have xu:s-1-(Z.filter fun z=>G.Adj u z∧G.Adj v z).card≤Zu.card:=by
   let xv:=Z.filter fun z=>G.Adj u z∧G.Adj v z
   have zw:Z.filter (fun z=>Gᶜ.Adj u z∨Gᶜ.Adj v z)⊆Zu∪ZP:=fun z hz=>by
     obtain ⟨hzZ,hbz⟩:=fM hz
     by_cases hzp:z∈ZP
     · exact mUR _ hzp
     · exact mUL _ (mF.mpr ⟨mS.mpr ⟨hzZ,hzp⟩,hbz⟩)
   have xw:Z.filter (fun z=>Gᶜ.Adj u z∨Gᶜ.Adj v z)∪xv=Z:=by
     ext z;simp only [xv,mU,mF,cpAd]
     constructor
     · rintro (⟨hz,_⟩|⟨hz,_⟩) <;> exact hz
     · intro hz
       by_cases h1:G.Adj u z
       · by_cases h2:G.Adj v z
         · exact Or.inr ⟨hz,h1,h2⟩
         · exact Or.inl ⟨hz,Or.inr ⟨fun he=>(sM hz).2 (he ▸ o za),h2⟩⟩
       · exact Or.inl ⟨hz,Or.inl ⟨fun he=>(sM hz).2 (he ▸ o r),h1⟩⟩
   have xx:Disjoint (Z.filter (fun z=>Gᶜ.Adj u z∨Gᶜ.Adj v z)) xv:=
     dL.mpr fun z h1 h2=>(fM h1).2.elim
       (fun hb=>hb.2 (fM h2).2.1)
       (fun hb=>hb.2 (fM h2).2.2)
   have xy:=cUD xx;rw [xw] at xy
   have xz:=(cLE zw).trans (cUL Zu ZP);rw [zh] at xy;rw [xk] at xz;dsimp [xv] at xy;omega
 rw [← xs,cUD xt] at xr;dsimp [Cu,zf,Z] at xr xu ⊢;omega
lemma hS1 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
   (hm:2≤ m) (e:m≤ n) (hp:2≤ p)
   (f:¬ oL n m p ⊑ G)
   (C:List V) (hC:IC G C) (g:C.length=2*(p+1))
   (o:n+m-1≤ dIn G (univ \ C.toFinset) (C[0]))
   {d:ℕ} (hd1:3≤ d) (hd2:d≤2*(p+1)-1)
   (q:m≤ dIn G (univ \ C.toFinset) (C[d])):
   Gᶜ.Adj (C[2]) (C[(d+1)%(2*(p+1))]'(mLt g (by omega))):=by
 set k:=p+1;let Z:=univ \ C.toFinset
 have r:C[2]≠C[(d+1)%(2*k)]'(mLt g (by omega)):=fun h=>by
   have:=cFV ((nI hC.2.1)
     (a₁:=⟨2,by omega⟩) (a₂:=⟨(d+1)%(2*k),mLt g (by omega)⟩) h)
   dsimp at this;by_cases hl:d=2*k-1
   · subst hl;rw [show 2*k-1+1=2*k by omega,nMS] at this;omega
   · rw [nML (by omega)] at this;omega
 refine ⟨r,fun hred=>?_⟩
 have u:∃ Q:List V,IP G Q∧Q.length=2*p+1∧
     (∀ h0:0<Q.length,Q[0]'h0=C[0])∧
     (∀ hl:2*p<Q.length,Q[2*p]'hl=C[d])∧
     C[1]∉Q∧(∀ x∈Q,x∈C):=by
   by_cases hl:d=2*k-1
   · subst hl
     have v:(2*k-1+1)%(2*k)=0:=by rw [show 2*k-1+1=2*k by omega,nMS]
     have w:G.Adj (C[0]) (C[2]):=by
       have:=aS hred;rwa [show C[(2*k-1+1)%(2*k)]'(mLt g (by omega))=C[0] by congr 1] at this
     let y:=(C.drop (2%C.length) ++ C.take (2%C.length)).take (2*k-2);have z:y.length=2*k-2:=by simp [y,lTk,lAp,lDr];omega
     have za:IP G y:=iPCT (iCR hC 2) (by simp [lAp,lDr,lTk];omega)
     have zb:∀ (i:ℕ) (hi:i<2*k-2),y[i]=C[2+i]:=fun i hi=>by
       dsimp [y];rw [gTk,iCGR _ _ (by omega) (by omega)];congr 1;exact nML (by omega)
     have zc:C[0]∉y:=fun hm=>by
       obtain ⟨i,hi,he⟩:=gOM hm;rw [zb i (by omega)] at he
       have:=cFV ((nI hC.2.1) (a₁:=⟨2+i,by omega⟩) (a₂:=⟨0,by omega⟩) he);dsimp at this;omega
     have zd:C[1]∉y:=fun hm=>by
       obtain ⟨i,hi,he⟩:=gOM hm;rw [zb i (by omega)] at he
       have:=cFV ((nI hC.2.1) (a₁:=⟨2+i,by omega⟩) (a₂:=⟨1,by omega⟩) he);dsimp at this;omega
     let Q:=C[0] :: y
     refine ⟨Q,iPC za zc (fun _=>by rw [hGE,zb 0 (by omega)];exact w),
       by simp [Q,z];omega,fun _=>rfl,
       fun _=>by
         have he:Q[2*p]'(by simp [Q,z];omega)=Q[(2*k-3)+1]'(by simp [Q,z];omega):=by congr 1;omega
         rw [he];dsimp only [Q];rw [gCS,zb (2*k-3) (by omega)];congr 1;omega,
       fun hm=>(mCs.mp hm).elim (fun he=>by
         have:=cFV ((nI hC.2.1) (a₁:=⟨1,by omega⟩) (a₂:=⟨0,by omega⟩) he);dsimp at this;omega) zd,
       fun x hx=>(mCs.mp hx).elim (fun he=>he ▸ gM _) (fun hx'=>(iCMR 2 x).mp (mOT hx'))⟩
   · have ze:G.Adj (C[d+1]) (C[2]):=by
       have:=aS hred;rwa [show C[(d+1)%(2*k)]'(mLt g (by omega))=C[d+1] by congr 1;exact nML (by omega)] at this
     let P1:=((C.drop ((d+1)%C.length) ++ C.take ((d+1)%C.length)).take (2*k-d)).reverse
     let P2:=(C.drop (2%C.length) ++ C.take (2%C.length)).take (d-1);have zf:P1.length=2*k-d:=by simp [P1,lRv,lTk,lAp,lDr];omega
     have zg:P2.length=d-1:=by simp [P2,lTk,lAp,lDr];omega
     have zh:IP G P1:=iPR (iPCT (iCR hC (d+1)) (by simp [lAp,lDr,lTk];omega))
     have zi:IP G P2:=iPCT (iCR hC 2) (by simp [lAp,lDr,lTk];omega)
     have zj:∀ (i:ℕ) (hi:i<2*k-d),
         P1[i]=C[(d+1+(2*k-d-1-i))%(2*k)]'(mLt g (by omega)):=fun i hi=>by
       dsimp [P1];rw [gRv,gTk,iCGR _ _ (by omega) (by simp [lAp,lDr,lTk];omega)]
       congr 1;simp only [lTk,lAp,lDr,g,nML (show d+1<2*k by omega),mEqL (show d+1≤2*k by omega),mEqL (show 2*k-d≤2*k-(d+1)+(d+1) by omega)]
     have zk:∀ (i:ℕ) (hi:i< d-1),P2[i]=C[2+i]:=fun i hi=>by
       dsimp [P2];rw [gTk,iCGR _ _ (by omega) (by omega)];congr 1;exact nML (by omega)
     have zl:∀ x∈P1,∃ (idx:ℕ) (hidx:idx=0∨d+1≤ idx) (hlt:idx<2*k),C[idx]'(g ▸ hlt)=x:=
       fun x hx=>by
         obtain ⟨i,hi,rfl⟩:=gOM hx;rw [zj i (by omega)]
         by_cases h0:i=0
         · subst h0;exact ⟨0,Or.inl rfl,by omega,by congr 1;rw [show d+1+(2*k-d-1-0)=2*k by omega,nMS]⟩
         · exact ⟨d+1+(2*k-d-1-i),Or.inr (by omega),by omega,by congr 1;exact (nML (by omega)).symm⟩
     have zm:∀ x∈P1,x∉P2:=fun x hx1 hx2=>by
       obtain ⟨idx,hidx,hlt,rfl⟩:=zl x hx1
       obtain ⟨j,hj,he⟩:=gOM hx2;rw [zk j (by omega)] at he
       have:=cFV ((nI hC.2.1) (a₁:=⟨2+j,by omega⟩) (a₂:=⟨idx,by omega⟩) he);dsimp at this
       rcases hidx with rfl|hge <;> omega
     let Q:=P1 ++ P2;have zn:IP G Q:=iPA zh zi zm fun _ _=>by
       rw [gLE,hGE,zj (P1.length-1) (by omega),zk 0 (by omega)]
       rw [show C[(d+1+(2*k-d-1-(P1.length-1)))%(2*k)]'(mLt g (by omega))=C[d+1] by
         congr 1;rw [show d+1+(2*k-d-1-(P1.length-1))=d+1 by omega,nML (by omega)]]
       exact ze
     refine ⟨Q,zn,by simp [Q,zf,zg];omega,
       fun _=>by
         dsimp [Q];rw [gAL (by omega),zj 0 (by omega)]
         congr 1;rw [show d+1+(2*k-d-1-0)=2*k by omega,nMS],
       fun _=>by
         dsimp [Q];rw [gAR (by omega),zk (2*p-P1.length) (by omega)];congr 1;omega,
       fun hm=>by
         rcases mAp.mp hm with h1|h2
         · obtain ⟨idx,hidx,hlt,he⟩:=zl _ h1
           have:=cFV ((nI hC.2.1) (a₁:=⟨idx,by omega⟩) (a₂:=⟨1,by omega⟩) he);dsimp at this
           rcases hidx with rfl|hge <;> omega
         · obtain ⟨j,hj,he⟩:=gOM h2;rw [zk j (by omega)] at he
           have:=cFV ((nI hC.2.1) (a₁:=⟨2+j,by omega⟩) (a₂:=⟨1,by omega⟩) he);dsimp at this;omega,
       fun x hx=>(mAp.mp hx).elim (fun h1=>(iCMR (d+1) x).mp (mOT (mRv.mp h1)))
         (fun h2=>(iCMR 2 x).mp (mOT h2))⟩
 obtain ⟨Q,hQ,hQl,hQ0,hQlast,h1_not_Q,hQ_sub_C⟩:=u
 obtain ⟨M,hMs,hMc⟩:=exS (show m≤(Z.filter (G.Adj (C[d]))).card by rw [dEq];dsimp [Z];exact q)
 let zo:=Z.filter (G.Adj (C[0]))∪{C[1]}
 have zp:C[1]∉Z:=fun h=>(sM h).2 (tP (gM _))
 have zq:n≤(zo \ M).card:=by
   have zr:Disjoint (Z.filter (G.Adj (C[0]))) {C[1]}:=
     dSR.mpr fun h=>zp (fM h).1
   have zs:=cUD zr;rw [cSg,dEq] at zs
   have h2:=lSd M zo;dsimp [zo,Z] at zs h2 ⊢;omega
 exact f (bCp Q hQ hQl (zo \ M) M zq (by omega)
   (fun a ha hp=>(mU.mp (sM ha).1).elim
     (fun h1=>(sM (fM h1).1).2 (tP (hQ_sub_C a hp)))
     (fun h2=>h1_not_Q (mSg.mp h2 ▸ hp)))
   (fun b hb hp=>(sM (fM (hMs hb)).1).2 (tP (hQ_sub_C b hp)))
   (dL.mpr fun a ha hb=>(sM ha).2 hb)
   (fun a ha=>by
     rw [hQ0 (by omega)]
     rcases mU.mp (sM ha).1 with h1|h2
     · exact (fM h1).2
     · rw [mSg.mp h2];have h:=hC.2.2 0 (by omega)
       rwa [show C[(0+1)%C.length]'(nLt _ (show 0<C.length by omega))=C[1] by congr 1;exact nML (by omega)] at h)
   (fun b hb=>by rw [hQlast (by omega)];exact (fM (hMs hb)).2))
set_option maxHeartbeats 400000 in
lemma h1_switch2 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
   (hm:2≤ m) (e:m≤ n) (hp:2≤ p)
   (f:¬ oL n m p ⊑ G)
   (C:List V) (hC:IC G C) (g:C.length=2*(p+1))
   (o:n+m-1≤ dIn G (univ \ C.toFinset) (C[0]))
   {d:ℕ} (hd1:3≤ d) (hd2:d≤2*(p+1)-3)
   (q:m≤ dIn G (univ \ C.toFinset) (C[d])):
   Disjoint ((univ \ C.toFinset).filter (G.Adj (C[2])))
           ((univ \ C.toFinset).filter (G.Adj (C[d+2]))):=by
 set k:=p+1;let Z:=univ \ C.toFinset
 refine dL.mpr fun z hz1 hz2=>?_
 have r:z∈Z:=(fM hz1).1;have u:G.Adj (C[2]) z:=(fM hz1).2;have v:G.Adj (C[d+2]) z:=(fM hz2).2;have w:z∉C:=fun h=>(sM r).2 (tP h)
 let P1:=((C.drop ((d+2)%C.length) ++ C.take ((d+2)%C.length)).take (2*k-d-1)).reverse
 let P2:=(C.drop (2%C.length) ++ C.take (2%C.length)).take (d-1);have y:P1.length=2*k-d-1:=by simp [P1,lRv,lTk,lAp,lDr];omega
 have za:P2.length=d-1:=by simp [P2,lTk,lAp,lDr];omega
 have zb:IP G P1:=iPR (iPCT (iCR hC (d+2)) (by simp [lAp,lDr,lTk];omega))
 have zc:IP G P2:=iPCT (iCR hC 2) (by simp [lAp,lDr,lTk];omega)
 have zd:∀ (i:ℕ) (hi:i<2*k-d-1),
     P1[i]=C[(d+2+(2*k-d-2-i))%(2*k)]'(mLt g (by omega)):=fun i hi=>by
   dsimp [P1];rw [gRv,gTk,iCGR _ _ (by omega) (by simp [lAp,lDr,lTk];omega)]
   congr 1;simp only [lTk,lAp,lDr,g,nML (show d+2<2*k by omega),mEqL (show d+2≤2*k by omega),mEqL (show 2*k-d-1≤2*k-(d+2)+(d+2) by omega),show 2*k-d-1-1=2*k-d-2 by omega]
 have ze:∀ (i:ℕ) (hi:i< d-1),P2[i]=C[2+i]:=fun i hi=>by
   dsimp [P2];rw [gTk,iCGR _ _ (by omega) (by omega)];congr 1;exact nML (by omega)
 have zf:∀ x∈P1,∃ (idx:ℕ) (hidx:idx=0∨d+2≤ idx) (hlt:idx<2*k),C[idx]'(g ▸ hlt)=x:=
   fun x hx=>by
     obtain ⟨i,hi,rfl⟩:=gOM hx;rw [zd i (by omega)]
     by_cases h0:i=0
     · subst h0;exact ⟨0,Or.inl rfl,by omega,by congr 1;rw [show d+2+(2*k-d-2-0)=2*k by omega,nMS]⟩
     · exact ⟨d+2+(2*k-d-2-i),Or.inr (by omega),by omega,by congr 1;exact (nML (by omega)).symm⟩
 have zg:∀ x∈P1,x∉P2:=fun x hx1 hx2=>by
   obtain ⟨idx,hidx,hlt,rfl⟩:=zf x hx1
   obtain ⟨j,hj,he⟩:=gOM hx2;rw [ze j (by omega)] at he
   have:=cFV ((nI hC.2.1) (a₁:=⟨2+j,by omega⟩) (a₂:=⟨idx,by omega⟩) he);dsimp at this
   rcases hidx with rfl|hge <;> omega
 have zh:z∉P1:=fun h=>w ((iCMR (d+2) z).mp (mOT (mRv.mp h)))
 have zi:z∉P2:=fun h=>w ((iCMR 2 z).mp (mOT h))
 let Q:=P1 ++ (z :: P2);have zj:IP G Q:=iPA zb
   (iPC zc zi fun _=>by rw [hGE,ze 0 (by omega)];exact aS u)
   (fun x hx1 hx2=>(mCs.mp hx2).elim (fun he=>zh (he ▸ hx1)) (zg x hx1))
   (fun _ _=>by
     rw [gLE,hGE,zd (P1.length-1) (by omega)]
     rw [show C[(d+2+(2*k-d-2-(P1.length-1)))%(2*k)]'(mLt g (by omega))=C[d+2] by
       congr 1;rw [show d+2+(2*k-d-2-(P1.length-1))=d+2 by omega,nML (by omega)]]
     exact v)
 have zk:Q.length=2*p+1:=by simp [Q,y,za];omega
 have zl:Q[0]=C[0]:=by
   dsimp [Q];rw [gAL (by omega),zd 0 (by omega)]
   congr 1;rw [show d+2+(2*k-d-2-0)=2*k by omega,nMS]
 have zm:Q[2*p]=C[d]:=by
   dsimp [Q];rw [gAR (by omega)]
   have he:(z :: P2)[2*p-P1.length]'(by simp [za];omega)=(z :: P2)[(d-2)+1]'(by simp [za];omega):=by
     congr 1;omega
   rw [he,gCS,ze (d-2) (by omega)];congr 1;omega
 have zn:∀ j (hj:j=1∨j=d+1),C[j]∉Q:=fun j hj hm=>by
   rcases mAp.mp hm with h1|h2
   · obtain ⟨idx,hidx,hlt,he⟩:=zf _ h1
     have:=cFV ((nI hC.2.1) (a₁:=⟨idx,by omega⟩) (a₂:=⟨j,by omega⟩) he);dsimp at this
     rcases hj with rfl|rfl <;> rcases hidx with rfl|hge <;> omega
   · rcases mCs.mp h2 with he|h2'
     · exact w (he ▸ gM _)
     · obtain ⟨i,hi,he⟩:=gOM h2';rw [ze i (by omega)] at he
       have:=cFV ((nI hC.2.1) (a₁:=⟨2+i,by omega⟩) (a₂:=⟨j,by omega⟩) he);dsimp at this
       rcases hj with rfl|rfl <;> omega
 have zo:∀ x∈Q,x∈C∨x=z:=fun x hx=>
   (mAp.mp hx).elim (fun h1=>Or.inl ((iCMR (d+2) x).mp (mOT (mRv.mp h1))))
     (fun h2=>(mCs.mp h2).elim (fun he=>Or.inr he) (fun h2'=>Or.inl ((iCMR 2 x).mp (mOT h2'))))
 let R0:=(Z.filter (G.Adj (C[0]))).erase z
 let Rd:=(Z.filter (G.Adj (C[d]))).erase z
 let Su:=R0∪{C[1]}
 let Sv:=Rd∪{C[d+1]}
 have zp:C[1]∉Z:=fun h=>(sM h).2 (tP (gM _))
 have zq:C[d+1]∉Z:=fun h=>(sM h).2 (tP (gM _))
 have zr:C[1]≠C[d+1]:=fun h=>by
   have:=cFV ((nI hC.2.1) (a₁:=⟨1,by omega⟩) (a₂:=⟨d+1,by omega⟩) h);dsimp at this;omega
 have zs:n≤Su.card:=by
   have zt:Disjoint R0 {C[1]}:=dSR.mpr fun h=>zp (fM (fE h)).1
   rw [cUD zt,cSg];have:(Z.filter (G.Adj (C[0]))).card-1≤R0.card:=
     (em (z∈Z.filter (G.Adj (C[0])))).elim (fun h=>by dsimp [R0];rw [cEr h]) (fun h=>by dsimp [R0];rw [eENM h];omega)
   rw [dEq] at this;dsimp [Z] at this;omega
 have zu:m≤Sv.card:=by
   have zt:Disjoint Rd {C[d+1]}:=dSR.mpr fun h=>zq (fM (fE h)).1
   rw [cUD zt,cSg];have:(Z.filter (G.Adj (C[d]))).card-1≤Rd.card:=
     (em (z∈Z.filter (G.Adj (C[d])))).elim (fun h=>by dsimp [Rd];rw [cEr h]) (fun h=>by dsimp [Rd];rw [eENM h];omega)
   rw [dEq] at this;dsimp [Z] at this;omega
 have zv:n+m≤(Su∪Sv).card:=by
   have zw:Su∪Sv ⊇ R0∪{C[1],C[d+1]}:=by
     intro x hx;simp only [Su,Sv,mU,mIs,mSg] at hx ⊢;tauto
   have zt:Disjoint R0 {C[1],C[d+1]}:=dL.mpr fun x hx hy=>
     (mIs.mp hy).elim (fun he=>zp (he ▸ (fM (fE hx)).1))
       (fun he=>zq (mSg.mp he ▸ (fM (fE hx)).1))
   have hc:=cLE zw;rw [cUD zt,cIn (by simp [zr]),cSg] at hc
   have:(Z.filter (G.Adj (C[0]))).card-1≤R0.card:=
     (em (z∈Z.filter (G.Adj (C[0])))).elim (fun h=>by dsimp [R0];rw [cEr h]) (fun h=>by dsimp [R0];rw [eENM h];omega)
   rw [dEq] at this;dsimp [Z] at this;omega
 obtain ⟨L,M,hLs,hMs,hLc,hMc,zt⟩:=dLv zs zu zv
 exact f (bCp Q zj zk L M (by omega) (by omega)
   (fun a ha hp=>(mU.mp (hLs ha)).elim
     (fun h1=>(zo a hp).elim (fun hC'=>(sM (fM (fE h1)).1).2 (tP hC')) (fun hz'=>(eM h1).1 hz'))
     (fun h2=>zn 1 (Or.inl rfl) (mSg.mp h2 ▸ hp)))
   (fun b hb hp=>(mU.mp (hMs hb)).elim
     (fun h1=>(zo b hp).elim (fun hC'=>(sM (fM (fE h1)).1).2 (tP hC')) (fun hz'=>(eM h1).1 hz'))
     (fun h2=>zn (d+1) (Or.inr rfl) (mSg.mp h2 ▸ hp)))
   zt
   (fun a ha=>by
     rw [zl];rcases mU.mp (hLs ha) with h1|h2
     · exact (fM (fE h1)).2
     · rw [mSg.mp h2];have h:=hC.2.2 0 (by omega)
       rwa [show C[(0+1)%C.length]'(nLt _ (show 0<C.length by omega))=C[1] by congr 1;exact nML (by omega)] at h)
   (fun b hb=>by
     rw [zm];rcases mU.mp (hMs hb) with h1|h2
     · exact (fM (fE h1)).2
     · rw [mSg.mp h2];have h:=hC.2.2 d (by omega)
       rwa [show C[(d+1)%C.length]'(nLt _ (show 0<C.length by omega))=C[d+1] by congr 1;exact nML (by omega)] at h))
lemma hHL {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
   (hm:2≤ m) (e:m≤ n) (hp:2≤ p) (f:n+m≤ p+1)
   (hN:fCd V=3*(p+1)+(n+m)-2)
   (g:¬ oL n m p ⊑ G∧¬ oL n m p ⊑ Gᶜ)
   (C:List V) (hC:IC G C) (o:C.length=2*(p+1))
   (q:n+m-1≤ dIn G (univ \ C.toFinset) (C[0])):
   (C.toFinset.filter fun v=>n+m-1≤ dIn G (univ \ C.toFinset) v).card≤ p:=by
 set k:=p+1;set s:=n+m
 let u:=C.toFinset
 let Z:=univ \ u
 let y:=u.filter fun v=>s-1≤ dIn G Z v
 have za:u.card=2*k:=by rw [tFC hC.2.1,o]
 have zb:∀ (i:ℕ) (hi:i<2*k),C[i]∈y→
     dIn G Z (C[(i+2)%(2*k)]'(mLt o (by omega)))≤ m-2:=fun i hi hiH=>by
   let Cr:=C.drop (i%C.length) ++ C.take (i%C.length);have zc:IC G Cr:=iCR hC i
   have zd:Cr.length=2*k:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
   have ze:Cr.toFinset=u:=by ext x;simp only [u,mTF];exact iCMR i x
   have zf:Cr[0]=C[i]:=by
     dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];congr 1;rw [o];exact nML hi
   have zg:Cr[2]=C[(i+2)%(2*k)]'(mLt o (by omega)):=by
     dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];congr 1;simp [o]
   have:=hP2 hm e hp g.1 Cr zc zd (by rw [ze,zf];exact (fM hiH).2)
   rwa [ze,zg] at this
 have zh:∀ (i:ℕ) (hi:i<2*k),C[i]∈y→
     C[(i+2)%(2*k)]'(mLt o (by omega))∉y:=fun i hi hiH h2=>by
   have:=zb i hi hiH;have:=(fM h2).2;omega
 have zi:∀ (r:ℕ) (hr:r<2),
     ((univ:Finset (Fin k)).filter fun j=>C[2*j.val+r]∈y).card≤ k / 2:=
   fun r hr=>by
     let S:=(univ:Finset (Fin k)).filter fun j=>C[2*j.val+r]∈y
     let S':=S.image fun j:Fin k=>(⟨(j.val+1)%k,nLt _ (show 0< k by omega)⟩:Fin k)
     have zj:S'.card=S.card:=by
       rw [cII];intro a b hab;have hv:=cFV hab;dsimp at hv;ext
       by_cases h1:a.val+1=k <;> by_cases h2:b.val+1=k
       · omega
       · rw [h1,nMS,nML (by omega)] at hv;omega
       · rw [h2,nMS,nML (by omega)] at hv;omega
       · rw [nML (by omega),nML (by omega)] at hv;omega
     have zk:Disjoint S S':=dL.mpr fun a ha hb=>by
       obtain ⟨j,hj,rfl⟩:=mI.mp hb
       have zl:(2*((j.val+1)%k)+r)=(2*j.val+r+2)%(2*k):=by
         by_cases h1:j.val+1=k
         · rw [h1,nMS,show 2*j.val+r+2=r+2*k by omega,nAR,nML (by omega)];omega
         · rw [nML (by omega),nML (by omega)];omega
       have:=zh (2*j.val+r) (by omega) (fM hj).2
       exact this (by simpa only [zl] using (fM ha).2)
     have zm:=cLU (S∪S');rw [cUD zk,zj,cFin] at zm;change S.card≤ k / 2;omega
 let Se:=(univ:Finset (Fin k)).filter fun j=>C[2*j.val]∈y
 let So:=(univ:Finset (Fin k)).filter fun j=>C[2*j.val+1]∈y
 have zn:y.card=Se.card+So.card:=by
   let Ie:=Se.image fun j=>C[2*j.val]
   let Io:=So.image fun j=>C[2*j.val+1]
   have zk:Disjoint Ie Io:=dL.mpr fun x hx hy=>by
     obtain ⟨a,_,rfl⟩:=mI.mp hx;obtain ⟨b,_,he⟩:=mI.mp hy
     have:=cFV ((nI hC.2.1) (a₁:=⟨2*b.val+1,by omega⟩) (a₂:=⟨2*a.val,by omega⟩) he)
     dsimp at this;omega
   have hu:Ie∪Io=y:=by
     ext x;simp only [Ie,Io,Se,So,mU,mI,mF,mUv,true_and]
     constructor
     · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩) <;> exact hj
     · intro hx;obtain ⟨i,hi,rfl⟩:=gOM (mTF.mp (fM hx).1)
       by_cases he:i%2=0
       · exact Or.inl ⟨⟨i / 2,by omega⟩,by simpa [show 2*(i / 2)=i by omega] using hx,by dsimp;congr 1;omega⟩
       · exact Or.inr ⟨⟨i / 2,by omega⟩,by simpa [show 2*(i / 2)+1=i by omega] using hx,by dsimp;congr 1;omega⟩
   have zo:Ie.card=Se.card:=by
     rw [cII];intro a b hab;ext
     have:=cFV ((nI hC.2.1) (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨2*b.val,by omega⟩) hab)
     dsimp at this;omega
   have zp:Io.card=So.card:=by
     rw [cII];intro a b hab;ext
     have:=cFV ((nI hC.2.1) (a₁:=⟨2*a.val+1,by omega⟩) (a₂:=⟨2*b.val+1,by omega⟩) hab)
     dsimp at this;omega
   rw [← hu,cUD zk,zo,zp]
 have zq:Se.card≤ k / 2:=by simpa only [aZr] using zi 0 (by omega)
 have zr:So.card≤ k / 2:=zi 1 (by omega)
 by_contra hc
 change ¬ y.card≤ p at hc
 have zs:y.card=k:=by omega
 have zt:Se.card=k / 2:=by omega
 have zu:So.card=k / 2:=by omega
 have zv:k%2=0:=by omega
 have zw:∀ (S:Finset (Fin k)),S.card=k / 2→
     (∀ j:Fin k,j∈S→(⟨(j.val+1)%k,nLt _ (show 0< k by omega)⟩:Fin k)∉S)→
     (∀ j:Fin k,j∈S↔j.val%2=0)∨(∀ j:Fin k,j∈S↔j.val%2=1):=by
   intro S hSc hnoS
   let S':=S.image fun j:Fin k=>(⟨(j.val+1)%k,nLt _ (show 0< k by omega)⟩:Fin k)
   have zx:S'.card=k / 2:=by
     rw [cII]
     · exact hSc
     · intro a b hab;have hv:=cFV hab;dsimp at hv;ext
       by_cases h1:a.val+1=k <;> by_cases h2:b.val+1=k
       · omega
       · rw [h1,nMS,nML (by omega)] at hv;omega
       · rw [h2,nMS,nML (by omega)] at hv;omega
       · rw [nML (by omega),nML (by omega)] at hv;omega
   have zk:Disjoint S S':=dL.mpr fun a ha hb=>by
     obtain ⟨b,hbS,rfl⟩:=mI.mp hb;exact hnoS b hbS ha
   have hu:S∪S'=univ:=eq_univ_of_card _ (by rw [cUD zk,hSc,zx,cFin];omega)
   have zy:∀ (j:ℕ) (hj:j+1< k),(⟨j+1,hj⟩:Fin k)∈S↔(⟨j,by omega⟩:Fin k)∉S:=
     fun j hj=>by
       constructor
       · intro h1 h0;exact hnoS ⟨j,by omega⟩ h0 (by simpa [nML hj] using h1)
       · intro h0
         have zz:(⟨j+1,hj⟩:Fin k)∈S∪S':=hu.symm ▸ mUv _
         by_contra h1
         have xa:(⟨j+1,hj⟩:Fin k)∈S':=(mU.mp zz).resolve_left h1
         obtain ⟨b,hbS,hb_eq⟩:=mI.mp xa
         have hv:=cFV hb_eq;dsimp at hv
         by_cases hb1:b.val+1=k
         · rw [hb1,nMS] at hv;omega
         · rw [nML (by omega)] at hv
           exact h0 ((show (⟨j,by omega⟩:Fin k)=b by ext;dsimp;omega) ▸ hbS)
   have xb:∀ (j:ℕ) (hj:j< k),
       ((⟨j,hj⟩:Fin k)∈S↔((⟨0,by omega⟩:Fin k)∈S↔j%2=0)):=by
     intro j
     induction j with
     | zero=>intro hj;simp
     | succ t ih=>
       intro hj
       rw [zy t hj,ih (by omega)]
       by_cases h0:(⟨0,by omega⟩:Fin k)∈S <;> rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;> simp [h0,ht,Nat.add_mod]
   by_cases h0:(⟨0,by omega⟩:Fin k)∈S
   · exact Or.inl fun j=>by
       have h1:=xb j.val j.isLt;rw [Fin.eta] at h1
       exact ⟨fun hj=>(h1.mp hj).mp h0,fun hj=>h1.mpr ⟨fun _=>hj,fun _=>h0⟩⟩
   · exact Or.inr fun j=>by
       have h1:=xb j.val j.isLt;rw [Fin.eta] at h1
       constructor
       · intro hj;by_contra h2;exact h0 ((h1.mp hj).mpr (by omega))
       · intro h2;exact h1.mpr ⟨fun hh=>absurd hh h0,fun h3=>by omega⟩
 have xc:∀ j:Fin k,j∈Se↔j.val%2=0:=by
   rcases zw Se zt (fun j hj h1=>by
     have zl:(2*((j.val+1)%k))=(2*j.val+2)%(2*k):=by
       by_cases h':j.val+1=k
       · rw [h',nMS,show 2*j.val+2=2*k by omega,nMS]
       · rw [nML (by omega),nML (by omega)];omega
     exact zh (2*j.val) (by omega) (fM hj).2 (by simpa only [zl] using (fM h1).2)) with h|h
   · exact h
   · exfalso
     have xd:(⟨0,by omega⟩:Fin k)∈Se:=mF.mpr ⟨mUv _,mF.mpr ⟨tP (gM _),q⟩⟩
     have:=(h ⟨0,by omega⟩).mp xd;dsimp at this;omega
 have xe:=zw So zu (fun j hj h1=>by
   have zl:(2*((j.val+1)%k)+1)=(2*j.val+1+2)%(2*k):=by
     by_cases h':j.val+1=k
     · rw [h',nMS,show 2*j.val+1+2=1+2*k by omega,nAR,nML (by omega)]
     · rw [nML (by omega),nML (by omega)];omega
   exact zh (2*j.val+1) (by omega) (fM hj).2 (by simpa only [zl] using (fM h1).2))
 have xf:C[0]∈y:=mF.mpr ⟨tP (gM _),q⟩
 have xg:C[4]∈y:=by
   have:=(xc ⟨2,by omega⟩).mpr (by norm_num)
   exact (fM this).2
 have xh:dIn G Z (C[2])≤ m-1:=by
   have:=zb 0 (by omega) xf
   have zl:(0+2)%(2*k)=2:=nML (by omega)
   rw [show C[(0+2)%(2*k)]'(mLt o (by omega))=C[2] by congr 1] at this;omega
 have xi:dIn G Z (C[6%(2*k)]'(mLt o (by omega)))≤ m-1:=by
   have:=zb 4 (by omega) xg
   rw [show (4+2)=6 by norm_num] at this;omega
 have xj:C[2]≠C[6%(2*k)]'(mLt o (by omega)):=fun h=>by
   have:=cFV ((nI hC.2.1) (a₁:=⟨2,by omega⟩) (a₂:=⟨6%(2*k),mLt o (by omega)⟩) h)
   dsimp at this;rw [nML (by omega)] at this;omega
 have xk:Disjoint (Z.filter (G.Adj (C[2]))) (Z.filter (G.Adj (C[6%(2*k)]'(mLt o (by omega))))):=by
   have xl:m≤ dIn G Z (C[4]):=by have:=(fM xg).2;omega
   have xm:=h1_switch2 hm e hp g.1 C hC o q (d:=4) (by omega) (by omega) xl
   have xn:C[4+2]=C[6%(2*k)]'(mLt o (by omega)):=by congr 1;exact (nML (by omega)).symm
   change Disjoint ((univ \ C.toFinset).filter (G.Adj (C[2]))) ((univ \ C.toFinset).filter (G.Adj (C[6%(2*k)]'(mLt o (by omega)))))
   rwa [xn] at xm
 let X:=u \ y
 have xo:X.card=k:=by
   have h1:=cSd (fSb _ u:y⊆u);rw [za,zs] at h1;exact h1.trans (by omega)
 have xp:C[2]∈X:=mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;omega⟩
 have xq:C[6%(2*k)]'(mLt o (by omega))∈X:=
   mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;omega⟩
 have xr:=hPB hm e hp f hN g.2 C hC o sdSb xo xp xq xj xh xi
   (fun w hw=>by by_contra hc;exact (sM hw).2 (mF.mpr ⟨(sM hw).1,by dsimp [Z,u];omega⟩))
 have xs:(Z.filter fun z=>G.Adj (C[2]) z∧G.Adj (C[6%(2*k)]'(mLt o (by omega))) z).card=0:=by
   rw [cEZ];ext z;simp only [mF,nMEm,iff_false]
   rintro ⟨hzZ,h1,h2⟩;exact dL.mp xk (mF.mpr ⟨hzZ,h1⟩) (mF.mpr ⟨hzZ,h2⟩)
 have xt:u \ X=y:=by
   ext z;simp only [X,mS];constructor
   · rintro ⟨hz,hnot⟩;by_contra h;exact hnot ⟨hz,h⟩
   · intro hz;exact ⟨(fM hz).1,fun h=>h.2 hz⟩
 dsimp only [u,Z] at xs xt;rw [xs,xt] at xr;rcases xe with h1|h2
 · have xu:C[5]∈y:=(fM ((h1 ⟨2,by omega⟩).mpr (by norm_num))).2
   have xv:Gᶜ.Adj (C[2]) (C[5]):=by
     have:=hS1 hm e hp g.1 C hC o q (d:=4) (by omega) (by omega) (by have:=(fM xg).2;dsimp [Z,u] at this;omega)
     rwa [show C[(4+1)%(2*k)]'(mLt o (by omega))=C[5] by congr 1;exact nML (by omega)] at this
   have:1≤(y.filter fun w=>Gᶜ.Adj (C[2]) w∨Gᶜ.Adj (C[6%(2*k)]'(mLt o (by omega))) w).card:=
     cPs.mpr ⟨C[5],mF.mpr ⟨xu,Or.inl xv⟩⟩
   omega
 · have xw:C[3]∈y:=(fM ((h2 ⟨1,by omega⟩).mpr (by norm_num))).2
   have xv:Gᶜ.Adj (C[2]) (C[4]):=by
     have:=hS1 hm e hp g.1 C hC o q (d:=3) (by omega) (by omega) (by have:=(fM xw).2;dsimp [Z,u] at this;omega)
     rwa [show C[(3+1)%(2*k)]'(mLt o (by omega))=C[4] by congr 1;exact nML (by omega)] at this
   have:1≤(y.filter fun w=>Gᶜ.Adj (C[2]) w∨Gᶜ.Adj (C[6%(2*k)]'(mLt o (by omega))) w).card:=
     cPs.mpr ⟨C[4],mF.mpr ⟨xg,Or.inl xv⟩⟩
   omega
lemma hSF {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
   (hm:2≤ m) (e:m≤ n) (hp:2≤ p) (f:n+m≤ p+1)
   (hN:fCd V=3*(p+1)+(n+m)-2)
   (g:¬ oL n m p ⊑ G∧¬ oL n m p ⊑ Gᶜ)
   (C:List V) (hC:IC G C) (i:C.length=2*(p+1))
   (j:n+m-1≤ dIn G (univ \ C.toFinset) (C[0]))
   {d:ℕ} (hd1:3≤ d) (hd2:d≤2*(p+1)-3)
   (o:m≤ dIn G (univ \ C.toFinset) (C[d])):
   m≤ dIn G (univ \ C.toFinset) (C[d+2]):=by
 set k:=p+1;set s:=n+m
 let q:=C.toFinset
 let Z:=univ \ q
 let r:=q.filter fun v=>s-1≤ dIn G Z v
 have u:q.card=2*k:=by rw [tFC hC.2.1,i]
 have x:r.card≤ k-1:=hHL hm e hp f hN g C hC i j
 have y:dIn G Z (C[2])≤ m-2:=hP2 hm e hp g.1 C hC i j
 by_contra hlt
 change ¬ m≤ dIn G Z (C[d+2]) at hlt
 have za:dIn G Z (C[2])≤ m-1:=by omega
 have zb:dIn G Z (C[d+2])≤ m-1:=by omega
 have zc:=hS1 hm e hp g.1 C hC i j hd1 (by omega) o
 rw [show C[(d+1)%(2*k)]'(mLt i (by omega))=C[d+1] by congr 1;exact nML (by omega)] at zc
 have zd:=h1_switch2 hm e hp g.1 C hC i j hd1 hd2 o
 have ze:C[2]≠C[d+2]:=fun h=>by
   have:=cFV ((nI hC.2.1) (a₁:=⟨2,by omega⟩) (a₂:=⟨d+2,by omega⟩) h);dsimp at this;omega
 let U:=(q \ r).erase (C[d+1]);have zf:k≤U.card:=by
   have h1:(q \ r).card=q.card-r.card:=cSd (fSb _ q);have h2:(q \ r).card-1≤U.card:=
     (em (C[d+1]∈q \ r)).elim
       (fun h=>by dsimp [U];rw [cEr h]) (fun h=>by dsimp [U];rw [eENM h];omega)
   change r.card≤ p at x;omega
 have zg:C[2]∈U:=mE.mpr ⟨fun h=>by
   have:=cFV ((nI hC.2.1) (a₁:=⟨2,by omega⟩) (a₂:=⟨d+1,by omega⟩) h);dsimp at this;omega,
   mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;omega⟩⟩
 have zh:C[d+2]∈U:=mE.mpr ⟨fun h=>by
   have:=cFV ((nI hC.2.1) (a₁:=⟨d+2,by omega⟩) (a₂:=⟨d+1,by omega⟩) h);dsimp at this;omega,
   mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;omega⟩⟩
 obtain ⟨X0,hX0s,hX0c⟩:=exS (show k-2≤((U.erase (C[2])).erase (C[d+2])).card by
   rw [cEr (mE.mpr ⟨ze.symm,zh⟩),cEr zg];omega)
 let X:=insert (C[2]) (insert (C[d+2]) X0)
 have zi:X.card=k:=by
   have h1:C[d+2]∉X0:=fun h=>(eM (hX0s h)).1 rfl
   have h2:C[2]∉insert (C[d+2]) X0:=fun h=>
     (mIs.mp h).elim ze (fun h'=>(eM (fE (hX0s h'))).1 rfl)
   rw [cIn h2,cIn h1,hX0c];omega
 have zj:X⊆U:=iSb zg (iSb zh (hX0s.trans ((eSb _ _).trans (eSb _ _))));have zk:=hPB hm e hp f hN g.2 C hC i
   (zj.trans ((eSb _ _).trans sdSb)) zi (mIS _ _) (mIO (mIS _ _)) ze za zb
   (fun w hw=>by by_contra hc;exact (sM (fE (zj hw))).2 (mF.mpr ⟨(sM (fE (zj hw))).1,by dsimp [Z,q];omega⟩))
 have zl:C[d+1]∈q \ X:=mS.mpr ⟨tP (gM _),fun h=>(eM (zj h)).1 rfl⟩
 have zm:(Z.filter fun z=>G.Adj (C[2]) z∧G.Adj (C[d+2]) z).card=0:=by
   rw [cEZ];ext z;simp only [mF,nMEm,iff_false]
   rintro ⟨hzZ,h1,h2⟩;exact dL.mp zd (mF.mpr ⟨hzZ,h1⟩) (mF.mpr ⟨hzZ,h2⟩)
 have zn:1≤((q \ X).filter fun w=>Gᶜ.Adj (C[2]) w∨Gᶜ.Adj (C[d+2]) w).card:=
   cPs.mpr ⟨C[d+1],mF.mpr ⟨zl,Or.inl zc⟩⟩
 dsimp [q,Z] at zm zn;omega
set_option maxHeartbeats 400000 in
lemma hLA {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
   (hm:2≤ m) (e:m≤ n) (hp:2≤ p) (f:n+m≤ p+1)
   (hN:fCd V=3*(p+1)+(n+m)-2)
   (g:¬ oL n m p ⊑ G∧¬ oL n m p ⊑ Gᶜ)
   (C:List V) (hC:IC G C) (o:C.length=2*(p+1))
   (q:n+m-1≤ dIn G (univ \ C.toFinset) (C[0])):
   ∀ (d:ℕ) (hd:2≤ d) (hd2:d≤2*(p+1)-2),
     dIn G (univ \ C.toFinset) (C[d])≤ m-1:=by
 set k:=p+1;set s:=n+m
 let r:=C.toFinset
 let Z:=univ \ r
 let u:=r.filter fun v=>s-1≤ dIn G Z v
 have y:r.card=2*k:=by rw [tFC hC.2.1,o]
 have za:dIn G Z (C[2])≤ m-2:=hP2 hm e hp g.1 C hC o q
 have zb:dIn G Z (C[2*k-2])≤ m-2:=hP2R hm e hp g.1 C hC o q
 have zc:∀ (d:ℕ) (hd1:3≤ d) (hd2:d≤2*k-3),
     m≤ dIn G Z (C[d])→ m≤ dIn G Z (C[d+2]):=
   fun d hd1 hd2 zk=>hSF hm e hp f hN g C hC o q hd1 hd2 zk
 have zd:∀ (d:ℕ) (hd1:3≤ d) (hd2:d≤2*k-3),
     m≤ dIn G Z (C[d])→ m≤ dIn G Z (C[d-2]):=
   fun d hd1 hd2 zk=>by
     obtain ⟨Cr,zy,zx,hCr_s0,hCr_el⟩:=hRC (by omega) C hC o
     have ze:Cr.toFinset=r:=hCr_s0
     have zf:Cr[0]=C[0]:=by rw [hCr_el 0 (by omega)];congr 1;simp [nMS]
     have zg:Cr[2*k-d]=C[d]:=by
       rw [hCr_el (2*k-d) (by omega)];congr 1;rw [show 2*k-(2*k-d)=d by omega,nML (by omega)]
     have zh:Cr[2*k-d+2]=C[d-2]:=by
       rw [hCr_el (2*k-d+2) (by omega)];congr 1;rw [show 2*k-(2*k-d+2)=d-2 by omega,nML (by omega)]
     have:=hSF hm e hp f hN g Cr zx zy (by rw [ze,zf];exact q)
       (d:=2*k-d) (by omega) (by omega) (by rw [ze,zg];exact zk)
     rwa [ze,zh] at this
 have zi:∀ (t d:ℕ) (hd1:3≤ d) (hle:d+2*t≤2*k-1),
     m≤ dIn G Z (C[d])→ m≤ dIn G Z (C[d+2*t]):=by
   intro t
   induction t with
   | zero=>intro d _ _ h;simpa using h
   | succ t ih=>
     intro d hd1 hle h
     have h1:=ih d hd1 (by omega) h
     have h2:=zc (d+2*t) (by omega) (by omega) h1
     simpa [show d+2*t+2=d+2*(t+1) by omega] using h2
 have zj:∀ (t d:ℕ) (hle:1+2*t≤ d) (hd2:d≤2*k-3),
     m≤ dIn G Z (C[d])→ m≤ dIn G Z (C[d-2*t]):=by
   intro t
   induction t with
   | zero=>intro d _ _ h;simpa using h
   | succ t ih=>
     intro d hle hd2 h
     have h1:=ih d (by omega) hd2 h
     have h2:=zd (d-2*t) (by omega) (by omega) h1
     simpa [show d-2*t-2=d-2*(t+1) by omega] using h2
 intro d hd1 hd2
 by_contra hc
 have zk:m≤ dIn G Z (C[d]):=by change ¬ dIn G Z (C[d])≤ m-1 at hc;omega
 by_cases hev:d%2=0
 · by_cases h2:d=2
   · subst h2;omega
   · have zl:=zi ((2*k-2-d) / 2) d (by omega) (by omega) zk
     rw [show C[d+2*((2*k-2-d) / 2)]=C[2*k-2] by congr 1;omega] at zl
     omega
 · have zm:∀ (j:ℕ) (hj:j< k),m≤ dIn G Z (C[2*j+1]):=fun j hj=>by
     by_cases hle:d≤2*j+1
     · have:=zi ((2*j+1-d) / 2) d (by omega) (by omega) zk
       rwa [show C[d+2*((2*j+1-d) / 2)]=C[2*j+1] by congr 1;omega] at this
     · have:=zj ((d-(2*j+1)) / 2) d (by omega) (by omega) zk
       rwa [show C[d-2*((d-(2*j+1)) / 2)]=C[2*j+1] by congr 1;omega] at this
   let E:=((univ:Finset (Fin k)).erase ⟨1,by omega⟩).image fun j=>C[2*j.val]
   have zn:E.card=k-1:=by
     rw [cII]
     · rw [cEr (mUv _),cUv,cFin]
     · intro a b hab;ext
       have:=cFV ((nI hC.2.1) (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨2*b.val,by omega⟩) hab)
       dsimp at this;omega
   have zo:E⊆r:=fun x hx=>by obtain ⟨j,_,rfl⟩:=mI.mp hx;exact tP (gM _)
   have zp:∀ x∈E,Gᶜ.Adj (C[2]) x:=fun x hx=>by
     obtain ⟨j,hj,rfl⟩:=mI.mp hx
     have zq:j.val≠1:=fun he=>(eM hj).1 (by ext;exact he)
     by_cases h0:j.val=0
     · have zr:=hS1 hm e hp g.1 C hC o q (d:=2*k-1) (by omega) (by omega)
         (by simpa [show 2*(k-1)+1=2*k-1 by omega] using zm (k-1) (by omega))
       rwa [show C[(2*k-1+1)%(2*(p+1))]'(mLt o (by omega))=C[2*j.val] by
         congr 1;rw [h0,show 2*k-1+1=2*(p+1) by omega,nMS]] at zr
     · have zr:=hS1 hm e hp g.1 C hC o q (d:=2*j.val-1) (by omega) (by omega)
         (by simpa [show 2*(j.val-1)+1=2*j.val-1 by omega] using zm (j.val-1) (by omega))
       rwa [show C[(2*j.val-1+1)%(2*(p+1))]'(mLt o (by omega))=C[2*j.val] by
         congr 1;rw [show 2*j.val-1+1=2*j.val by omega,nML (by omega)]] at zr
   have zs:C[2]∉E:=fun h=>by
     obtain ⟨j,hj,he⟩:=mI.mp h
     have:=cFV ((nI hC.2.1) (a₁:=⟨2*j.val,by omega⟩) (a₂:=⟨2,by omega⟩) he)
     dsimp at this;exact (eM hj).1 (by ext;dsimp;omega)
   have zt:C[2*k-2]∈E:=
     mI.mpr ⟨⟨k-1,by omega⟩,mE.mpr ⟨fun he=>by have:=cFV he;dsimp at this;omega,mUv _⟩,by dsimp;congr 1⟩
   have zu:(u \ E).card≤ k / 2:=by
     have zv:∀ x∈u \ E,∃ j:Fin k,x=C[2*j.val+1]∨x=C[2]:=
       fun x hx=>by
         obtain ⟨i,hi,rfl⟩:=gOM (mTF.mp (fM (sM hx).1).1)
         by_cases he:i%2=0
         · by_cases xu:i=2
           · exact ⟨⟨0,by omega⟩,Or.inr (by congr 1)⟩
           · exfalso;exact (sM hx).2 (mI.mpr ⟨⟨i / 2,by omega⟩,
               mE.mpr ⟨fun hh=>xu (by have:=cFV hh;dsimp at this;omega),mUv _⟩,by dsimp;congr 1;omega⟩)
         · exact ⟨⟨i / 2,by omega⟩,Or.inl (by dsimp;congr 1;omega)⟩
     let S:=(univ:Finset (Fin k)).filter fun j=>C[2*j.val+1]∈u
     have zw:∀ (i:ℕ) (hi:i<2*k),C[i]∈u→
         C[(i+2)%(2*k)]'(mLt o (by omega))∉u:=fun i hi hiH xu=>by
       let Cr:=C.drop (i%C.length) ++ C.take (i%C.length);have zx:IC G Cr:=iCR hC i
       have zy:Cr.length=2*k:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
       have ze:Cr.toFinset=r:=by ext x;simp only [r,mTF];exact iCMR i x
       have zf:Cr[0]=C[i]:=by
         dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];congr 1;rw [o];exact nML hi
       have zz:Cr[2]=C[(i+2)%(2*k)]'(mLt o (by omega)):=by
         dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];congr 1;simp [o]
       have xa:=hP2 hm e hp g.1 Cr zx zy (by rw [ze,zf];exact (fM hiH).2)
       rw [ze,zz] at xa;have xb:=(fM xu).2;dsimp [Z] at xb;omega
     let S':=S.image fun j:Fin k=>(⟨(j.val+1)%k,nLt _ (show 0< k by omega)⟩:Fin k)
     have xc:S'.card=S.card:=by
       rw [cII];intro a b hab;have hv:=cFV hab;dsimp at hv;ext
       by_cases h1:a.val+1=k <;> by_cases xu:b.val+1=k
       · omega
       · rw [h1,nMS,nML (by omega)] at hv;omega
       · rw [xu,nMS,nML (by omega)] at hv;omega
       · rw [nML (by omega),nML (by omega)] at hv;omega
     have xd:Disjoint S S':=dL.mpr fun a ha hb=>by
       obtain ⟨j,hj,rfl⟩:=mI.mp hb
       have xe:2*((j.val+1)%k)+1=(2*j.val+1+2)%(2*k):=by
         by_cases h1:j.val+1=k
         · rw [h1,nMS,show 2*j.val+1+2=1+2*k by omega,nAR,nML (by omega)]
         · rw [nML (by omega),nML (by omega)];omega
       exact zw (2*j.val+1) (by omega) (fM hj).2 (by simpa only [xe] using (fM ha).2)
     have xf:S.card≤ k / 2:=by
       have:=cLU (S∪S');rw [cUD xd,xc,cFin] at this;omega
     have xg:u \ E⊆S.image fun j=>C[2*j.val+1]:=fun x hx=>by
       obtain ⟨j,hj1|rfl⟩:=zv x hx
       · exact mI.mpr ⟨j,mF.mpr ⟨mUv _,hj1 ▸ (sM hx).1⟩,hj1.symm⟩
       · exfalso;have:=(fM (sM hx).1).2;omega
     exact (cLE xg).trans (cIL.trans xf)
   let U:=r \ u
   have xh:C[2]∈U:=mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;omega⟩
   have xi:C[2*k-2]∈U:=mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;omega⟩
   have xj:C[2]≠C[2*k-2]:=fun h=>by
     have:=cFV ((nI hC.2.1) (a₁:=⟨2,by omega⟩) (a₂:=⟨2*k-2,by omega⟩) h);dsimp at this;omega
   have xk:∃ F':Finset V,F'⊆(E \ u).erase (C[2*k-2])∧
       m-1≤(E∩u).card+F'.card∧k≤(U \ F').card:=by
     by_cases hbig:m-1≤(E∩u).card
     · refine ⟨∅,emSb _,by simpa using hbig,?_⟩
       rw [Finset.sdiff_empty]
       have:=cSd (fSb _ r:u⊆r);change U.card=r.card-u.card at this
       have xl:u.card≤ p:=hHL hm e hp f hN g C hC o q
       omega
     · have xm:m-1-(E∩u).card≤((E \ u).erase (C[2*k-2])).card:=by
         have h1:=cSd (iSL:E∩u⊆E);rw [show E \ (E∩u)=E \ u by ext z;simp only [mS,mIn];tauto] at h1
         rw [cEr (mS.mpr ⟨zt,(sM xi).2⟩)];omega
       obtain ⟨F',hF's,hF'c⟩:=exS xm
       refine ⟨F',hF's,by omega,?_⟩
       have xn:F'⊆U:=hF's.trans ((eSb _ _).trans (fun x hx=>mS.mpr ⟨zo (sM hx).1,(sM hx).2⟩))
       have xo:=cSd xn
       have xp:=cSd (fSb _ r:u⊆r);change U.card=r.card-u.card at xp
       have xq:u.card=(E∩u).card+(u \ E).card:=by
         have:=cUD (show Disjoint (E∩u) (u \ E) from dL.mpr fun a ha hb=>(sM hb).2 (mIn.mp ha).1)
         rw [show (E∩u)∪(u \ E)=u by ext z;simp only [mU,mIn,mS];tauto] at this
         exact this
       omega
   obtain ⟨F',hF's,hF_ge,hUF'_ge⟩:=xk
   have xr:C[2]∈U \ F':=mS.mpr ⟨xh,fun h=>zs (sM (fE (hF's h))).1⟩
   have xs:C[2*k-2]∈U \ F':=mS.mpr ⟨xi,fun h=>(eM (hF's h)).1 rfl⟩
   obtain ⟨X0,hX0s,hX0c⟩:=exS (show k-2≤(((U \ F').erase (C[2])).erase (C[2*k-2])).card by
     rw [cEr (mE.mpr ⟨xj.symm,xs⟩),cEr xr];omega)
   let X:=insert (C[2]) (insert (C[2*k-2]) X0)
   have xt:X.card=k:=by
     have h1:C[2*k-2]∉X0:=fun h=>(eM (hX0s h)).1 rfl
     have xu:C[2]∉insert (C[2*k-2]) X0:=fun h=>
       (mIs.mp h).elim xj (fun h'=>(eM (fE (hX0s h'))).1 rfl)
     rw [cIn xu,cIn h1,hX0c];omega
   have xv:X⊆U \ F':=iSb xr (iSb xs (hX0s.trans ((eSb _ _).trans (eSb _ _))));have xw:=hPB hm e hp f hN g.2 C hC o
     (xv.trans (sdSb.trans sdSb)) xt (mIS _ _) (mIO (mIS _ _)) xj
     (by change dIn G Z (C[2])≤ m-1;omega) (by change dIn G Z (C[2*k-2])≤ m-1;omega)
     (fun w hw=>by by_contra hc';exact (sM (sM (xv hw)).1).2 (mF.mpr ⟨(sM (sM (xv hw)).1).1,by dsimp [Z,r] at hc' ⊢;omega⟩))
   have xx:(E∩u)∪F'⊆(r \ X).filter fun w=>Gᶜ.Adj (C[2]) w∨Gᶜ.Adj (C[2*k-2]) w:=
     fun w hw=>mF.mpr ((mU.mp hw).elim
       (fun h1=>⟨mS.mpr ⟨zo (mIn.mp h1).1,fun hX=>(sM (sM (xv hX)).1).2 (mIn.mp h1).2⟩,Or.inl (zp w (mIn.mp h1).1)⟩)
       (fun xu=>⟨mS.mpr ⟨zo (sM (fE (hF's xu))).1,fun hX=>(sM (xv hX)).2 xu⟩,Or.inl (zp w (sM (fE (hF's xu))).1)⟩))
   have xy:Disjoint (E∩u) F':=dL.mpr fun w hw1 hw2=>(sM (fE (hF's hw2))).2 (mIn.mp hw1).2
   have xz:m-1≤((r \ X).filter fun w=>Gᶜ.Adj (C[2]) w∨Gᶜ.Adj (C[2*k-2]) w).card:=by
     have:=cLE xx;rw [cUD xy] at this;omega
   have ya:(Z.filter fun z=>G.Adj (C[2]) z∧G.Adj (C[2*k-2]) z).card≤ m-2:=by
     have:(Z.filter fun z=>G.Adj (C[2]) z∧G.Adj (C[2*k-2]) z)⊆Z.filter (G.Adj (C[2])):=
       fun z hz=>mF.mpr ⟨(fM hz).1,(fM hz).2.1⟩
     have:=cLE this;rw [dEq] at this;omega
   dsimp [r,Z] at xz ya;omega
lemma hAB {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (d:m≤ n) (hp:2≤ p) (e:n+m≤ p+1)
  (hN:fCd V=3*(p+1)+(n+m)-2)
  (f:¬oL n m p⊑G∧¬oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (g:C.length=2*(p+1))
  (j:n+m-1≤ dIn G (univ\C.toFinset) (C[0])):
  let Cs:=C.toFinset;let Z:=univ\Cs;let B:=Cs.filter fun v=>dIn G Z v≤ m-1;let A:=Cs\B
  Cs.card=2*(p+1)∧Z.card=p+1+(n+m)-2∧A⊆{C[2*(p+1)-1],C[0],C[1]}∧
   A.card≤3∧B.card=2*(p+1)-A.card:=by
 set k:=p+1;intro Cs Z B A
 have o:Cs.card=2*k:=by rw [tFC hC.2.1,g]
 have q:Z.card=k+(n+m)-2:=by have:=cSd (sUv Cs);rw [cUv,hN,o] at this;dsimp [Z];omega
 have r:=hLA hm d hp e hN f C hC g j
 have u:A⊆{C[2*k-1],C[0],C[1]}:=fun x hx=>by
  obtain ⟨i,hi,rfl⟩:=gOM (mTF.mp (sM hx).1)
  by_cases h0:i=0
  · subst h0;simp
  · by_cases h1:i=1
    · subst h1;simp
    · by_cases hl:i=2*k-1
      · subst hl;simp
      · exfalso;exact (sM hx).2 (mF.mpr ⟨tP (gM _),r i (by omega) (by omega)⟩)
 have w:A.card≤3:=(cLE u).trans ((cILe _ _).trans (aLAR ((cILe _ _).trans (by simp)) 1))
 have y:B.card=2*k-A.card:=by
  have h1:A.card=Cs.card-B.card:=cSd (fSb _ Cs);have h2:B.card≤Cs.card:=cLE (fSb _ Cs);omega
 exact ⟨o,q,u,w,y⟩
lemma hBB {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (d:m≤ n) (hp:2≤ p) (e:n+m≤ p+1)
  (hN:fCd V=3*(p+1)+(n+m)-2)
  (f:¬oL n m p⊑G∧¬oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (g:C.length=2*(p+1))
  (o:n+m-1≤ dIn G (univ\C.toFinset) (C[0]))
  (q:2≤(C.toFinset\(C.toFinset.filter fun v=>dIn G (univ\C.toFinset) v≤ m-1)).card):
  3≤ m∧∀ u∈C.toFinset.filter (fun v=>dIn G (univ\C.toFinset) v≤ m-1),
   dIn Gᶜ (C.toFinset.filter fun v=>dIn G (univ\C.toFinset) v≤ m-1) u≤ m-2:=by
 set k:=p+1;set s:=n+m
 let Cs:=C.toFinset;let Z:=univ\Cs;let B:=Cs.filter fun v=>dIn G Z v≤ m-1;let A:=Cs\B
 change 2≤A.card at q
 have ⟨_,_,hAs,hA3,hBc⟩:=hAB hm d hp e hN f C hC g o
 change A.card≤3 at hA3;change B.card=2*k-A.card at hBc
 have r:∀ (C0:List V) (hC0:IC G C0) (hC0l:C0.length=2*k) (hC0s:C0.toFinset=Cs),
   s-1≤ dIn G Z (C0[0])→ m≤ dIn G Z (C0[1])→3≤ m∧∀ u∈B,dIn Gᶜ B u≤ m-2:=
  fun C0 hC0 hC0l hC0s hh0 hc1=>by
  let v0:=C0[0];let v1:=C0[1];let v2:=C0[2];let y:=C0[2*k-2];let za:=C0[2*k-1];have zb:dIn G Z v2≤ m-2:=by simpa [hC0s,v2] using hP2 hm d hp f.1 C0 hC0 hC0l (by simpa [hC0s,v0] using hh0)
  have zc:dIn G Z y≤ m-2:=by simpa [hC0s,y] using hP2R hm d hp f.1 C0 hC0 hC0l (by simpa [hC0s,v0] using hh0)
  have zd:v2∈B:=mF.mpr ⟨hC0s▸tP (gM _),by omega⟩
  have ze:y∈B:=mF.mpr ⟨hC0s▸tP (gM _),by omega⟩
  have zf:∀ (i j:ℕ) (hi:i<2*k) (hj:j<2*k),i≠j→C0[i]≠C0[j]:=fun i j hi hj hne he=>
   hne (by have:=cFV ((nI hC0.2.1) (a₁:=⟨i,by omega⟩) (a₂:=⟨j,by omega⟩) he);dsimp at this;exact this)
  have zg:v2≠y:=zf 2 (2*k-2) (by omega) (by omega) (by omega)
  have zh:v0∈A:=mS.mpr ⟨hC0s▸tP (gM _),fun h=>by have:=(fM h).2;dsimp [v0] at this;omega⟩
  have zi:Gᶜ.Adj y v0:=by
   refine ⟨zf (2*k-2) 0 (by omega) (by omega) (by omega),fun hred=>?_⟩
   let Pt:=(C0.drop (1%C0.length)++C0.take (1%C0.length)).take (2*k-2);have zj:Pt.length=2*k-2:=by simp [Pt,lTk,lAp,lDr];omega
   have zk:∀ (i:ℕ) (hi:i<2*k-2),Pt[i]=C0[1+i]:=fun i hi=>by
    dsimp [Pt];rw [gTk,iCGR _ _ (by omega) (by omega)];congr 1;exact nML (by omega)
   have zl:v0∉Pt:=fun h=>by obtain ⟨i,hi,he⟩:=gOM h;rw [zk i (by omega)] at he;exact zf (1+i) 0 (by omega) (by omega) (by omega) he
   let Qr:=Pt++[v0];let Q:=Qr.reverse
   have zm:IP G Qr:=iPN (iPCT (iCR hC0 1) (by simp [lAp,lDr,lTk];omega)) zl fun _=>by
    rw [gLE,zk (Pt.length-1) (by omega)];rwa [show C0[1+(Pt.length-1)]=y by dsimp [y];congr 1;omega]
   have zn:Q.length=2*p+1:=by simp [Q,Qr,zj];omega
   have zo:Q[0]=v0:=by dsimp [Q];rw [gRv];simp [Qr,zj]
   have zp:Q[2*p]=v1:=by dsimp [Q];simp only [gRv,show Qr.length-1-2*p=0 by simp [Qr,zj];omega];dsimp [Qr];rw [gAL (by rw [zj];omega),zk 0 (by omega)]
   have zq:∀ x∈Q,x∈C0:=fun x hx=>(mAp.mp (mRv.mp hx)).elim (fun h1=>(iCMR 1 x).mp (mOT h1)) (fun h2=>mLSg.mp h2▸gM _)
   have zr:za∉Q:=fun h=>(mAp.mp (mRv.mp h)).elim
    (fun h1=>by obtain ⟨i,hi,he⟩:=gOM h1;rw [zk i (by omega)] at he;exact zf (1+i) (2*k-1) (by omega) (by omega) (by omega) he)
    (fun h2=>zf (2*k-1) 0 (by omega) (by omega) (by omega) (mLSg.mp h2))
   obtain ⟨M,hMs,hMc⟩:=exS (show m≤(Z.filter (G.Adj v1)).card by rw [dEq];exact hc1)
   let Lc:=Z.filter (G.Adj v0)∪{za}
   have zs:n≤(Lc\M).card:=by
    have zt:Disjoint (Z.filter (G.Adj v0)) {za}:=dSR.mpr fun h=>(sM (fM h).1).2 (hC0s▸tP (gM _))
    have h1:=cUD zt;rw [cSg,dEq] at h1;have h2:=lSd M Lc;dsimp [v0,Lc] at h1 h2 ⊢;rw [hMc] at h2;omega
   exact f.1 (bCp Q (iPR zm) zn (Lc\M) M zs (by omega)
    (fun a ha hp=>(mU.mp (sM ha).1).elim (fun h1=>(sM (fM h1).1).2 (hC0s▸tP (zq a hp))) (fun h2=>zr (mSg.mp h2▸hp)))
    (fun b hb hp=>(sM (fM (hMs hb)).1).2 (hC0s▸tP (zq b hp)))
    (dL.mpr fun a ha hb=>(sM ha).2 hb)
    (fun a ha=>by
     rw [zo];rcases mU.mp (sM ha).1 with h1|h2
     · exact (fM h1).2
     · rw [mSg.mp h2];have h:=hC0.2.2 (2*k-1) (by omega)
       have zu:(2*k-1+1)%C0.length=0:=by rw [hC0l,show 2*k-1+1=2*k by omega,nMS]
       rw [show C0[(2*k-1+1)%C0.length]'(nLt _ (show 0<C0.length by omega))=v0 by dsimp [v0];congr 1] at h;exact aS h)
    (fun b hb=>by rw [zp];exact (fM (hMs hb)).2))
  have zv:∀ {u v:V} {X:Finset V},X⊆B→X.card=k→ u∈X→ v∈X→ u≠v→
    ((Cs\X).filter fun w=>Gᶜ.Adj u w∨Gᶜ.Adj v w).card≤ dIn G Z u:=fun {u v X} zz zy huX hvX huv=>by
   have zw:=hPB hm d hp e hN f.2 C0 hC0 hC0l (by rw [hC0s];exact zz.trans (fSb _ _)) zy huX hvX huv
    (by simpa [hC0s] using (fM (zz huX)).2) (by simpa [hC0s] using (fM (zz hvX)).2)
    (fun w hw=>by have:=(fM (zz hw)).2;dsimp [Z] at this ⊢;rw [hC0s];omega)
   rw [hC0s] at zw;change ((Cs\X).filter fun w=>Gᶜ.Adj u w∨Gᶜ.Adj v w).card≤(Z.filter fun z=>G.Adj u z∧G.Adj v z).card at zw
   have hR:=(cLE (show (Z.filter fun z=>G.Adj u z∧G.Adj v z)⊆Z.filter (G.Adj u) from fun z hz=>mF.mpr ⟨(fM hz).1,(fM hz).2.1⟩))
   rw [dEq] at hR;omega
  have zx:3≤ m:=by
   obtain ⟨X0,hX0s,hX0c⟩:=exS (show k-2≤((B.erase v2).erase y).card by rw [cEr (mE.mpr ⟨zg.symm,ze⟩),cEr zd];omega)
   let X:=insert v2 (insert y X0)
   have zy:X.card=k:=by rw [cIn (fun h=>(mIs.mp h).elim zg (fun h'=>(eM (fE (hX0s h'))).1 rfl)),cIn (fun h=>(eM (hX0s h)).1 rfl),hX0c];omega
   have zz:X⊆B:=iSb zd (iSb ze (hX0s.trans ((eSb _ _).trans (eSb _ _))));have zw:=zv zz zy (mIO (mIS _ _)) (mIS _ _) zg.symm
   have h1:1≤((Cs\X).filter fun w=>Gᶜ.Adj y w∨Gᶜ.Adj v2 w).card:=
    cPs.mpr ⟨v0,mF.mpr ⟨mS.mpr ⟨(sM zh).1,fun h=>(sM zh).2 (zz h)⟩,Or.inl zi⟩⟩
   omega
  refine ⟨zx,fun u hu=>?_⟩;by_contra hc
  obtain ⟨F,hFs,hFc⟩:=exS (show m-1≤(B.filter (Gᶜ.Adj u)).card by rw [dEq];omega)
  have xa:u∉F:=fun h=>Gᶜ.loopless.irrefl u (fM (hFs h)).2
  by_cases hum:u=y
  · subst hum
    have xb:k-1≤((B\F).erase y).card:=by have h1:=cSd (hFs.trans (fSb _ _):F⊆B);rw [cEr (mS.mpr ⟨hu,xa⟩),h1];omega
    obtain ⟨X0,hX0s,hX0c⟩:=exS xb;obtain ⟨v,hvX0⟩:=cPs.mp (by omega:0<X0.card)
    let X:=insert y X0
    have zy:X.card=k:=by rw [cIn (fun h=>(eM (hX0s h)).1 rfl),hX0c];omega
    have zz:X⊆B:=iSb hu (hX0s.trans ((eSb _ _).trans sdSb));have zw:=zv zz zy (mIS _ _) (mIO hvX0) (eM (hX0s hvX0)).1.symm
    have xc:=cLE (show F⊆(Cs\X).filter fun w=>Gᶜ.Adj y w∨Gᶜ.Adj v w from fun w hw=>
     mF.mpr ⟨mS.mpr ⟨(fM (fM (hFs hw)).1).1,fun hX=>(mIs.mp hX).elim (fun he=>xa (he▸hw)) (fun hx=>(sM (fE (hX0s hx))).2 hw)⟩,Or.inl (fM (hFs hw)).2⟩)
    omega
  · let FB:=F.erase y
    have xd:FB⊆B:=(eSb _ _).trans (hFs.trans (fSb _ _));have xe:m-2≤FB.card:=by have:=lSd ({y}:Finset V) F;rw [show F\{y}=FB by ext z;simp [FB,mS,mE,mSg,and_comm],cSg] at this;omega
    have xf:FB.card≤ m-1:=(cLE (eSb _ _)).trans (by omega)
    have xb:k-2≤(((B\FB).erase u).erase y).card:=by
     have h1:=cSd xd;rw [cEr (mE.mpr ⟨Ne.symm hum,mS.mpr ⟨ze,fun h=>(eM h).1 rfl⟩⟩),cEr (mS.mpr ⟨hu,fun h=>xa (fE h)⟩),h1];omega
    obtain ⟨X0,hX0s,hX0c⟩:=exS xb;let X:=insert u (insert y X0)
    have zy:X.card=k:=by rw [cIn (fun h=>(mIs.mp h).elim hum (fun h'=>(eM (fE (hX0s h'))).1 rfl)),cIn (fun h=>(eM (hX0s h)).1 rfl),hX0c];omega
    have zz:X⊆B:=iSb hu (iSb ze (hX0s.trans ((eSb _ _).trans ((eSb _ _).trans sdSb))));have zw:=zv zz zy (mIO (mIS _ _)) (mIS _ _) (Ne.symm hum);let F':=insert v0 FB
    have xg:m-1≤F'.card:=by rw [cIn (fun h=>(sM zh).2 (xd h))];omega
    have xc:=cLE (show F'⊆(Cs\X).filter fun w=>Gᶜ.Adj y w∨Gᶜ.Adj u w from fun w hw=>
     (mIs.mp hw).elim (fun he=>he▸mF.mpr ⟨mS.mpr ⟨(sM zh).1,fun h=>(sM zh).2 (zz h)⟩,Or.inl zi⟩)
      (fun hwF=>mF.mpr ⟨mS.mpr ⟨(fM (xd hwF)).1,fun hX=>(mIs.mp hX).elim (fun he=>xa (he▸fE hwF))
       (fun h'=>(mIs.mp h').elim (fun he=>(eM hwF).1 he) (fun hx=>(sM (fE (fE (hX0s hx)))).2 hwF))⟩,Or.inr (fM (hFs (fE hwF))).2⟩))
    omega
 by_cases h1A:C[1]∈A
 · exact r C hC g rfl o (by by_contra hc;exact (sM h1A).2 (mF.mpr ⟨tP (gM _),by omega⟩))
 · have xh:C[2*k-1]∈A:=by
    by_contra hn
    have xi:A⊆{C[0]}:=fun x hx=>by
     have:=hAs hx;simp only [mIs,mSg] at this ⊢;rcases this with rfl|rfl|rfl
     · exact absurd hx hn
     · rfl
     · exact absurd hx h1A
    have h1:A.card≤1:=by simpa [cSg] using cLE xi
    omega
   obtain ⟨Cr,hCrl,hCr,hCrs,hCre⟩:=hRC (by omega) C hC g
   have h0:Cr[0]=C[0]:=by rw [hCre 0 (by omega)];congr 1;simp [nMS]
   have h1:Cr[1]=C[2*k-1]:=by rw [hCre 1 (by omega)];congr 1;exact nML (by omega)
   exact r Cr hCr hCrl hCrs (by rw [h0];exact o) (by rw [h1];by_contra hc;exact (sM xh).2 (mF.mpr ⟨tP (gM _),by omega⟩))
lemma gTL {V:Type*} {G:sG V} {W:Finset V}
  (qs:List V) (d:qs.Nodup) (e:∀ q∈qs,q∉W) (f:3≤ qs.length)
  {j1 j2:ℕ} (hj1:j1+1< qs.length) (hj2:j2+1< qs.length) (g:j1≠j2)
  (k:∀ (i:ℕ) (hi:i+1< qs.length),i≠j1→ i≠j2→ qs.length-3≤(W.filter fun x=>G.Adj qs[i] x∧G.Adj qs[i+1] x).card)
  (hc1:qs.length-2≤(W.filter fun x=>G.Adj qs[j1] x∧G.Adj qs[j1+1] x).card)
  (hc2:qs.length-1≤(W.filter fun x=>G.Adj qs[j2] x∧G.Adj qs[j2+1] x).card):
  ∃ P:List V,IP G P∧P.length=2*qs.length-1∧(∀ h0:0<P.length,P[0]'h0=qs[0])∧
   (∀ hl:P.length-1<P.length,P[P.length-1]'hl=qs[qs.length-1])∧(∀ x∈P,x∈qs∨x∈W):=by
 set L:=qs.length-1;let f1:Fin L:=⟨j1,by omega⟩;let f2:Fin L:=⟨j2,by omega⟩
 have m:f1≠f2:=fun h=>g (cFV h)
 let rest:=((univ:Finset (Fin L)).erase f1).erase f2
 let ord:=rest.toList++[f1,f2];have o:rest.toList.length=L-2:=by rw [lTL,cEr (mE.mpr ⟨m.symm,mUv _⟩),cEr (mUv _),cUv,cFin];omega
 have v:ord.length=L:=by simp [ord,o];omega
 have y:ord.Nodup:=nAp.mpr ⟨nTL _,nCs.mpr ⟨by simp [m],nSg _⟩,fun a ha b hb he=>by
  subst he;simp at hb;rcases hb with rfl|rfl
  · exact (eM (fE (tM ha))).1 rfl
  · exact (eM (tM ha)).1 rfl⟩
 let S:Fin L→Finset V:=fun i=>W.filter fun x=>G.Adj (qs[i.val]) x∧G.Adj (qs[i.val+1]) x
 have z:∀ (r:ℕ) (hr:r≤L),∃ u:List V,∃ hul:u.length=r,u.Nodup∧∀ t (ht:t< r),u[t]'(hul▸ht)∈S (ord[t]):=by
  intro r;induction r with
  | zero=>intro _;exact ⟨[],rfl,nNL,fun _ h=>by omega⟩
  | succ r ih=>
   intro hr;obtain ⟨u,hul,hund,hum⟩:=ih (by omega)
   have hc:r+1≤(S (ord[r])).card:=by
    by_cases hlt:r<L-2
    · have hm:ord[r]∈rest:=tM (by rw [show ord[r]=rest.toList[r] from gAL (show r< rest.toList.length by rw [o];omega)];exact gM _)
      have:=k (ord[r]).val (by omega) (fun he=>(eM (fE hm)).1 (Fin.ext he)) (fun he=>(eM hm).1 (Fin.ext he));dsimp [S];omega
    · by_cases he1:r=L-2
      · have h0:ord[r]=f1:=by dsimp [ord];rw [gAR (show rest.toList.length≤ r by rw [o];omega)];simp [o,he1]
        rw [h0];dsimp [S,f1];exact le_trans (by omega) hc1
      · have h0:ord[r]=f2:=by dsimp [ord];rw [gAR (show rest.toList.length≤ r by rw [o];omega)];simp [o,show r=L-1 by omega,show L-1-(L-2)=1 by omega]
        rw [h0];dsimp [S,f2];exact le_trans (by omega) hc2
   have za:0<(S (ord[r])\u.toFinset).card:=by have:=lSd u.toFinset (S (ord[r]));rw [tFC hund,hul] at this;omega
   obtain ⟨x,hx⟩:=cPs.mp za;have zb:=(sM hx).1;have zc:x∉u:=fun h=>(sM hx).2 (tP h)
   refine ⟨u++[x],by simp [hul],nAp.mpr ⟨hund,nSg x,fun a ha b hb he=>zc (mLSg.mp hb▸he▸ha)⟩,fun t ht=>?_⟩
   by_cases hlt:t< r
   · rw [gAL (show t< u.length by rw [hul];omega)];exact hum t hlt
   · have:t=r:=by omega
     subst this;rw [gAR (show u.length≤ t by rw [hul])];simp [hul];exact zb
 obtain ⟨u,hul,hund,hum⟩:=z L le_rfl
 have zd:∀ i:Fin L,i∈ord:=fun i=>mTF.mp ((eq_univ_of_card _ (by rw [tFC y,v,cFin])).symm▸mUv i)
 let w:Fin L→V:=fun i=>u[ord.idxOf i]'(by have:=idxOf_lt_length_iff.mpr (zd i);omega)
 have ze:fI w:=fun i j hij=>by
  have hi:=idxOf_lt_length_iff.mpr (zd i);have hj:=idxOf_lt_length_iff.mpr (zd j);have he:=cFV ((nI hund) (a₁:=⟨ord.idxOf i,by omega⟩) (a₂:=⟨ord.idxOf j,by omega⟩) hij);dsimp at he
  rw [← getElem_idxOf hi,← getElem_idxOf hj];simp only [he]
 have zf:∀ i:Fin L,w i∈S i:=fun i=>by
  have hi:=idxOf_lt_length_iff.mpr (zd i);have h:=hum (ord.idxOf i) (by omega);rwa [getElem_idxOf hi] at h
 have zg:∀ (r:ℕ) (hr:r< qs.length),∃ P:List V,IP G P∧P.length=2*r+1∧
   (∀ h0:0<P.length,P[0]'h0=qs[0])∧(∀ hl:P.length-1<P.length,P[P.length-1]'hl=qs[r]'hr)∧
   (∀ x∈P,(∃ i,∃ hi:i≤ r,x=qs[i])∨(∃ i:Fin L,i.val< r∧x=w i)):=by
  intro r;induction r with
  | zero=>intro hr;exact ⟨[qs[0]'hr],iPS _,rfl,fun _=>rfl,fun _=>rfl,fun x hx=>Or.inl ⟨0,le_rfl,mLSg.mp hx⟩⟩
  | succ r ih=>
   intro hr;obtain ⟨P,hP,hPl,hP0,hPlast,hPm⟩:=ih (by omega)
   let wr:=w ⟨r,by omega⟩;have zh:=fM (zf ⟨r,by omega⟩)
   have zi:wr∉P:=fun h=>(hPm wr h).elim (fun ⟨i,_,he⟩=>e wr (he▸gM _) zh.1) (fun ⟨i,hi,he⟩=>by have:=cFV (ze he);dsimp at this;omega)
   have zj:qs[r+1]'hr∉P:=fun h=>(hPm _ h).elim (fun ⟨i,hi,he⟩=>by have:=cFV ((nI d) (a₁:=⟨r+1,hr⟩) (a₂:=⟨i,by omega⟩) he);dsimp at this;omega)
    (fun ⟨i,_,he⟩=>e _ (gM _) (he▸(fM (zf i)).1))
   have zk:qs[r+1]'hr≠wr:=fun h=>e _ (gM _) (h▸(show wr∈W from zh.1))
   let P1:=P++[wr];let P2:=P1++[qs[r+1]'hr];refine ⟨P2,iPN (iPN hP zi fun _=>by rw [gLE,hPlast (by omega)];exact zh.2.1)
    (fun h=>by simp [P1,mAp] at h;exact h.elim zj zk) (fun _=>by simp [P1];exact aS zh.2.2),
    by simp [P2,P1,hPl];omega,fun _=>by dsimp [P2,P1];rw [gAL (show 0<P1.length by simp [P1,hPl]),gAL (show 0<P.length by omega),hP0 (by omega)],
    fun _=>by dsimp [P2];rw [gAR (show P1.length≤P2.length-1 by simp [P1,P2,hPl])];simp [P1,P2,hPl],
    fun x hx=>by simp [P2,P1,mAp] at hx;rcases hx with h|rfl|rfl
                 · exact (hPm x h).elim (fun ⟨i,hi,he⟩=>Or.inl ⟨i,by omega,he⟩) (fun ⟨i,hi,he⟩=>Or.inr ⟨i,by omega,he⟩)
                 · exact Or.inr ⟨⟨r,by omega⟩,by dsimp;omega,rfl⟩
                 · exact Or.inl ⟨r+1,le_rfl,rfl⟩⟩
 obtain ⟨P,hP,hPl,hP0,hPlast,hPm⟩:=zg L (by omega)
 exact ⟨P,hP,by omega,hP0,hPlast,fun x hx=>(hPm x hx).elim (fun ⟨i,_,he⟩=>Or.inl (he▸gM _)) (fun ⟨i,_,he⟩=>Or.inr (he▸(fM (zf i)).1))⟩
lemma hC1 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (d:m≤ n) (hp:2≤ p) (e:n+m≤ p+1)
  (hN:fCd V=3*(p+1)+(n+m)-2)
  (g:¬oL n m p⊑G∧¬oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (j:C.length=2*(p+1))
  (o:p+1+(n+m)-1≤(C.toFinset.filter fun v=>dIn G (univ\C.toFinset) v≤ m-1).card):False:=by
 set k:=p+1;set s:=n+m
 let Cs:=C.toFinset;let Z:=univ\Cs;let B:=Cs.filter fun v=>dIn G Z v≤ m-1
 change k+s-1≤B.card at o
 have r:Cs.card=2*k:=by rw [tFC hC.2.1,j]
 have w:Z.card=k+s-2:=by have:=cSd (sUv Cs);rw [cUv,hN,r] at this;dsimp [Z];omega
 let G1:=Z.filter fun z=>s+2≤ dIn Gᶜ B z
 have y:2≤G1.card:=by
  by_contra hc
  have za:∑ z∈Z,dIn G B z≤B.card*(m-1):=by
   rw [hDC];simpa [smCn,smul_eq_mul] using sLS (s:=B) fun u hu=>show dIn G Z u≤ m-1 from (fM hu).2
  have zb:(Z\G1).card*(B.card-s-1)≤∑ z∈Z,dIn G B z:=by
   refine (?_:(Z\G1).card*(B.card-s-1)≤∑ z∈Z\G1,dIn G B z).trans (smLS (sdSb:Z\G1⊆Z))
   simpa [smCn,smul_eq_mul] using sLS (s:=Z\G1) (f:=fun _=>B.card-s-1) fun z hz=>by
    have zc:=(sM hz).1;have zd:dIn Gᶜ B z≤ s+1:=by by_contra hh;exact (sM hz).2 (mF.mpr ⟨zc,by omega⟩)
    have:=dCN G B (fun h=>(sM zc).2 (fM h).1);omega
  have ze:k+s-3≤(Z\G1).card:=by have:(Z\G1).card=Z.card-G1.card:=cSd (fSb _ Z);omega
  have zf:(k+s-3)*(B.card-s-1)≤B.card*(m-1):=(mLMR _ ze).trans (zb.trans za);have zg:((k+s-3:ℕ):ℤ)*((B.card-s-1:ℕ):ℤ)≤(B.card:ℤ)*((m-1:ℕ):ℤ):=by exact_mod_cast zf
  rw [show ((B.card-s-1:ℕ):ℤ)=(B.card:ℤ)-s-1 by omega,show ((k+s-3:ℕ):ℤ)=(k:ℤ)+s-3 by omega,show ((m-1:ℕ):ℤ)=(m:ℤ)-1 by omega] at zg
  have zh:(2:ℤ)≤ m:=by omega
  have zi:(m:ℤ)≤ n:=by omega
  have zj:(s:ℤ)=n+m:=by omega
  have zk:(s:ℤ)≤ k:=by omega
  have zl:(k:ℤ)+s-1≤B.card:=by omega
  nlinarith only [zg,zh,zi,zj,zk,zl]
 obtain ⟨z1,hz1,z2,hz2,hzne⟩:=oLC.mp (by omega:1<G1.card)
 have zm:=(fM hz1).1;have zn:=(fM hz2).1;have zo:=(fM hz1).2;have zp:=(fM hz2).2;obtain ⟨M1,hM1s,hM1c⟩:=exS (show m+1≤(B.filter (Gᶜ.Adj z2)).card by rw [dEq];omega)
 obtain ⟨ul,hulM1⟩:=cPs.mp (by omega:0<M1.card);let M:=M1.erase ul
 obtain ⟨L1,hL1s,hL1c⟩:=exS (show n+1≤((B\M1).filter (Gᶜ.Adj z1)).card by rw [dEq];have:=dDG Gᶜ B M1 z1;omega)
 obtain ⟨uf,hufL1⟩:=cPs.mp (by omega:0<L1.card);let L:=L1.erase uf
 have zq:Disjoint L1 M1:=dL.mpr fun a ha hb=>(sM (fM (hL1s ha)).1).2 hb
 have zr:M1⊆B:=hM1s.trans (fSb _ _);have zs:L1⊆B:=hL1s.trans ((fSb _ _).trans sdSb);obtain ⟨Mid,hMids,hMidc⟩:=exS (show k-3≤(B\(L1∪M1)).card by have:=cSd (uSb zs zr);rw [cUD zq,hL1c,hM1c] at this;omega)
 let qs:=uf::(Mid.toList++[ul]);have zt:uf≠ul:=fun h=>dL.mp zq hufL1 (h▸hulM1)
 have zu:∀ x∈Mid,x≠uf∧x≠ul:=fun x hx=>⟨fun h=>(sM (hMids hx)).2 (mUL _ (h▸hufL1)),fun h=>(sM (hMids hx)).2 (mUR _ (h▸hulM1))⟩
 have zv:qs.Nodup:=nCs.mpr ⟨fun h=>(mAp.mp h).elim (fun h1=>(zu uf (tM h1)).1 rfl) (fun h2=>zt (mLSg.mp h2)),
  nAp.mpr ⟨nTL _,nSg ul,fun a ha b hb he=>(zu a (tM ha)).2 (he.trans (mLSg.mp hb))⟩⟩
 have zw:qs.length=k-1:=by simp [qs,lTL,hMidc];omega
 have zx:∀ q∈qs,q∈B:=fun q hq=>by
  simp [qs,mCs,mAp] at hq;rcases hq with rfl|h1|rfl
  · exact zs hufL1
  · exact (sM (hMids h1)).1
  · exact zr hulM1
 let W:=(Z.erase z1).erase z2;have zy:∀ (i:ℕ) (hi:i+1< qs.length) {b:ℕ} (hb:b≤ qs.length-1) {dp:DecidablePred fun x=>Gᶜ.Adj qs[i] x∧Gᶜ.Adj qs[i+1] x},b≤(@Finset.filter V _ dp W).card:=fun i hi _ hb dp=>by
  have zz:qs[i]∈B:=zx _ (gM _);have xa:qs[i+1]∈B:=zx _ (gM _);have:=dCN G Z (fun h=>(sM h).2 (fM zz).1);have:=dCN G Z (fun h=>(sM h).2 (fM xa).1)
  have:=(fM zz).2;have:=(fM xa).2;let A:=Z.filter fun x=>Gᶜ.Adj qs[i] x∧Gᶜ.Adj qs[i+1] x
  have xb:dIn Gᶜ Z qs[i]+dIn Gᶜ Z qs[i+1]-Z.card≤A.card:=by convert cNG Gᶜ Z qs[i] qs[i+1]
  have xc:=cLE (show A\{z1,z2}⊆@Finset.filter V _ dp W from fun x hx=>by
   obtain ⟨hxf,hxn⟩:=sM hx;simp only [mIs,mSg,not_or] at hxn;exact mF.mpr ⟨mE.mpr ⟨hxn.2,mE.mpr ⟨hxn.1,(fM hxf).1⟩⟩,(fM hxf).2⟩)
  have:=lSd ({z1,z2}:Finset V) A
  have:({z1,z2}:Finset V).card≤2:=(cILe _ _).trans (by simp);omega
 obtain ⟨P,hP,hPl,hP0,hPlast,hPm⟩:=gTL (G:=Gᶜ) (W:=W) (j1:=0) (j2:=1) qs zv (fun q hq hW=>(sM (fE (fE hW))).2 (fM (zx q hq)).1) (by omega)
  (by omega) (by omega) (by omega)
  (fun i hi _ _=>zy i hi (b:=qs.length-3) (by omega))
  (zy 0 (by omega) (b:=qs.length-2) (by omega))
  (zy 1 (by omega) (b:=qs.length-1) le_rfl)
 have xd:∀ x∈P,x∈B∨x∈W:=fun x hx=>(hPm x hx).imp (zx x) id
 let Q:=z1::(P++[z2]);have xe:IP Gᶜ Q:=iPC
  (iPN hP (fun h=>(xd z2 h).elim (fun hB=>(sM zn).2 (fM hB).1) (fun hW=>(eM hW).1 rfl))
   fun _=>by rw [gLE,hPlast (by omega),show qs[qs.length-1]=ul by simp only [show qs.length-1=Mid.toList.length+1 by simp [qs,lTL,hMidc]];simp [qs]];exact aS (fM (hM1s hulM1)).2)
  (fun h=>by simp [mAp] at h;exact h.elim (fun h1=>(xd z1 h1).elim (fun hB=>(sM zm).2 (fM hB).1) (fun hW=>(eM (fE hW)).1 rfl)) hzne)
  (fun _=>by rw [hGE,gAL (show 0<P.length by omega),hP0 (by omega)];exact (fM (hL1s hufL1)).2)
 have xf:Q.length=2*p+1:=by simp [Q,hPl,zw];omega
 have xg:∀ x,x∈L1∨x∈M1→ x≠uf→ x≠ul→ x∉P:=fun x hx h1 h2 hP'=>(hPm x hP').elim
  (fun hq=>by
   simp [qs,mCs,mAp] at hq;rcases hq with rfl|hm'|rfl
   · exact h1 rfl
   · exact (sM (hMids hm')).2 (hx.elim (mUL _) (mUR _))
   · exact h2 rfl)
  (fun hW=>(sM (fE (fE hW))).2 (fM (hx.elim (fun h=>zs h) (fun h=>zr h))).1)
 exact g.2 (bCp Q xe xf L M (by rw [cEr hufL1,hL1c];omega) (by rw [cEr hulM1,hM1c];omega)
  (fun a ha hQ'=>by
   simp [Q,mCs,mAp] at hQ';rcases hQ' with rfl|h1|rfl
   · exact (sM zm).2 (fM (zs (fE ha))).1
   · exact xg a (Or.inl (fE ha)) (eM ha).1 (fun he=>dL.mp zq (fE ha) (he▸hulM1)) h1
   · exact (sM zn).2 (fM (zs (fE ha))).1)
  (fun b hb hQ'=>by
   simp [Q,mCs,mAp] at hQ';rcases hQ' with rfl|h1|rfl
   · exact (sM zm).2 (fM (zr (fE hb))).1
   · exact xg b (Or.inr (fE hb)) (fun he=>dL.mp zq (he▸hufL1) (fE hb)) (eM hb).1 h1
   · exact (sM zn).2 (fM (zr (fE hb))).1)
  (dL.mpr fun a ha hb=>dL.mp zq (fE ha) (fE hb))
  (fun a ha=>(fM (hL1s (fE ha))).2)
  (fun b hb=>by rw [show Q[2*p]=z2 by simp only [show 2*p=P.length+1 by omega];simp [Q]];exact (fM (hM1s (fE hb))).2))
lemma h2Or {V:Type*} (U:Finset V) (u1 ul c2 cm2:V) (k:ℕ)
  (hk:5≤ k) (d:U.card=k-1)
  (e:c2∈U) (f:cm2∈U) (hu1U:u1∈U) (hulU:ul∈U)
  (g:u1≠c2) (i:u1≠cm2) (j:u1≠ul) (m:c2≠cm2):
  ∃ (qs:List V) (j1 j2:ℕ) (o:qs.length=k-1) (hj1:j1+1< qs.length) (hj2:j2+1< qs.length),
    qs.Nodup∧(∀ x,x∈qs↔x∈U)∧(∀ h0:0< qs.length,qs[0]'h0=u1)∧(∀ hl:qs.length-1< qs.length,qs[qs.length-1]'hl=ul)∧j1≠j2∧
    (qs[j1+1]'hj1=c2∨qs[j1+1]'hj1=cm2)∧
    ((qs[j2]'(Nat.lt_of_succ_lt hj2)=c2∧qs[j2+1]'hj2=cm2)∨(qs[j2]'(Nat.lt_of_succ_lt hj2)=cm2∧qs[j2+1]'hj2=c2)):=by
 by_cases hsp:ul=c2∨ul=cm2
 · let oth:=if ul=c2 then cm2 else c2
   have q:oth∈U:=by dsimp [oth];split_ifs<;>assumption
   have r:oth≠ul:=by dsimp [oth];split_ifs with h<;>[exact h▸m.symm;exact (hsp.resolve_left h)▸m]
   have u:oth≠u1:=by dsimp [oth];split_ifs<;>[exact i.symm;exact g.symm]
   let mid:=(((U.erase u1).erase ul).erase oth).toList
   have v:mid.length=k-4:=by rw [lTL,cEr (mE.mpr ⟨r,mE.mpr ⟨u,q⟩⟩),cEr (mE.mpr ⟨j.symm,hulU⟩),cEr hu1U];omega
   let qs:=u1::(mid++[oth,ul]);have o:qs.length=k-1:=by simp [qs,v];omega
   have w:∀ x,x∈qs↔x∈U:=fun x=>by
    simp only [qs,mCs,mAp,mLSg,nMN,or_false,mid,mTL,mE];refine ⟨by rintro (rfl|⟨_,_,_,hx⟩|rfl|rfl)<;>assumption,fun hx=>
     if h1:x=u1 then Or.inl h1 else if h2:x=oth then Or.inr (Or.inr (Or.inl h2))
     else if h3:x=ul then Or.inr (Or.inr (Or.inr h3)) else Or.inr (Or.inl ⟨h2,h3,h1,hx⟩)⟩
   have y:qs[k-3]=oth:=by simp only [show k-3=mid.length+1 by omega];simp [qs]
   have z:qs[k-2]=ul:=by simp only [show k-2=mid.length+2 by omega];simp [qs]
   have za:qs.Nodup:=nCs.mpr ⟨fun h=>by simp [mAp,mCs,mid,mTL,mE,u.symm,j] at h,
    nAp.mpr ⟨nTL _,nCs.mpr ⟨by simp [r],nSg ul⟩,fun a ha b hb he=>by subst he;simp at hb;have:=tM ha;rcases hb with rfl|rfl<;>simp [mid,mE] at this⟩⟩
   have zb:qs[k-4+1]=c2∨qs[k-4+1]=cm2:=by
    have zc:qs[k-4+1]=qs[k-3]:=by congr 1;omega
    rw [zc,y];dsimp [oth];split_ifs<;>[exact Or.inr rfl;exact Or.inl rfl]
   have zd:(qs[k-3]=c2∧qs[k-3+1]=cm2)∨(qs[k-3]=cm2∧qs[k-3+1]=c2):=by
    have zc:qs[k-3+1]=qs[k-2]:=by congr 1;omega
    rw [y,zc,z];dsimp [oth];split_ifs with h<;>[exact Or.inr ⟨rfl,h⟩;exact Or.inl ⟨rfl,hsp.resolve_left h⟩]
   refine ⟨qs,k-4,k-3,o,by omega,by omega,za,w,fun _=>rfl,
    fun _=>by rw [show qs[qs.length-1]=qs[k-2] by congr 1;omega];exact z,
    by omega,zb,zd⟩
 · push Not at hsp
   let mid:=((((U.erase u1).erase ul).erase c2).erase cm2).toList
   have v:mid.length=k-5:=by
    rw [lTL,cEr (mE.mpr ⟨m.symm,mE.mpr ⟨hsp.2.symm,mE.mpr ⟨i.symm,f⟩⟩⟩),cEr (mE.mpr ⟨hsp.1.symm,mE.mpr ⟨g.symm,e⟩⟩),cEr (mE.mpr ⟨j.symm,hulU⟩),cEr hu1U];omega
   let qs:=u1::c2::cm2::(mid++[ul]);have o:qs.length=k-1:=by simp [qs,v];omega
   have w:∀ x,x∈qs↔x∈U:=fun x=>by
    simp only [qs,mCs,mAp,mLSg,nMN,or_false,mid,mTL,mE];refine ⟨by rintro (rfl|rfl|rfl|⟨_,_,_,_,hx⟩|rfl)<;>assumption,fun hx=>
     if h1:x=u1 then Or.inl h1 else if h2:x=c2 then Or.inr (Or.inl h2)
     else if h3:x=cm2 then Or.inr (Or.inr (Or.inl h3)) else if h4:x=ul then Or.inr (Or.inr (Or.inr (Or.inr h4)))
     else Or.inr (Or.inr (Or.inr (Or.inl ⟨h3,h2,h4,h1,hx⟩)))⟩
   refine ⟨qs,0,1,o,by omega,by omega,nCs.mpr ⟨by simp [mAp,mCs,g,i,j,mid,mTL,mE],
    nCs.mpr ⟨by simp [mAp,mCs,m,hsp.1.symm,mid,mTL,mE],
     nCs.mpr ⟨by simp [mAp,mCs,hsp.2.symm,mid,mTL,mE],
      nAp.mpr ⟨nTL _,nSg ul,fun a ha b hb he=>by subst he;simp at hb;subst hb;have:=tM ha;simp [mid,mE] at this⟩⟩⟩⟩,
    w,fun _=>rfl,fun _=>by simp only [show qs.length-1=mid.length+3 by omega];simp [qs],
    by omega,Or.inl rfl,Or.inl ⟨rfl,rfl⟩⟩
set_option maxHeartbeats 400000 in
lemma h2Gb {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (d:3≤ m) (e:m≤ n) (hp:2≤ p) (f:n+m≤ p+1)
  (g:¬oL n m p⊑Gᶜ)
  (Z B A Gg:Finset V) (c2 cm2:V) (c:ℕ)
  (j:Z.card=p+1+(n+m)-2) (o:B.card=2*(p+1)-A.card)
  (r:2≤A.card) (za:A.card≤3)
  (zb:c=p+1+(n+m)-1-B.card) (zc:B.card< p+1+(n+m)-1)
  (zd:c2∈B) (ze:cm2∈B)
  (zf:dIn G Z c2≤ m-2) (zg:dIn G Z cm2≤ m-2) (zh:c2≠cm2)
  (zi:m+1≤Gg.card)
  (zj:∀ u∈B,u∉Z) (zk:∀ u∈B,dIn G Z u≤ m-1)
  (zl:∀ u∈A,u∉B)
  (zm:∀ z∈Gg,z∈Z) (zn:∀ z∈Gg,dIn G B z≤ p+1-4):
  ∀ z∈Gg,dIn Gᶜ ((A∪Z).erase z) z≤ c-1:=fun z hz=>by
 set k:=p+1;have hc1:1≤ c:=by omega
 have zo:c≤2:=by omega
 by_contra hbad;have zp:=zm z hz
 obtain ⟨Y,hYs,hYc⟩:=exS (show c≤(((A∪Z).erase z).filter (Gᶜ.Adj z)).card by rw [dEq];omega)
 have zq:Y⊆(A∪Z).erase z:=hYs.trans (fSb _ _);have zr:Disjoint Y B:=dL.mpr fun w hw hB'=>(mU.mp (fE (zq hw))).elim (fun hA'=>zl w hA' hB') (fun hZ'=>zj w hB' hZ')
 obtain ⟨y,hy⟩:=cPs.mp (by have:=lSd Y (Gg.erase z);rw [cEr hz,hYc] at this;omega:0<((Gg.erase z)\Y).card)
 have zs:=fE (sM hy).1;have zt:=zm y zs;have zu:=(eM (sM hy).1).1;have zv:=(sM hy).2;have zw:z∉Y:=fun h=>(eM (zq h)).1 rfl
 have zx:n+m+3-c≤ dIn Gᶜ B z:=by have:=dCN G B (fun h=>zj z h zp);have:=zn z hz;omega
 have zy:n+m+3-c≤ dIn Gᶜ B y:=by have:=dCN G B (fun h=>zj y h zt);have:=zn y zs;omega
 let B0:=(B.erase c2).erase cm2;have zz:∀ w,dIn Gᶜ B w-2≤ dIn Gᶜ B0 w:=fun w=>by
  have h1:=dDG Gᶜ B {c2,cm2} w;rw [show B\{c2,cm2}=B0 by ext x;simp [B0,mS,mE,mIs,mSg];tauto] at h1
  have:({c2,cm2}:Finset V).card≤2:=(cILe _ _).trans (by simp);omega
 obtain ⟨MB,hMBs,hMBc⟩:=exS (show m≤(B0.filter (Gᶜ.Adj y)).card by rw [dEq];have:=zz y;omega)
 obtain ⟨LB,hLBs,hLBc⟩:=exS (show n-c≤((B0\MB).filter (Gᶜ.Adj z)).card by rw [dEq];have:=dDG Gᶜ B0 MB z;have:=zz z;omega)
 have xa:MB⊆B:=hMBs.trans ((fSb _ _).trans ((eSb _ _).trans (eSb _ _)));have xb:LB⊆B:=hLBs.trans ((fSb _ _).trans (sdSb.trans ((eSb _ _).trans (eSb _ _))));have xc:Disjoint LB MB:=dL.mpr fun a ha hb=>(sM (fM (hLBs ha)).1).2 hb
 let U:=B\(LB∪MB);have xd:U.card=k-1:=by have:=cSd (uSb xb xa);rw [cUD xc,hLBc,hMBc] at this;dsimp [U];omega
 have xe:c2∈U:=mS.mpr ⟨zd,fun h=>(mU.mp h).elim (fun hl=>(eM (fE (sM (fM (hLBs hl)).1).1)).1 rfl) (fun hm'=>(eM (fE (fM (hMBs hm')).1)).1 rfl)⟩
 have xf:cm2∈U:=mS.mpr ⟨ze,fun h=>(mU.mp h).elim (fun hl=>(eM (sM (fM (hLBs hl)).1).1).1 rfl) (fun hm'=>(eM (fM (hMBs hm')).1).1 rfl)⟩
 have xg:3≤ dIn Gᶜ U z:=by have:=dDG Gᶜ B (LB∪MB) z;rw [cUD xc,hLBc,hMBc] at this;dsimp [U];omega
 have xh:3≤ dIn Gᶜ U y:=by have:=dDG Gᶜ B (LB∪MB) y;rw [cUD xc,hLBc,hMBc] at this;dsimp [U];omega
 obtain ⟨u1,hu1⟩:=cPs.mp (by have:=dDG Gᶜ U {c2,cm2} z;have:({c2,cm2}:Finset V).card≤2:=(cILe _ _).trans (by simp);rw [dEq Gᶜ];omega:0<((U\{c2,cm2}).filter (Gᶜ.Adj z)).card)
 have xi:=(sM (fM hu1).1).1;have xj:=(fM hu1).2;have xk:u1≠c2:=fun h=>(sM (fM hu1).1).2 (by simp [h])
 have xl:u1≠cm2:=fun h=>(sM (fM hu1).1).2 (by simp [h])
 obtain ⟨ul,hul⟩:=cPs.mp (by have:=dDG Gᶜ U {u1} y;rw [cSg] at this;rw [dEq Gᶜ];omega:0<((U\{u1}).filter (Gᶜ.Adj y)).card)
 have xm:=(sM (fM hul).1).1;have xn:=(fM hul).2;have xo:u1≠ul:=fun h=>(sM (fM hul).1).2 (by simp [h])
 obtain ⟨qs,j1,j2,hql,hj1,hj2,hqnd,hqm,hq0,hqls,hjne,hsp1,hsp2⟩:=h2Or U u1 ul c2 cm2 k (by omega) xd xe xf xi xm xk xl xo zh
 let W:=((Z.erase z).erase y)\Y
 have xp:(Z\W).card≤2+c:=
  (cLE (show Z\W⊆insert z (insert y Y) from fun w hw=>
   if h1:w=z then h1▸mIS _ _ else if h2:w=y then mIO (h2▸mIS _ _)
   else mIO (mIO (by by_contra hn;exact (sM hw).2 (mS.mpr ⟨mE.mpr ⟨h2,mE.mpr ⟨h1,(sM hw).1⟩⟩,hn⟩))))).trans
   (by have:=cILe z (insert y Y);have:=cILe y Y;omega)
 have xq:∀ u∈B,∀ v∈B,∀ {b:ℕ} (hb:b≤ dIn Gᶜ Z u+dIn Gᶜ Z v-Z.card-(2+c)) {dp:DecidablePred fun w=>Gᶜ.Adj u w∧Gᶜ.Adj v w},b≤(@Finset.filter V _ dp W).card:=fun u _ v _ _ hb dp=>by
  let Af:=Z.filter fun w=>Gᶜ.Adj u w∧Gᶜ.Adj v w
  have xr:dIn Gᶜ Z u+dIn Gᶜ Z v-Z.card≤Af.card:=by convert cNG Gᶜ Z u v
  have:=lSd (Z\W) Af
  have:=cLE (show Af\(Z\W)⊆@Finset.filter V _ dp W from fun w hw=>
   mF.mpr ⟨by by_contra hn;exact (sM hw).2 (mS.mpr ⟨(fM (sM hw).1).1,hn⟩),(fM (sM hw).1).2⟩);omega
 have xs:∀ q∈qs,q∈B:=fun q hq=>(sM ((hqm q).mp hq)).1
 have xt:∀ u∈B,u=c2∨u=cm2→ k+n≤ dIn Gᶜ Z u:=fun u hu hs=>by have:=dCN G Z (fun h=>zj u hu h);rcases hs with rfl|rfl<;>omega
 have xu:∀ u∈B,k+n-1≤ dIn Gᶜ Z u:=fun u hu=>by have:=dCN G Z (fun h=>zj u hu h);have:=zk u hu;omega
 obtain ⟨P,hP,hPl,hP0,hPlast,hPm⟩:=gTL (G:=Gᶜ) (W:=W) qs hqnd (fun q hq hW=>zj q (xs q hq) (fE (fE (sM hW).1))) (by omega) hj1 hj2 hjne
  (fun i hi _ _=>xq qs[i] (xs _ (gM _)) qs[i+1] (xs _ (gM _)) (b:=qs.length-3) (by have:=xu qs[i] (xs _ (gM _));have:=xu qs[i+1] (xs _ (gM _));omega))
  (xq qs[j1] (xs _ (gM _)) qs[j1+1] (xs _ (gM _)) (b:=qs.length-2) (by have:=xu qs[j1] (xs _ (gM _));have:=xt qs[j1+1] (xs _ (gM _)) hsp1;omega))
  (xq qs[j2] (xs _ (gM _)) qs[j2+1] (xs _ (gM _)) (b:=qs.length-1) (by have:=xt qs[j2] (xs _ (gM _)) (hsp2.imp And.left And.left);have:=xt qs[j2+1] (xs _ (gM _)) (hsp2.elim (fun h=>Or.inr h.2) (fun h=>Or.inl h.2));omega))
 have xv:∀ x∈P,x∈U∨x∈W:=fun x hx=>(hPm x hx).imp (hqm x).mp id
 let Q:=z::(P++[y]);have xw:IP Gᶜ Q:=iPC
  (iPN hP (fun h=>(xv y h).elim (fun hU=>zj y (sM hU).1 zt) (fun hW=>(eM (sM hW).1).1 rfl)) fun _=>by rw [gLE,hPlast (by omega),hqls (by omega)];exact aS xn)
  (fun h=>by simp [mAp] at h;exact h.elim (fun h1=>(xv z h1).elim (fun hU=>zj z (sM hU).1 zp) (fun hW=>(eM (fE (sM hW).1)).1 rfl)) zu.symm)
  (fun _=>by rw [hGE,gAL (show 0<P.length by omega),hP0 (by omega),hq0 (by omega)];exact xj)
 have xx:Disjoint LB Y:=dL.mpr fun a ha hb=>dL.mp zr hb (xb ha)
 have xy:Q.length=2*p+1:=by simp [Q,hPl,hql];omega
 exact g (bCp Q xw xy (LB∪Y) MB (by rw [cUD xx,hLBc,hYc];omega) (by omega)
  (fun a ha hQ'=>by
   simp [Q,mCs,mAp] at hQ';rcases mU.mp ha with h1|h2
   · rcases hQ' with rfl|hP'|rfl
     · exact zj a (xb h1) zp
     · exact (xv a hP').elim (fun hU=>(sM hU).2 (mUL _ h1)) (fun hW=>zj a (xb h1) (fE (fE (sM hW).1)))
     · exact zj a (xb h1) zt
   · rcases hQ' with rfl|hP'|rfl
     · exact zw h2
     · exact (xv a hP').elim (fun hU=>dL.mp zr h2 (sM hU).1) (fun hW=>(sM hW).2 h2)
     · exact zv h2)
  (fun b hb hQ'=>by
   simp [Q,mCs,mAp] at hQ';rcases hQ' with rfl|hP'|rfl
   · exact zj b (xa hb) zp
   · exact (xv b hP').elim (fun hU=>(sM hU).2 (mUR _ hb)) (fun hW=>zj b (xa hb) (fE (fE (sM hW).1)))
   · exact zj b (xa hb) zt)
  (dL.mpr fun a ha hb=>(mU.mp ha).elim (fun hl=>dL.mp xc hl hb) (fun hy'=>dL.mp zr hy' (xa hb)))
  (fun a ha=>(mU.mp ha).elim (fun hl=>(fM (hLBs hl)).2) (fun hy'=>(fM (hYs hy')).2))
  (fun b hb=>by rw [show Q[2*p]=y by simp only [show 2*p=P.length+1 by omega];simp [Q]];exact (fM (hMBs hb)).2))
lemma h2Bl {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (d:m≤ n) (hp:2≤ p) (e:n+m≤ p+1)
  (hN:fCd V=3*(p+1)+(n+m)-2)
  (g:¬oL n m p⊑G∧¬oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (o:C.length=2*(p+1))
  (q:n+m-1≤ dIn G (univ\C.toFinset) (C[0]))
  (Cs Z B A Gg:Finset V) (c:ℕ)
  (r:Cs=C.toFinset) (hZ:Z=univ\Cs)
  (hB:B=Cs.filter fun v=>dIn G Z v≤ m-1) (hA:A=Cs\B)
  (w:Gg=Z.filter fun z=>dIn G B z≤ p+1-4)
  (y:c=p+1+(n+m)-1-B.card)
  (za:B.card< p+1+(n+m)-1):
  3≤ m∧(∀ u∈B,dIn Gᶜ B u≤ m-2)∧C[2]∈B∧C[2*(p+1)-2]∈B∧
   m+1≤Gg.card∧∀ z∈Gg,dIn Gᶜ ((A∪Z).erase z) z≤ c-1:=by
 set k:=p+1;set s:=n+m
 let c0:=C[0];let c1:=C[1];let c2:=C[2];let zb:=C[2*k-2];let zc:=C[2*k-1];have zd:Z=univ\C.toFinset:=by rw [hZ,r]
 have ze:B=C.toFinset.filter fun v=>dIn G (univ\C.toFinset) v≤ m-1:=by rw [hB,hZ,r]
 have zf:A=C.toFinset\B:=by rw [hA,r]
 have ⟨_,hZc0,hAs0,hA30,hBc0⟩:=hAB hm d hp e hN g C hC o q
 have zg:Z.card=k+s-2:=by rw [zd];exact hZc0
 have zh:A⊆{zc,c0,c1}:=by rw [zf,ze];exact hAs0
 have zi:A.card≤3:=by rw [zf,ze];exact hA30
 have zj:B.card=2*k-A.card:=by rw [zf,ze];exact hBc0
 have zk:1≤ c:=by omega
 have zl:c≤2:=by omega
 have zm:2≤A.card:=by omega
 have ⟨hm3,hBb0⟩:=hBB hm d hp e hN g C hC o q (by rw [←ze,←zf];exact zm)
 have zn:∀ u∈B,dIn Gᶜ B u≤ m-2:=by rw [ze];exact hBb0
 have zo:dIn G Z c2≤ m-2:=by rw [zd];exact hP2 hm d hp g.1 C hC o q
 have zp:dIn G Z zb≤ m-2:=by rw [zd];exact hP2R hm d hp g.1 C hC o q
 have zq:c2∈B:=by rw [hB,r];exact mF.mpr ⟨tP (gM _),by omega⟩
 have zr:zb∈B:=by rw [hB,r];exact mF.mpr ⟨tP (gM _),by omega⟩
 have zs:∀ u∈B,u∉Z:=fun u hu hz=>by rw [hB] at hu;rw [hZ] at hz;exact (sM hz).2 (fM hu).1
 have zt:∀ u∈B,dIn G Z u≤ m-1:=fun u hu=>by rw [hB] at hu;exact (fM hu).2
 have zu:∀ u∈A,u∉Z:=fun u hu hz=>by rw [hA] at hu;rw [hZ] at hz;exact (sM hz).2 (sM hu).1
 have zv:∀ u∈A,u∉B:=fun u hu=>by rw [hA] at hu;exact (sM hu).2
 have zw:∀ z∈Gg,z∈Z:=fun z hz=>by rw [w] at hz;exact (fM hz).1
 have zx:∀ z∈Gg,dIn G B z≤ k-4:=fun z hz=>by rw [w] at hz;exact (fM hz).2
 have zy:∀ (i j:ℕ) (hi:i<2*k) (hj:j<2*k),i≠j→C[i]≠C[j]:=fun i j hi hj hne he=>
  hne (by have:=cFV ((nI hC.2.1) (a₁:=⟨i,by omega⟩) (a₂:=⟨j,by omega⟩) he);dsimp at this;exact this)
 have zz:c2≠zb:=zy 2 (2*k-2) (by omega) (by omega) (by omega)
 have xa:m+1≤Gg.card:=by
  by_contra hc
  have xb:∑ z∈Z,dIn G B z≤B.card*(m-1)-2:=by
   rw [hDC];have h1:=aSE B (fun u=>dIn G Z u) zq
   have h2:=aSE (B.erase c2) (fun u=>dIn G Z u) (mE.mpr ⟨zz.symm,zr⟩:zb∈B.erase c2)
   let Br:=(B.erase c2).erase zb
   have h3:∑ u∈Br,dIn G Z u≤Br.card*(m-1):=by simpa [smCn,smul_eq_mul] using sLS (s:=Br) fun u hu=>zt u (fE (fE hu))
   have xc:Br.card=B.card-2:=by rw [cEr (mE.mpr ⟨zz.symm,zr⟩),cEr zq];omega
   have xd:2≤B.card:=by omega
   have xe:2*(m-1)≤B.card*(m-1):=mLMR _ xd
   change dIn G Z zb+∑ u∈Br,dIn G Z u=∑ x∈B.erase c2,dIn G Z x at h2;rw [xc,Nat.sub_mul] at h3;omega
  have xf:(Z\Gg).card*(k-3)≤∑ z∈Z,dIn G B z:=by
   refine (?_:(Z\Gg).card*(k-3)≤∑ z∈Z\Gg,dIn G B z).trans (smLS (sdSb:Z\Gg⊆Z))
   simpa [smCn,smul_eq_mul] using sLS (s:=Z\Gg) (f:=fun _=>k-3) fun z hz=>by
    by_contra hh;exact (sM hz).2 (by rw [w];exact mF.mpr ⟨(sM hz).1,by omega⟩)
  have xg:k+n-2≤(Z\Gg).card:=by have:(Z\Gg).card=Z.card-Gg.card:=cSd (show Gg⊆Z from fun z hz=>zw z hz);omega
  have xh:(k+n-2)*(k-3)≤(2*k-2)*(m-1)-2:=(mLMR _ xg).trans (xf.trans (xb.trans (sLSR (mLMR _ (by omega)) 2)))
  have xi:((k+n-2:ℕ):ℤ)*((k-3:ℕ):ℤ)≤((2*k-2:ℕ):ℤ)*((m-1:ℕ):ℤ)-2:=by
   have:2≤(2*k-2)*(m-1):=Nat.mul_le_mul (by omega:2≤2*k-2) (by omega:1≤ m-1)
   exact_mod_cast xh
  rw [show ((k+n-2:ℕ):ℤ)=(k:ℤ)+n-2 by omega,show ((k-3:ℕ):ℤ)=(k:ℤ)-3 by omega,show ((2*k-2:ℕ):ℤ)=2*(k:ℤ)-2 by omega,show ((m-1:ℕ):ℤ)=(m:ℤ)-1 by omega] at xi
  have xj:(3:ℤ)≤ m:=by omega
  have xk:(m:ℤ)≤ n:=by omega
  have xl:(n:ℤ)+m≤ k:=by omega
  have xm:(2:ℤ)*m≤ k:=by omega
  have xn:(n:ℤ)+3≤ k:=by omega
  nlinarith only [xi,xj,xk,xl,xm,xn]
 have xo:=h2Gb hm3 d hp e g.2 Z B A Gg c2 zb c zg zj zm zi y za zq zr zo zp zz xa zs zt zv zw zx
 exact ⟨hm3,zn,zq,zr,xa,xo⟩
lemma h2Rd {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (d:m≤ n) (hp:2≤ p) (e:n+m≤ p+1)
  (f:¬oL n m p⊑G∧¬oL n m p⊑Gᶜ)
  (Z B A Gg:Finset V) (c0 c1 c2 cm2 cm1:V) (c:ℕ)
  (g:3≤ m) (j:Z.card=p+1+(n+m)-2) (o:B.card=2*(p+1)-A.card)
  (q:A⊆{cm1,c0,c1}) (w:2≤A.card) (y:A.card≤3)
  (za:c=p+1+(n+m)-1-B.card) (zb:B.card< p+1+(n+m)-1)
  (zc:∀ u∈B,dIn Gᶜ B u≤ m-2)
  (zd:c2∈B) (ze:cm2∈B) (zf:c0∈A)
  (zg:m+1≤Gg.card) (hgb:∀ z∈Gg,dIn Gᶜ ((A∪Z).erase z) z≤ c-1)
  (zh:∀ z∈Gg,z∈Z) (zi:∀ x∈A,x∉Z) (zj:∀ x∈A,x∉B) (zk:∀ x∈B,x∉Z)
  (zl:G.Adj c0 c1) (zm:G.Adj c1 c2) (zn:G.Adj c0 cm1) (zo:G.Adj cm1 cm2)
  (zp:c0≠c1) (zq:c0≠cm1) (zr:c1≠cm1):False:=by
 set k:=p+1;have zs:1≤ c:=by omega
 have zt:c≤2:=by omega
 obtain ⟨g1,hg1⟩:=cPs.mp (by omega:0<Gg.card);have zu:=zh g1 hg1;have zv:=hgb g1 hg1
 have zw:∃ (PA:List V) (b0:V),IP G PA∧PA.length=A.card∧(∀ x,x∈PA↔x∈A)∧b0∈B∧(∀ h0:0<PA.length,G.Adj g1 (PA[0]'h0))∧(∀ hl:PA.length-1<PA.length,G.Adj (PA[PA.length-1]'hl) b0):=by
  have zx:∀ x∈A,g1≠x:=fun x hx he=>zi x hx (he▸zu)
  by_cases h1A:c1∈A <;> by_cases hm1A:cm1∈A
  · have zy:A={cm1,c0,c1}:=sbAs q (iSb hm1A (iSb zf (sgSb.mpr h1A)))
    have zz:A.card=3:=by rw [zy,cIn (by simp [zq.symm,zr.symm]),cIn (by simp [zp]),cSg]
    by_cases hr:G.Adj g1 cm1
    · exact ⟨[cm1,c0,c1],c2,⟨by simp [zq.symm,zr.symm,zp],fun i hi=>match i with|0=>aS zn|1=>zl|_+2=>by simp at hi;omega⟩,by simp [zz],fun x=>by simp [zy],zd,fun _=>hr,fun _=>zm⟩
    · have xa:G.Adj g1 c1:=by
       by_contra hnb
       have:=cLE (show ({cm1,c1}:Finset V)⊆((A∪Z).erase g1).filter (Gᶜ.Adj g1) from fun x hx=>(mIs.mp hx).elim
        (fun he=>he▸mF.mpr ⟨mE.mpr ⟨(zx _ hm1A).symm,mUL _ hm1A⟩,zx _ hm1A,hr⟩)
        (fun he=>mSg.mp he▸mF.mpr ⟨mE.mpr ⟨(zx _ h1A).symm,mUL _ h1A⟩,zx _ h1A,hnb⟩))
       rw [cIn (by simp [zr.symm]),cSg,dEq] at this;omega
      exact ⟨[c1,c0,cm1],cm2,⟨by simp [zp.symm,zr,zq],fun i hi=>match i with|0=>aS zl|1=>zn|_+2=>by simp at hi;omega⟩,by simp [zz],fun x=>by simp [zy];tauto,ze,fun _=>xa,fun _=>zo⟩
  · have xb:A⊆{c0,c1}:=fun x hx=>by
     have:=q hx;simp only [mIs,mSg] at this ⊢
     rcases this with rfl|rfl|rfl
     · exact absurd hx hm1A
     · exact Or.inl rfl
     · exact Or.inr rfl
    have zy:A={c0,c1}:=sbAs xb (iSb zf (sgSb.mpr h1A));have zz:A.card=2:=by rw [zy,cIn (by simp [zp]),cSg]
    have xc:c=1:=by omega
    have xd:G.Adj g1 c0:=by
     by_contra hnb
     have xe:0<(((A∪Z).erase g1).filter (Gᶜ.Adj g1)).card:=cPs.mpr ⟨c0,mF.mpr ⟨mE.mpr ⟨(zx _ zf).symm,mUL _ zf⟩,zx _ zf,hnb⟩⟩
     rw [dEq] at xe;have xf:=zv;rw [xc] at xf;omega
    exact ⟨[c0,c1],c2,⟨by simp [zp],fun i hi=>match i with|0=>zl|_+1=>by simp at hi⟩,by simp [zz],fun x=>by simp [zy],zd,fun _=>xd,fun _=>zm⟩
  · have xb:A⊆{c0,cm1}:=fun x hx=>by
     have:=q hx;simp only [mIs,mSg] at this ⊢
     rcases this with rfl|rfl|rfl
     · exact Or.inr rfl
     · exact Or.inl rfl
     · exact absurd hx h1A
    have zy:A={c0,cm1}:=sbAs xb (iSb zf (sgSb.mpr hm1A));have zz:A.card=2:=by rw [zy,cIn (by simp [zq]),cSg]
    have xc:c=1:=by omega
    have xd:G.Adj g1 c0:=by
     by_contra hnb
     have xe:0<(((A∪Z).erase g1).filter (Gᶜ.Adj g1)).card:=cPs.mpr ⟨c0,mF.mpr ⟨mE.mpr ⟨(zx _ zf).symm,mUL _ zf⟩,zx _ zf,hnb⟩⟩
     rw [dEq] at xe;have xf:=zv;rw [xc] at xf;omega
    exact ⟨[c0,cm1],cm2,⟨by simp [zq],fun i hi=>match i with|0=>zn|_+1=>by simp at hi⟩,by simp [zz],fun x=>by simp [zy],ze,fun _=>xd,fun _=>zo⟩
  · exfalso;have xg:A⊆{c0}:=fun x hx=>by
     have:=q hx;simp only [mIs,mSg] at this ⊢
     rcases this with rfl|rfl|rfl
     · exact absurd hx hm1A
     · rfl
     · exact absurd hx h1A
    have h1:A.card≤1:=by simpa [cSg] using cLE xg
    omega
 obtain ⟨PA,b0,hPAp,hPAl,hPAm,hb0B,hg1PA,hPAb0⟩:=zw
 have xh:∃ P:List V,IP G P∧P.length=m-1∧(∀ h0:0<P.length,P[0]'h0=g1)∧(∀ x∈P,x∈Gg):=by
  have xi:∀ (r:ℕ),1≤ r→ r≤ m-1→∃ P:List V,IP G P∧P.length=r∧(∀ h0:0<P.length,P[0]'h0=g1)∧(∀ x∈P,x∈Gg):=by
   intro r;induction r with
   | zero=>intro h;omega
   | succ r ih=>
    intro _ hr2;by_cases h0:r=0
    · subst h0;exact ⟨[g1],iPS _,rfl,fun _=>rfl,fun x hx=>mLSg.mp hx▸hg1⟩
    · obtain ⟨P,hP,hPl,hP0,hPm⟩:=ih (by omega) (by omega)
      let cur:=P[r-1];let rem:=Gg\P.toFinset
      have xj:cur∈P:=gM _;have xk:3≤ rem.card:=by have:=cSd (show P.toFinset⊆Gg from fun x hx=>hPm x (mTF.mp hx));rw [tFC hP.1,hPl] at this;dsimp [rem];omega
      have xl:dIn Gᶜ rem cur≤1:=(dMn Gᶜ (fun x hx=>mE.mpr ⟨fun he=>(sM hx).2 (tP (he▸xj)),mUR _ (zh x (sM hx).1)⟩) cur).trans ((hgb cur (hPm cur xj)).trans (by omega))
      obtain ⟨nxt,hnxt⟩:=cPs.mp (by rw [dEq];have:=dCN G rem (v:=cur) (fun h=>(sM h).2 (tP xj));omega:0<(rem.filter (G.Adj cur)).card)
      refine ⟨P++[nxt],iPN hP (fun h=>(sM (fM hnxt).1).2 (tP h)) fun _=>by rw [gLE];simpa [cur,hPl] using (fM hnxt).2,
       by simp [hPl],fun _=>by rw [gAL (show 0<P.length by omega),hP0 (by omega)],
       fun x hx=>(mAp.mp hx).elim (hPm x) (fun h'=>mLSg.mp h'▸(sM (fM hnxt).1).1)⟩
  exact xi (m-1) (by omega) le_rfl
 obtain ⟨PZr,hPZrp,hPZrl,hPZr0,hPZrm⟩:=xh;let PZ:=PZr.reverse
 have xm:=iPR hPZrp;have xn:PZ.length=m-1:=by simp [PZ,hPZrl]
 have xo:∀ x∈PZ,x∈Gg:=fun x hx=>hPZrm x (mRv.mp hx)
 have xp:PZ[m-2]=g1:=by dsimp [PZ];rw [gRv];simp only [show PZr.length-1-(m-2)=0 by omega];exact hPZr0 (by omega)
 obtain ⟨bl,xl⟩:=cPs.mp (by rw [cEr hb0B];omega:0<(B.erase b0).card)
 have xq:=fE xl;have xr:=(eM xl).1;obtain ⟨MB,hMBs,hMBc⟩:=exS (show m≤((B.erase b0).filter (G.Adj bl)).card by
  rw [dEq];have h1:=dDG G B {b0} bl;rw [show B\{b0}=B.erase b0 by ext z;simp [mS,mE,mSg,and_comm],cSg] at h1
  have:=dCM G B xq;have:=zc bl xq;omega)
 let B':=B\MB;have xs:MB⊆B:=hMBs.trans ((fSb _ _).trans (eSb _ _));have xt:B'.card=B.card-m:=by have:=cSd xs;rw [hMBc] at this;exact this
 obtain ⟨PB,hPBp,hPBl,hPBm,hPB0,hPBlast⟩:=oHC (G:=G) (S:=B') (by omega)
  (mS.mpr ⟨hb0B,fun h=>(eM (fM (hMBs h)).1).1 rfl⟩)
  (mS.mpr ⟨xq,fun h=>G.loopless.irrefl bl (fM (hMBs h)).2⟩) xr.symm
  (fun a ha b hb _ _=>by have h1:dIn G B' a+dIn Gᶜ B' a=B'.card-1:=dCM G B' ha;have h2:dIn G B' b+dIn Gᶜ B' b=B'.card-1:=dCM G B' hb;have h3:dIn Gᶜ B' a≤ m-2:=(dMn Gᶜ (sdSb:B'⊆B) a).trans (zc a (sM ha).1);have h4:dIn Gᶜ B' b≤ m-2:=(dMn Gᶜ (sdSb:B'⊆B) b).trans (zc b (sM hb).1);omega)
 let Q:=PZ++(PA++PB);have xu:IP G Q:=iPA xm
  (iPA hPAp hPBp (fun x h1 h2=>zj x ((hPAm x).mp h1) (sM ((hPBm x).mp h2)).1) fun _ _=>by rw [gLE,hGE,hPB0 (by omega)];exact hPAb0 (by omega))
  (fun x h1 h2=>(mAp.mp h2).elim (fun hA'=>zi x ((hPAm x).mp hA') (zh x (xo x h1))) (fun hB'=>zk x (sM ((hPBm x).mp hB')).1 (zh x (xo x h1))))
  (fun _ _=>by rw [gLE,show PZ[PZ.length-1]=g1 by simp only [show PZ.length-1=m-2 by omega];exact xp,hAp (fun h=>by rw [h] at hPAl;simp at hPAl;omega),hGE];exact hg1PA (by omega))
 have xv:Q.length=2*p+1:=by simp [Q,xn,hPAl,hPBl,xt];omega
 have xw:Q[0]∈Gg:=by dsimp [Q];rw [gAL (show 0<PZ.length by omega)];exact xo _ (gM _)
 have xx:Q[2*p]=bl:=by dsimp [Q];rw [gAR (show PZ.length≤2*p by omega),gAR (show PA.length≤2*p-PZ.length by omega)];rw [show PB[2*p-PZ.length-PA.length]=PB[PB.length-1] by congr 1;omega];exact hPBlast (by omega)
 let LZ:=(Z\PZ.toFinset).filter (G.Adj (Q[0]))
 have xy:n≤LZ.card:=by
  dsimp [LZ];rw [dEq];have xz:Q[0]∈PZ:=by dsimp [Q];rw [gAL (show 0<PZ.length by omega)];exact gM _
  have xl:dIn Gᶜ (Z\PZ.toFinset) (Q[0])≤ c-1:=(dMn Gᶜ (fun x hx=>mE.mpr ⟨fun he=>(sM hx).2 (tP (he▸xz)),mUR _ (sM hx).1⟩) (Q[0])).trans (hgb _ xw)
  have ya:(Z\PZ.toFinset).card=Z.card-(m-1):=by have:=cSd (show PZ.toFinset⊆Z from fun x hx=>zh x (xo x (mTF.mp hx)));rw [tFC xm.1,xn] at this;exact this
  have:=dCN G (Z\PZ.toFinset) (v:=Q[0]) (fun h=>(sM h).2 (tP xz));omega
 exact f.1 (bCp Q xu xv LZ MB xy (by omega)
  (fun a ha hQ'=>by
   simp [Q,mAp] at hQ';rcases hQ' with h1|h2|h3
   · exact (sM (fM ha).1).2 (tP h1)
   · exact zi a ((hPAm a).mp h2) (sM (fM ha).1).1
   · exact zk a (sM ((hPBm a).mp h3)).1 (sM (fM ha).1).1)
  (fun b hb hQ'=>by
   simp [Q,mAp] at hQ';rcases hQ' with h1|h2|h3
   · exact zk b (xs hb) (zh b (xo b h1))
   · exact zj b ((hPAm b).mp h2) (xs hb)
   · exact (sM ((hPBm b).mp h3)).2 hb)
  (dL.mpr fun a ha hb=>zk a (xs hb) (sM (fM ha).1).1)
  (fun a ha=>(fM ha).2) (fun b hb=>by rw [xx];exact (fM (hMBs hb)).2))
lemma hC2 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (d:m≤ n) (hp:2≤ p) (e:n+m≤ p+1)
  (hN:fCd V=3*(p+1)+(n+m)-2)
  (f:¬oL n m p⊑G∧¬oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (g:C.length=2*(p+1))
  (o:n+m-1≤ dIn G (univ\C.toFinset) (C[0]))
  (q:(C.toFinset.filter fun v=>dIn G (univ\C.toFinset) v≤ m-1).card< p+1+(n+m)-1):False:=by
 set k:=p+1;set s:=n+m
 let Cs:=C.toFinset;let Z:=univ\Cs;let B:=Cs.filter fun v=>dIn G Z v≤ m-1;let A:=Cs\B
 let Gg:=Z.filter fun z=>dIn G B z≤ k-4
 let c0:=C[0];let c1:=C[1];let c2:=C[2];let r:=C[2*k-2];let u:=C[2*k-1];set c:=k+s-1-B.card
 have ⟨_,hZc,hAs,hA3,hBc⟩:=hAB hm d hp e hN f C hC g o
 change Z.card=k+s-2 at hZc;change A.card≤3 at hA3;change B.card=2*k-A.card at hBc
 have w:2≤A.card:=by change B.card< k+s-1 at q;omega
 have ⟨hm3,hBb,h2B,hm2B,hGg,hgb⟩:=h2Bl hm d hp e hN f C hC g o Cs Z B A Gg c rfl rfl rfl rfl rfl rfl q
 have y:c0∈A:=mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;dsimp [c0,Z,Cs] at this;omega⟩
 have za:∀ (i j:ℕ) (hi:i<2*k) (hj:j<2*k),i≠j→C[i]≠C[j]:=fun i j hi hj hne he=>
  hne (by have:=cFV ((nI hC.2.1) (a₁:=⟨i,by omega⟩) (a₂:=⟨j,by omega⟩) he);dsimp at this;exact this)
 have zb:G.Adj c0 c1:=by have h:=hC.2.2 0 (by omega);rwa [show C[(0+1)%C.length]'(nLt _ (show 0<C.length by omega))=c1 by dsimp [c1];congr 1;rw [g];exact nML (by omega)] at h
 have zc:G.Adj c1 c2:=by have h:=hC.2.2 1 (by omega);rwa [show C[(1+1)%C.length]'(nLt _ (show 0<C.length by omega))=c2 by dsimp [c2];congr 1;rw [g];exact nML (by omega)] at h
 have zd:G.Adj c0 u:=by
  have h:=hC.2.2 (2*k-1) (by omega)
  have ze:(2*k-1+1)%C.length=0:=by rw [g,show 2*k-1+1=2*k by omega,nMS]
  rw [show C[(2*k-1+1)%C.length]'(nLt _ (show 0<C.length by omega))=c0 by dsimp [c0];congr 1] at h;exact aS h
 have zf:G.Adj u r:=by have h:=hC.2.2 (2*k-2) (by omega);rw [show C[(2*k-2+1)%C.length]'(nLt _ (show 0<C.length by omega))=u by dsimp [u];congr 1;rw [g];exact nML (by omega)] at h;exact aS h
 exact h2Rd hm d hp e f Z B A Gg c0 c1 c2 r u c hm3 hZc hBc hAs w hA3 rfl q hBb h2B hm2B y hGg hgb
  (fun z hz=>(fM hz).1) (fun x hx hz=>(sM hz).2 (sM hx).1) (fun x hx=>(sM hx).2) (fun x hx hz=>(sM hz).2 (fM hx).1)
  zb zc zd zf (za 0 1 (by omega) (by omega) (by omega)) (za 0 (2*k-1) (by omega) (by omega) (by omega)) (za 1 (2*k-1) (by omega) (by omega) (by omega))
lemma hHC {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (d:m≤ n) (hp:2≤ p) (e:n+m≤ p+1)
  (hN:fCd V=3*(p+1)+(n+m)-2)
  (f:¬oL n m p⊑G∧¬oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (g:C.length=2*(p+1))
  (i:n+m-1≤ dIn G (univ\C.toFinset) (C[0])):False:=
 if h:p+1+(n+m)-1≤(C.toFinset.filter fun v=>dIn G (univ\C.toFinset) v≤ m-1).card
 then hC1 hm d hp e hN f C hC g h
 else hC2 hm d hp e hN f C hC g i (by omega)
lemma sBd:OMA.R_ramsey_number_odd_linked_double_stars_R1.H1:=by
 intro n m p hm hmn hp hs_le G
 by_contra hno
 have d:¬oL n m p⊑G∧¬oL n m p⊑Gᶜ:=not_or.mp hno
 have hN:fCd (Fin (n+m+3*p+1))=3*(p+1)+(n+m)-2:=by simp;omega
 rcases hEH G hm hmn hp hs_le hN d with ⟨C,hC,hCl,_,hhi⟩|⟨C,hC,hCl,_,hhi⟩
 · exact hHC hm hmn hp hs_le hN d C hC hCl hhi
 · exact hHC hm hmn hp hs_le hN ⟨d.2,by rw [compl_compl];exact d.1⟩ C hC hCl hhi
end OMA.P_ramsey_number_odd_linked_double_stars_R1_H1
theorem OMA.solution:OMA.R_ramsey_number_odd_linked_double_stars_R1.H1:=
  OMA.P_ramsey_number_odd_linked_double_stars_R1_H1.sBd
