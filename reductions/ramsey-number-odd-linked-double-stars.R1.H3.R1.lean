import OMAReductions.R_ramsey_number_odd_linked_double_stars_R1
import Mathlib

/-!
# Reduction ramsey-number-odd-linked-double-stars.R1.H3.R1

Reduces `OMA.R_ramsey_number_odd_linked_double_stars_R1.H3` (the intermediate
star-dominated regime `2 ≤ m ≤ n ≤ 2p`, `p + 2 ≤ n + m`, `N = 2n + 2m + 2p - 1`)
to the even-cycle-with-leaves Ramsey bound `R(C_{2k}^{+l}) ≤ 2k + 2l - 1`
(`k ≥ 3, l ≥ k`), split into two disjoint degree regimes:
* `H1`: balanced `(k + l - 1)`-regular 2-colorings of `K_{2k+2l-1}`.
* `H2`: unbalanced 2-colorings of `K_{2k+2l-1}` having a vertex of monochromatic degree ≥ `k + l`.
-/

namespace OMA.R_ramsey_number_odd_linked_double_stars_R1_H3_R1

def H1 : Prop :=
  ∀ k l : ℕ, 3 ≤ k → k ≤ l →
    ∀ G : SimpleGraph (Fin (2 * k + 2 * l - 1)),
      (∀ v : Fin (2 * k + 2 * l - 1),
        ∃ S : Finset (Fin (2 * k + 2 * l - 1)),
          S.card = k + l - 1 ∧ ∀ u, u ∈ S ↔ G.Adj v u) →
      (∃ f : Fin (2 * k) ↪ Fin (2 * k + 2 * l - 1),
        (∀ i j : Fin (2 * k), j.val = (i.val + 1) % (2 * k) → G.Adj (f i) (f j)) ∧
        ∃ L : Finset (Fin (2 * k + 2 * l - 1)),
          l ≤ L.card ∧ ∀ u ∈ L, (∀ i : Fin (2 * k), f i ≠ u) ∧
            ∀ z : Fin (2 * k), z.val = 0 → G.Adj (f z) u) ∨
      (∃ f : Fin (2 * k) ↪ Fin (2 * k + 2 * l - 1),
        (∀ i j : Fin (2 * k), j.val = (i.val + 1) % (2 * k) → Gᶜ.Adj (f i) (f j)) ∧
        ∃ L : Finset (Fin (2 * k + 2 * l - 1)),
          l ≤ L.card ∧ ∀ u ∈ L, (∀ i : Fin (2 * k), f i ≠ u) ∧
            ∀ z : Fin (2 * k), z.val = 0 → Gᶜ.Adj (f z) u)

def H2 : Prop :=
  ∀ k l : ℕ, 3 ≤ k → k ≤ l →
    ∀ G : SimpleGraph (Fin (2 * k + 2 * l - 1)),
      (∃ (v : Fin (2 * k + 2 * l - 1)) (S : Finset (Fin (2 * k + 2 * l - 1))),
        k + l ≤ S.card ∧ ((∀ u ∈ S, G.Adj v u) ∨ (∀ u ∈ S, Gᶜ.Adj v u))) →
      (∃ f : Fin (2 * k) ↪ Fin (2 * k + 2 * l - 1),
        (∀ i j : Fin (2 * k), j.val = (i.val + 1) % (2 * k) → G.Adj (f i) (f j)) ∧
        ∃ L : Finset (Fin (2 * k + 2 * l - 1)),
          l ≤ L.card ∧ ∀ u ∈ L, (∀ i : Fin (2 * k), f i ≠ u) ∧
            ∀ z : Fin (2 * k), z.val = 0 → G.Adj (f z) u) ∨
      (∃ f : Fin (2 * k) ↪ Fin (2 * k + 2 * l - 1),
        (∀ i j : Fin (2 * k), j.val = (i.val + 1) % (2 * k) → Gᶜ.Adj (f i) (f j)) ∧
        ∃ L : Finset (Fin (2 * k + 2 * l - 1)),
          l ≤ L.card ∧ ∀ u ∈ L, (∀ i : Fin (2 * k), f i ≠ u) ∧
            ∀ z : Fin (2 * k), z.val = 0 → Gᶜ.Adj (f z) u)

open OMA.S_ramsey_number_odd_linked_double_stars SimpleGraph
open scoped Classical
open Finset (univ biUnion_subset eq_univ_of_card sum_comm card_filter sum_insert filter_union)
open Finset renaming mem_of_mem_erase→ fE,mem_toList→ mTL,mem_filter→ mF,mem_sdiff→ mS,mem_erase→ mE,mem_image→ mI,mem_union_left→ mUL,mem_union_right→ mUR,mem_union→ mU,mem_inter→ mIn,mem_insert_self→ mIS,mem_insert_of_mem→ mIO,mem_insert→ mIs,mem_singleton→ mSg,mem_univ→ mUv,card_image_of_injective→ cII,card_sdiff_of_subset→ cSd,card_erase_of_mem→ cEr,card_union_of_disjoint→ cUD,card_insert_of_notMem→ cIn,card_le_card→ cLE,card_union_le→ cUL,card_pos→ cPs,one_lt_card→ oLC,le_card_sdiff→ lSd,exists_subset_card_eq→ exS,disjoint_left→ dL,filter_subset→ fSb,subset_univ→ sUv,nodup_toList→ nTL,inter_subset_left→ iSL,inter_subset_right→ iSR,eq_of_subset_of_card_le→ eSC,card_univ→ cUv,length_toList→ lTL,mem_biUnion→ mBU,card_biUnion→ cBU,filter_subset_filter→ fSF,card_image_le→ cIL,card_union_add_card_inter→ cUAI,card_le_univ→ cLU,card_singleton→ cSg,disjoint_singleton_right→ dSR,notMem_erase→ nME,union_subset→ uSb,erase_subset→ eSb,union_sdiff_of_subset→ uSd,add_sum_erase→ aSE,sum_le_sum→ sLS,sum_congr→ sCg,mem_Icc→ mIc,sdiff_subset→ sdSb,empty_subset→ emSb,sum_const→ smCn,subset_union_right→ sbUR,sum_le_sum_of_subset→ smLS,mem_product→ mPrd,card_eq_zero→ cEZ,notMem_empty→ nMEm,erase_eq_of_notMem→ eENM,insert_subset→ iSb,card_insert_le→ cILe,Subset.antisymm→ sbAs,singleton_subset_iff→ sgSb
open List (mem_flatMap getLast_singleton idxOf_lt_length_iff getElem_idxOf length_eq_one_iff)
open List renaming mem_of_mem_take→ mOT,mem_of_mem_drop→ mOD,mem_toFinset→ mTF,getElem_append_left→ gAL,getElem_append_right→ gAR,getElem_cons_succ→ gCS,getElem_cons_zero→ gCZ,getElem_reverse→ gRv,getElem_take→ gTk,getElem_drop→ gDr,getElem_ofFn→ gFn,getElem_mem→ gM,getElem_of_mem→ gOM,nodup_iff_injective_getElem→ nInj,toFinset_card_of_nodup→ tFC,length_append→ lAp,length_drop→ lDr,length_take→ lTk,length_reverse→ lRv,length_ofFn→ lFn,getLast_eq_getElem→ gLE,head_eq_getElem→ hGE,mem_append→ mAp,mem_reverse→ mRv,mem_ofFn→ mFn,length_pos_of_ne_nil→ lPN,nodup_append→ nAp,nodup_cons→ nCs,nodup_singleton→ nSg,take_append_drop→ tAD,eq_nil_of_length_eq_zero→ eNL,length_cons→ lCs,flatMap_cons→ fMC,length_map→ lMp,getElem_map→ gMp,mem_cons→ mCs,length_nil→ lNl,mem_of_mem_tail→ mOTl,exists_cons_of_ne_nil→ eCN,drop_sublist→ dSb,take_sublist→ tSb,nodup_reverse→ nRv,nodup_ofFn→ nOF,not_mem_nil→ nMN,getLast_append_of_ne_nil→ gLA,head_append_of_ne_nil→ hAp,mem_singleton→ mLSg,nodup_nil→ nNL
open Fintype renaming card_fin→ cFin,card→ fCd
open SimpleGraph renaming compl_adj→ cpAd
open Nat renaming min_eq_left→ mEqL,add_le_add_right→ aLAR,mul_le_mul_right→ mLMR,sub_le_sub_right→ sLSR,add_zero→ aZr,mod_mod→ mMd,mod_mod_of_dvd→ mMD
private abbrev fM {α} {s:Finset α} {p:α→ Prop} {dp:DecidablePred p} {a} (h:a∈@Finset.filter α p dp s):=mF.mp h
private abbrev sM {α} [DecidableEq α] {s t:Finset α} {a} (h:a∈s\t):=mS.mp h
private abbrev eM {α} [DecidableEq α] {s:Finset α} {a b} (h:a∈s.erase b):=mE.mp h
private abbrev tM {α} [DecidableEq α] {s:Finset α} {a} (h:a∈s.toList):=mTL.mp h
private abbrev tP {α} [DecidableEq α] {l:List α} {a} (h:a∈l):=mTF.mpr h
private abbrev nI {α} {l:List α} (h:l.Nodup):=nInj.mp h
private abbrev cFV {n} {a b : Fin n} (h : a=b):=congrArg Fin.val h
private abbrev nML:=@Nat.mod_eq_of_lt
private abbrev nAR:=@Nat.add_mod_right
private abbrev nDM:=@Nat.div_add_mod
private abbrev nAM:=@Nat.add_mul_mod_self_left
private abbrev nMS:=@Nat.mod_self
private abbrev nLt:=@Nat.mod_lt
private abbrev nSM:=@Nat.mod_eq_sub_mod
private abbrev nMM:=@Nat.mod_add_mod
private abbrev nAdM:=@Nat.add_mod
private abbrev nMdM:=@mMd
private abbrev aS {V} {G:SimpleGraph V} {u v:V} (h:G.Adj u v):=h.symm
private abbrev sG (V:Type*):=SimpleGraph V
private abbrev oL:=oddLinkedDoubleStar
private abbrev fI {α β:Sort*} (f:α→β):=Function.Injective f
private abbrev oSI {α:Type*} {a b:α} (h:some a=some b):=Option.some.inj h
private def IP {V:Type*} (G:sG V) (l:List V):Prop:=
 l.Nodup∧∀ (i:ℕ) (hi:i+1< l.length),G.Adj l[i] l[i+1]
private def IC {V:Type*} (G:sG V) (l:List V):Prop:=
 3≤ l.length∧l.Nodup∧∀ (i:ℕ) (hi:i< l.length),G.Adj l[i] (l[(i+1)%l.length]'(nLt _ (by omega)))
private lemma iPNl {V:Type*} {G:sG V}:IP G []:=
 ⟨nNL,fun _ h=>by simp at h⟩
private lemma iPS {V:Type*} {G:sG V} (x:V):IP G [x]:=
 ⟨nSg x,fun _ h=>by simp at h⟩
private lemma iPCT {V:Type*} {G:sG V} {l:List V}
  (hc:IC G l) {k:ℕ} (hk:k≤ l.length):IP G (l.take k):=by
 refine ⟨hc.2.1.sublist (tSb k l),fun i hi=>?_⟩
 have d:(l.take k).length=k:=by simp [lTk,mEqL hk]
 have e:i+1< l.length:=by omega
 have f:=hc.2.2 i (by omega)
 simp [nML e] at f;simpa [gTk] using f
private lemma iPR {V:Type*} {G:sG V} {l:List V}
  (hp:IP G l):IP G l.reverse:=by
 refine ⟨nRv.mpr hp.1,fun i hi=>?_⟩
 rw [lRv] at hi;rw [gRv,gRv];have hlt:l.length-1-(i+1)+1< l.length:=by omega
 have h:=hp.2 (l.length-1-(i+1)) hlt
 have d:l[l.length-1-(i+1)+1]'hlt=l[l.length-1-i]:=by congr 1;omega
 rw [d] at h;exact aS h
private lemma iPDr {V:Type*} {G:sG V} {l:List V}
  (hp:IP G l) (k:ℕ):IP G (l.drop k):=by
 refine ⟨hp.1.sublist (dSb k l),fun i hi=>?_⟩
 rw [lDr] at hi;rw [gDr,gDr];simpa [Nat.add_assoc] using hp.2 (k+i) (by omega)
private lemma iPTk {V:Type*} {G:sG V} {l:List V}
  (hp:IP G l) (k:ℕ):IP G (l.take k):=by
 refine ⟨hp.1.sublist (tSb k l),fun i hi=>?_⟩
 rw [lTk] at hi;rw [gTk,gTk];exact hp.2 i (by omega)
private lemma iPA {V:Type*} {G:sG V} {l₁ l₂:List V}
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
private lemma iPC {V:Type*} {G:sG V} {x:V} {l:List V}
  (hp:IP G l) (d:x∉l)
  (e:∀ (f:l≠[]),G.Adj x (l.head f)):IP G (x::l):=by
 simpa using iPA (iPS x) hp
  (fun a ha=>by simp at ha;subst ha;exact d)
  (fun _ f=>by simpa using e f)
private lemma iPN {V:Type*} {G:sG V} {l:List V} {x:V}
  (hp:IP G l) (d:x∉l)
  (e:∀ (f:l≠[]),G.Adj (l.getLast f) x):IP G (l++[x]):=
 iPA hp (iPS x)
  (fun a ha hb=>by simp at hb;subst hb;exact d ha)
  (fun f _=>by simpa using e f)
private lemma iPF {V:Type*} {G:sG V} {k:ℕ} (f:Fin k→V)
  (hinj:fI f)
  (hadj:∀ (i:ℕ) (hi:i+1< k),G.Adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩)):
  IP G (List.ofFn f):=
 ⟨nOF.mpr hinj,fun i hi=>by
  simp [lFn] at hi;simp [gFn];exact hadj i hi⟩
private lemma iCF {V:Type*} {G:sG V} {k:ℕ} (hk:3≤ k) (f:Fin k→V)
  (hinj:fI f)
  (hadj:∀ (i:ℕ) (hi:i< k),G.Adj (f ⟨i,hi⟩) (f ⟨(i+1)%k,nLt _ (by omega)⟩)):
  IC G (List.ofFn f):=
 ⟨by simp [hk],nOF.mpr hinj,fun i hi=>by
  simp [lFn] at hi;simp [lFn,gFn];exact hadj i hi⟩
private lemma iCP {V:Type*} {G:sG V} {l:List V}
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
private lemma iCGR {V:Type*} {l:List V} (r i:ℕ)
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
private lemma iCR {V:Type*} {G:sG V} {l:List V}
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
private lemma iCMR {V:Type*} {l:List V} (r:ℕ) (x:V):
  x∈l.drop (r%l.length)++l.take (r%l.length)↔x∈l:=by
 rw [mAp,or_comm,← mAp,tAD]
private lemma iCRv {V:Type*} {G:sG V} {l:List V}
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
private lemma cIA {V:Type*} {G:sG V} {C M:List V}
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
private lemma cCA {V:Type*} {G:sG V} {C M:List V}
  (hC:IC G C) (hM:IP G M)
  {a b:ℕ} (ha:a< b) (hb:b<C.length) {x:V}
  (d:x∉C) (e:x∉M) (f:∀ z∈M,z∉C)
  (g:G.Adj x (C[a])) (k:G.Adj x (C[b]))
  (m:∀ (_:M=[]),G.Adj (C[(b+1)%C.length]'(nLt _ (by have:=hC.1;omega))) (C[a+1]))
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
private lemma iCB {V:Type*} {G:sG V}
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
private lemma bCp {n m p:ℕ} {V:Type} {G:sG V}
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
private noncomputable def dIn {V:Type*} (G:sG V) (S:Finset V) (v:V):ℕ:=
 (S.filter (G.Adj v)).card
private lemma dEq {V:Type*} (G:sG V) (S:Finset V) (v:V) [DecidablePred (G.Adj v)]:
  (S.filter (G.Adj v)).card=dIn G S v:=congrArg Finset.card (by ext z;simp)
private lemma dCA {V:Type*} (G:sG V) (S:Finset V) (v:V):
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
private lemma dCN {V:Type*} (G:sG V) (S:Finset V) {v:V}
  (hv:v∉S):dIn G S v+dIn Gᶜ S v=S.card:=by
 rw [dCA,eENM hv]
private lemma dCM {V:Type*} (G:sG V) (S:Finset V) {v:V}
  (hv:v∈S):dIn G S v+dIn Gᶜ S v=S.card-1:=by
 rw [dCA,cEr hv]
private lemma dMn {V:Type*} (G:sG V) {S T:Finset V} (h:S⊆T) (v:V):
  dIn G S v≤ dIn G T v:=
 cLE (fSF _ h)
private lemma dDG {V:Type*} (G:sG V) (S T:Finset V) (v:V):
  dIn G S v-T.card≤ dIn G (S \ T) v:=by
 have h:(S.filter (G.Adj v)) \ T⊆(S \ T).filter (G.Adj v):=by
  intro x hx;simp [mS,mF] at hx ⊢;exact ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩
 exact (lSd T _).trans (cLE h)
private lemma dUD {V:Type*} (G:sG V) {S T:Finset V}
  (hd:Disjoint S T) (v:V):dIn G (S∪T) v=dIn G S v+dIn G T v:=by
 rw [dIn,dIn,dIn,filter_union];exact cUD (hd.mono (fSb _ _) (fSb _ _))
private lemma cNG {V:Type*} (G:sG V) (S:Finset V) (u v:V):
  dIn G S u+dIn G S v-S.card≤(S.filter (fun x=>G.Adj u x∧G.Adj v x)).card:=by
 have hu:=fSb (G.Adj u) S
 have hv:=fSb (G.Adj v) S
 have h1:=cUAI (S.filter (G.Adj u)) (S.filter (G.Adj v));have h2:(S.filter (G.Adj u)∪S.filter (G.Adj v)).card≤S.card:=
  cLE (uSb hu hv)
 have h3:S.filter (G.Adj u)∩S.filter (G.Adj v)=S.filter (fun x=>G.Adj u x∧G.Adj v x):=by
  ext x;simp [mIn,mF];tauto
 rw [h3] at h1;dsimp [dIn];omega
private lemma mLt {a b c:ℕ} (h1:b=c) (h2:0< c):a%c< b:=h1.symm▸nLt a h2
private lemma hDC {V:Type*} (G:sG V) (Z B:Finset V):
  ∑ z∈Z,dIn G B z=∑ u∈B,dIn G Z u:=by
 simp only [dIn,card_filter];rw [sum_comm];exact sCg rfl fun u _=>sCg rfl fun z _=>by
  by_cases h:G.Adj z u
  · simp [h,aS h]
  · simp [h,show ¬G.Adj u z from fun h'=>h (aS h')]
private lemma hRC {V:Type*} {G:sG V} {k:ℕ} (hk:2≤ k)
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

private lemma dLv {V:Type*} {Su Sv:Finset V} {n m:ℕ}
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
private noncomputable def neSet {V:Type*} (S:Finset V) (H:sG V):Finset (V × V):=
 (S ×ˢ S).filter fun q=>q.1≠q.2∧¬ H.Adj q.1 q.2

private lemma gLk {V : Type*} {G : sG V} {W : Finset V}
  (qs : List V) (hqs : qs.Nodup) (hqW : ∀ q∈qs,q∉W) (hne : qs≠[])
  (hcomm : ∀ (i : ℕ) (hi : i+1 < qs.length),
   qs.length - 1≤(W.filter (fun x=>G.Adj qs[i] x∧G.Adj qs[i+1] x)).card) :
  ∃ P : List V,IP G P∧P.length=2*qs.length - 1 ∧
   (∀ h0 : 0 < P.length,P[0]'h0=qs[0]'(lPN hne)) ∧
   (∀ hl : P.length - 1 < P.length,P[P.length - 1]'hl=qs[qs.length - 1]'(by have:=lPN hne;omega)) ∧
   (∀ x∈P,x∈qs∨x∈W) ∧
   (P.toFinset∩W).card=qs.length - 1:=by
 have hbuild : ∀ (k : ℕ) (hk : k < qs.length),
   ∃ P : List V,IP G P∧P.length=2*k+1 ∧
    (∀ h0 : 0 < P.length,P[0]'h0=qs[0]'(by omega)) ∧
    (∀ hl : P.length - 1 < P.length,P[P.length - 1]'hl=qs[k]'hk) ∧
    (∀ x∈P,x∈qs.take (k+1)∨x∈W) ∧
    (P.toFinset∩W).card=k:=by
  intro k
  induction k with
  | zero =>
   intro hk
   exact ⟨[qs[0]'hk],iPS _,rfl,fun _=>rfl,fun _=>rfl,
    (fun x hx=>by simp at hx;subst hx;left;exact List.mem_iff_getElem.mpr ⟨0,by simp [lTk];omega,by rw [gTk]⟩),
    by simp [hqW _ (gM hk)]⟩
  | succ k ih =>
   intro hk
   obtain ⟨P,hP,hPlen,hP0,hPlast,hPmem,hPcard⟩:=ih (by omega)
   have hc:=hcomm k hk
   have hsub_pos : 0 < ((W.filter (fun x=>G.Adj qs[k] x∧G.Adj qs[k+1] x)) \ (P.toFinset∩W)).card:=by
    have:=lSd (P.toFinset∩W) (W.filter (fun x=>G.Adj qs[k] x∧G.Adj qs[k+1] x))
    omega
   obtain ⟨x,hx⟩:=cPs.mp hsub_pos
   have ⟨hxf,hxnot⟩:=mS.mp hx
   have ⟨hxW,hxadj1,hxadj2⟩:=mF.mp hxf
   have hx_not_P : x∉P:=fun h=>hxnot (mIn.mpr ⟨mTF.mpr h,hxW⟩)
   have hq_not_P : qs[k+1]'hk∉P:=fun h=>by
    rcases hPmem _ h with ht | hw
    · obtain ⟨j,hj,heq⟩:=gOM ht
      simp [lTk] at hj;rw [gTk] at heq
      have:=cFV ((nInj.mp hqs) (a₁:=⟨j,by omega⟩) (a₂:=⟨k+1,hk⟩) heq)
      dsimp at this;omega
    · exact hqW _ (gM hk) hw
   have hq_ne_x : qs[k+1]'hk≠x:=fun h=>hqW _ (gM hk) (h▸hxW)
   let P1:=P++[x]
   let P2:=P1++[qs[k+1]'hk]
   have hP1 : IP G P1:=iPN hP hx_not_P (fun _=>by
    rw [gLE,hPlast (by omega)];exact hxadj1)
   have hP2 : IP G P2:=iPN hP1
    (fun h=>by simp [P1,mAp] at h;rcases h with h' | rfl<;>[exact hq_not_P h';exact hq_ne_x rfl])
    (fun _=>by simp [P1,aS hxadj2])
   have hP2len : P2.length=2*(k+1)+1:=by simp [P2,P1,hPlen];omega
   refine ⟨P2,hP2,hP2len,?_,?_,?_,?_⟩
   · intro _;dsimp [P2,P1];rw [gAL (by simp),gAL (by omega),hP0 (by omega)]
   · intro _;dsimp [P2];rw [gAR (by simp [P1,hPlen])];simp [P1,hPlen]
   · intro y hy;simp [P2,P1,mAp] at hy
     rcases hy with h | rfl | rfl
     · rcases hPmem y h with ht | hw
       · left
         obtain ⟨j,hj,rfl⟩:=gOM ht
         simp [lTk] at hj;rw [gTk]
         exact List.mem_iff_getElem.mpr ⟨j,by simp [lTk];omega,by rw [gTk]⟩
       · right;exact hw
     · right;exact hxW
     · left;exact List.mem_iff_getElem.mpr ⟨k+1,by simp [lTk];omega,by rw [gTk]⟩
   · have heq : P2.toFinset∩W=insert x (P.toFinset∩W):=by
      ext y;simp [P2,P1,mIn,mTF,mIs]
      constructor
      · rintro ⟨rfl | rfl | hy,hyW⟩
        · exact Or.inl rfl
        · exact absurd hyW (hqW _ (gM hk))
        · exact Or.inr ⟨hy,hyW⟩
      · rintro (rfl | ⟨hy,hyW⟩)
        · exact ⟨Or.inl rfl,hxW⟩
        · exact ⟨Or.inr (Or.inr hy),hyW⟩
     rw [heq,cIn hxnot,hPcard]
 have hpos:=lPN hne
 obtain ⟨P,hP,hPlen,hP0,hPlast,hPmem,hPcard⟩:=hbuild (qs.length - 1) (by omega)
 exact ⟨P,hP,by omega,hP0,hPlast,
  fun x hx=>(hPmem x hx).imp mOT id,hPcard⟩

private lemma hP2 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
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
private lemma hP2R {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
   (hm:2≤ m) (d:m≤ n) (hp:2≤ p)
   (e:¬ oL n m p ⊑ G)
   (C:List V) (hC:IC G C) (f:C.length=2*(p+1))
   (g:n+m-1≤ dIn G (univ \ C.toFinset) (C[0])):
   dIn G (univ \ C.toFinset) (C[2*(p+1)-2])≤ m-2:=by
 set k:=p+1;obtain ⟨Cr,hCrl,hCr,hCr_set,hCr_el⟩:=hRC (by omega) C hC f
 have i:Cr[0]=C[0]:=by rw [hCr_el 0 (by omega)];congr 1;simp
 have j:Cr[2]=C[2*k-2]:=by
   rw [hCr_el 2 (by omega)];congr 1;exact nML (by omega)
 have:=hP2 hm d hp e Cr hCr hCrl (by rw [hCr_set,i];exact g)
 rwa [hCr_set,j] at this

private lemma hS1 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
   (hm:2≤ m) (_e:m≤ n) (hp:2≤ p)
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
private lemma h1_switch2 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
   (hm:2≤ m) (_e:m≤ n) (hp:2≤ p)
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

private lemma jBC_s1_surgery {V:Type*} [Fintype V] (G:sG V)
  (A B:Finset V) (r:ℕ) (hr:2≤ r)
  (C:List V) (hC:IC G C) (hClen:C.length=2*r)
  (zk:∀ (i:ℕ) (hi:i<C.length),(i%2=0→ C[i]∈A)∧(i%2=1→ C[i]∈B))
  (i j:Fin r) (hji:j≠i) (hjn:j≠⟨(i.val+1)%r,nLt _ (by omega)⟩)
  (x y:V) (hxA:x∈A) (hyB:y∈B) (hxC:x∉C) (hyC:y∉C)
  (hdisj:Disjoint A B)
  (hxy:G.Adj x y)
  (hxbi:G.Adj x (C[2*i.val+1]'(by omega)))
  (hwjy:G.Adj (C[2*j.val]'(by omega)) y)
  (hwnibj:G.Adj (C[2*((i.val+1)%r)]'(by have:=nLt (i.val+1) (show 0< r by omega);omega)) (C[2*j.val+1]'(by omega))):
  ∃ C':List V,IC G C'∧C'.length=2*(r+1)∧
   ∀ (u:ℕ) (hu:u<C'.length),(u%2=0→ C'[u]∈A)∧(u%2=1→ C'[u]∈B):=by
 let ni:Fin r:=⟨(i.val+1)%r,nLt _ (by omega)⟩
 let w:Fin r→ V:=fun idx=>C[2*idx.val]'(by omega)
 let b:Fin r→ V:=fun idx=>C[2*idx.val+1]'(by omega)
 have zb:∀ a∈A,∀ b'∈B,a≠b':=fun a ha b' hb' he=>dL.mp hdisj ha (he▸hb')
 have zn:∀ idx:Fin r,b idx∈B:=fun idx=>(zk _ (by omega)).2 (by omega)
 let t:=(j.val+r-ni.val)%r
 have hnt_eq:(ni.val+t)%r=j.val:=by
  by_cases hle:ni.val≤ j.val
  · have:t=j.val-ni.val:=by dsimp [t];rw [show j.val+r-ni.val=(j.val-ni.val)+r by omega,nAR,nML (by omega)]
    rw [this,show ni.val+(j.val-ni.val)=j.val by omega,nML j.isLt]
  · have:t=j.val+r-ni.val:=nML (by omega)
    rw [this,show ni.val+(j.val+r-ni.val)=j.val+r by omega,nAR,nML j.isLt]
 have ht1:1≤ t:=by
  by_contra hc;have h0:t=0:=by omega
  exact hjn (Fin.ext (by rw [h0,aZr,nML ni.isLt] at hnt_eq;exact hnt_eq.symm))
 have htr2:t≤ r-2:=by
  by_contra hc;have hrm1:t=r-1:=by have:=nLt (j.val+r-ni.val) (show 0< r by omega);omega
  have hji':j.val=i.val:=by
   rw [hrm1] at hnt_eq;dsimp [ni] at hnt_eq
   by_cases hwrap:i.val+1=r
   · rw [hwrap,nMS,Nat.zero_add,nML (by omega)] at hnt_eq;omega
   · have hi':=i.isLt
     rw [nML (show i.val+1< r by omega),show i.val+1+(r-1)=i.val+r by omega,nAR,nML hi'] at hnt_eq;exact hnt_eq.symm
  exact hji (Fin.ext hji')
 let Cr:=C.drop ((2*ni.val)%C.length)++C.take ((2*ni.val)%C.length)
 have hCr:IC G Cr:=iCR hC (2*ni.val);have hCrl:Cr.length=2*r:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
 have hCrel:∀ idx (hidx:idx<2*r),Cr[idx]'(by omega)=C[(2*ni.val+idx)%(2*r)]'(by rw [hClen];exact nLt _ (by omega)):=fun idx hidx=>by
  dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];simp only [hClen]
 let P1:=Cr.take (2*t+1);let P2:=(Cr.drop (2*t+1)).take (2*r-2*t-2)
 have hP1l:P1.length=2*t+1:=by simp [P1,lTk];omega
 have hP2l:P2.length=2*r-2*t-2:=by simp [P2,lTk,lDr];omega
 have hP10:P1[0]'(by omega)=w ni:=by
  dsimp [P1];rw [gTk,hCrel 0 (by omega)];dsimp [w];congr 1;exact nML (show 2*ni.val<2*r by omega)
 have hP1last:P1[2*t]'(by omega)=w j:=by
  dsimp [P1];rw [gTk,hCrel (2*t) (by omega)];dsimp [w];congr 1
  have hq:r*((ni.val+t) / r)+j.val=ni.val+t:=by have:=nDM (ni.val+t) r;rwa [hnt_eq] at this
  have h1:2*ni.val+2*t=2*j.val+2*r*((ni.val+t) / r):=by linarith
  rw [h1,nAM];exact nML (show 2*j.val<2*r by omega)
 have hP20:P2[0]'(by omega)=b j:=by
  dsimp [P2];rw [gTk,gDr,hCrel (2*t+1) (by omega)];dsimp [b];congr 1
  have hq:r*((ni.val+t) / r)+j.val=ni.val+t:=by have:=nDM (ni.val+t) r;rwa [hnt_eq] at this
  have h1:2*ni.val+(2*t+1)=(2*j.val+1)+2*r*((ni.val+t) / r):=by linarith
  rw [h1,nAM];exact nML (show 2*j.val+1<2*r by omega)
 have hP2last:P2[2*r-2*t-3]'(by omega)=w i:=by
  dsimp [P2];rw [gTk,gDr]
  have hCridx:2*t+1+(2*r-2*t-3)=2*r-2:=by omega
  simp only [hCridx];rw [hCrel (2*r-2) (by omega)];dsimp [w];congr 1
  dsimp [ni];by_cases hwrap:i.val+1=r
  · rw [hwrap,nMS];simp only [Nat.mul_zero,Nat.zero_add];rw [nML (by omega)];omega
  · have hi':=i.isLt;rw [nML (show i.val+1< r by omega),show 2*(i.val+1)+(2*r-2)=2*i.val+2*r by omega,nAR];exact nML (show 2*i.val<2*r by omega)
 have hdisj12:∀ u∈P1,u∉P2:=fun u h1 h2=>by
  have hnd:(Cr.take (2*t+1)++Cr.drop (2*t+1)).Nodup:=by simpa [tAD] using hCr.2.1
  exact (nAp.mp hnd).2.2 u h1 u (mOT h2) rfl
 have hyCr:y∉Cr:=fun h=>hyC ((iCMR _ y).mp h)
 have hxCr:x∉Cr:=fun h=>hxC ((iCMR _ x).mp h)
 have hbi_not:b i∉P1∧b i∉P2:=by
  have hbi_eq:Cr[2*r-1]'(by omega)=b i:=by
   rw [hCrel (2*r-1) (by omega)];dsimp [b];congr 1
   dsimp [ni];by_cases hwrap:i.val+1=r
   · rw [hwrap,nMS];simp only [Nat.mul_zero,Nat.zero_add];rw [nML (by omega)];omega
   · have hi':=i.isLt;rw [nML (show i.val+1< r by omega),show 2*(i.val+1)+(2*r-1)=(2*i.val+1)+2*r by omega,nAR];exact nML (show 2*i.val+1<2*r by omega)
  constructor<;>intro hm
  · obtain ⟨idx,hidx,he⟩:=gOM hm;simp [P1,lTk] at hidx;rw [gTk] at he
    have:=cFV ((nI hCr.2.1) (a₁:=⟨idx,by omega⟩) (a₂:=⟨2*r-1,by omega⟩) (he.trans hbi_eq.symm));dsimp at this;omega
  · obtain ⟨idx,hidx,he⟩:=gOM hm;simp [P2,lTk,lDr] at hidx;rw [gTk,gDr] at he
    have:=cFV ((nI hCr.2.1) (a₁:=⟨2*t+1+idx,by omega⟩) (a₂:=⟨2*r-1,by omega⟩) (he.trans hbi_eq.symm));dsimp at this;omega
 have hbi_ney:b i≠y:=fun h=>hyC (h▸gM _)
 have hmid:IP G [y,x,b i]:=⟨by simp [(zb _ hxA y hyB).symm,zb _ hxA (b i) (zn i),hbi_ney.symm],
  fun u hu=>match u with|0=>aS hxy|1=>hxbi|_+2=>by simp only [lCs,lNl] at hu;omega⟩
 have hbi_wi:G.Adj (b i) (w i):=by
  have:=hC.2.2 (2*i.val) (by omega)
  rw [show C[(2*i.val+1)%C.length]'(nLt _ (show 0<C.length by omega))=b i by dsimp [b];congr 1;exact nML (by omega)] at this;exact aS this
 have hP1p:IP G P1:=iPCT hCr (by omega)
 have hP2p:IP G P2.reverse:=iPR (iPTk (iPDr (by simpa using iPCT hCr le_rfl) _) _)
 have htail:IP G ([y,x,b i]++P2.reverse):=iPA hmid hP2p
  (fun u h1 h2=>by simp at h1;rcases h1 with rfl|rfl|rfl<;>[exact hyCr (mOD (mOT (mRv.mp h2)));exact hxCr (mOD (mOT (mRv.mp h2)));exact hbi_not.2 (mRv.mp h2)])
  (fun _ _=>by
   have hhd:P2.reverse.head (by intro h;have:=congrArg List.length h;simp [lRv,hP2l] at this;omega)=w i:=by
    rw [hGE,gRv];convert hP2last using 2;omega
   rw [gLE];simp only [hhd];exact hbi_wi)
 let C':=P1++([y,x,b i]++P2.reverse)
 have hC'p:IP G C':=iPA hP1p htail
  (fun u h1 h2=>by simp at h2;rcases h2 with rfl|rfl|rfl|h2'<;>[exact hyCr (mOT h1);exact hxCr (mOT h1);exact hbi_not.1 h1;exact hdisj12 u h1 h2'])
  (fun _ _=>by
   have hlst:P1.getLast (by intro h;simp [h] at hP1l)=w j:=by
    rw [gLE];convert hP1last using 2;omega
   rw [hlst];simpa using hwjy)
 have hC'l:C'.length=2*(r+1):=by simp [C',hP1l,hP2l];omega
 have hC'c:IC G C':=iCP hC'p (by omega) (by
  have hfst:C'[0]'(by omega)=w ni:=by dsimp [C'];rw [gAL (by omega),hP10]
  have hlst:C'[C'.length-1]'(by omega)=b j:=by
   have hge:P1.length≤ C'.length-1:=by rw [hC'l,hP1l];omega
   have hsub_eq:C'.length-1-P1.length=(2*r-2*t-3)+3:=by rw [hC'l,hP1l];omega
   have hstep:C'[C'.length-1]'(by omega)=([y,x,b i]++P2.reverse)[C'.length-1-P1.length]'(by simp [hP2l];omega):=
    gAR hge
   rw [hstep]
   simp only [hsub_eq]
   change (y::x::b i::P2.reverse)[(2*r-2*t-3)+3]'(by simp [hP2l];omega)=b j
   rw [gCS,gCS,gCS,gRv];convert hP20 using 2;omega
  rw [hlst,hfst];exact aS hwnibj)
 have hC'a:∀ u (hu:u<C'.length),(u%2=0→ C'[u]∈A)∧(u%2=1→ C'[u]∈B):=fun u hu=>by
  dsimp [C']
  by_cases h1:u< P1.length
  · rw [gAL h1];dsimp [P1];rw [gTk,hCrel u (by omega)]
    have xe:((2*ni.val+u)%(2*r))%2=(2*ni.val+u)%2:=mMD _ ⟨r,rfl⟩
    have xf:(2*ni.val+u)%(2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
    exact ⟨fun hp=>(zk _ xf).1 (by omega),fun hp=>(zk _ xf).2 (by omega)⟩
  · rw [gAR (by omega)]
    by_cases h2:u-P1.length<3
    · rcases (show u-P1.length=0∨u-P1.length=1∨u-P1.length=2 by omega) with h|h|h <;>
       simp [h,hyB,hxA,zn i]<;>omega
    · have hu_lt:u-P1.length<(y::x::b i::P2.reverse).length:=by simp [hP2l];rw [hP1l] at h1 ⊢;rw [hC'l] at hu;omega
      have hu3_lt:(u-P1.length-3)+3<(y::x::b i::P2.reverse).length:=by omega
      change (u%2=0→ (y::x::b i::P2.reverse)[u-P1.length]'hu_lt∈A)∧(u%2=1→ (y::x::b i::P2.reverse)[u-P1.length]'hu_lt∈B)
      have hidx_eq:∀ (m:ℕ) (hm:m+3<(y::x::b i::P2.reverse).length),
        (y::x::b i::P2.reverse)[m+3]'hm=P2.reverse[m]'(by simp [lRv] at hm ⊢;omega):=fun _ _=>rfl
      have hcr_lt:2*t+1+(2*r-2*t-2-1-(u-P1.length-3))<2*r:=
       lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) _) (by have:=htr2;have:=ht1;omega)
      have hget:(y::x::b i::P2.reverse)[u-P1.length]'hu_lt=C[(2*ni.val+(2*t+1+(2*r-2*t-2-1-(u-P1.length-3))))%(2*r)]'(by rw [hClen];exact nLt _ (by omega)):=by
       have h1':(y::x::b i::P2.reverse)[u-P1.length]'hu_lt=(y::x::b i::P2.reverse)[(u-P1.length-3)+3]'hu3_lt:=by congr 1;omega
       have h2':P2.reverse[u-P1.length-3]'(by simp [lRv] at hu3_lt ⊢;omega)=P2[2*r-2*t-2-1-(u-P1.length-3)]'(by rw [hP2l];omega):=by rw [gRv];congr 1;rw [hP2l]
       rw [h1',hidx_eq,h2'];dsimp [P2];rw [gTk,gDr,hCrel _ hcr_lt]
      rw [hget]
      let idx:=2*ni.val+(2*t+1+(2*r-2*t-2-1-(u-P1.length-3)))
      have xe:(idx%(2*r))%2=idx%2:=mMD _ ⟨r,rfl⟩
      have xf:idx%(2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
      have hpar:idx%2=u%2:=by dsimp [idx];rw [hP1l] at h1 h2 ⊢;rw [hC'l] at hu;omega
      exact ⟨fun hp=>(zk _ xf).1 (by omega),fun hp=>(zk _ xf).2 (by omega)⟩
 exact ⟨C',hC'c,hC'l,hC'a⟩

set_option maxHeartbeats 600000 in
private lemma jBC_thresh {V:Type*} [Fintype V] (G:sG V)
  (A B:Finset V) (l:ℕ) (e:Disjoint A B)
  (f:2≤ A.card) (g:A.card≤ l-1) (o:B.card≤ 2*l-1)
  (q:∀ a∈A,l≤ dIn G B a)
  (a0:V) (ha0:a0∈A) (qa0:l+1≤ dIn G B a0):
  ∃ C:List V,IC G C∧C.length=2*A.card∧
   (∀ (i:ℕ) (hi:i<C.length),(i%2=0→ C[i]∈A)∧(i%2=1→ C[i]∈B)):=by
 let za:List V→ Prop:=fun C=>
  IC G C∧∃ m:ℕ,2≤ m∧C.length=2*m∧
   ∀ (i:ℕ) (hi:i<C.length),(i%2=0→ C[i]∈A)∧(i%2=1→ C[i]∈B)
 have zb:∀ a∈A,∀ b∈B,a≠b:=fun a ha b hb he=>dL.mp e ha (he▸hb)
 have zc:∀ C,za C→ C.length / 2≤ A.card:=fun C ⟨hC,m,_,hml,hma⟩=>by
  let img:=(univ:Finset (Fin m)).image fun j=>C[2*j.val]'(by omega)
  have hc:img.card=m:=by
   rw [cII];· simp
   · intro a b hab;have:=cFV ((nI hC.2.1) (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨2*b.val,by omega⟩) hab);dsimp at this;ext;omega
  have zd:img⊆A:=fun x hx=>by obtain ⟨j,_,rfl⟩:=mI.mp hx;exact (hma _ (by omega)).1 (by omega)
  have:=cLE zd;omega
 have ze:∃ C,za C:=by
  obtain ⟨a2,ha2e⟩:=cPs.mp (by rw [cEr ha0];omega:0<(A.erase a0).card)
  have ha2:=fE ha2e;have hne:a0≠a2:=(eM ha2e).1.symm
  have zf:=cNG G B a0 a2;have:=q a2 ha2
  obtain ⟨b1,hb1,b2,hb2,hbne⟩:=oLC.mp (by omega:1<(B.filter fun b=>G.Adj a0 b∧G.Adj a2 b).card)
  have ⟨hb1B,ha1b1,ha2b1⟩:=fM hb1;have ⟨hb2B,ha1b2,ha2b2⟩:=fM hb2
  exact ⟨[a0,b1,a2,b2],⟨by simp,by simp [hne,hbne,zb _ ha0 _ hb1B,zb _ ha0 _ hb2B,zb _ ha2 _ hb2B,(zb _ ha2 _ hb1B).symm],
   fun i hi=>match i with|0=>ha1b1|1=>aS ha2b1|2=>ha2b2|3=>by simpa using aS ha1b2|_+4=>by simp only [lCs,lNl] at hi;omega⟩,
   2,le_rfl,rfl,fun i hi=>match i with
    | 0=>⟨fun _=>ha0,by simp⟩|1=>⟨by simp,fun _=>hb1B⟩
    | 2=>⟨fun _=>ha2,by simp⟩|3=>⟨by simp,fun _=>hb2B⟩|_+4=>by simp only [lCs,lNl] at hi;omega⟩
 let zg:=(Finset.Icc 2 A.card).filter fun r=>∃ C,za C∧C.length=2*r
 obtain ⟨C0,hC0⟩:=ze;obtain ⟨r0,hr0_ge,hC0l,_⟩:=hC0.2
 have zh:zg.Nonempty:=⟨r0,mF.mpr ⟨mIc.mpr ⟨hr0_ge,by have:=zc C0 hC0;omega⟩,C0,hC0,hC0l⟩⟩
 let r:=zg.max' zh
 obtain ⟨hrI,C,hC,hClen⟩:=fM (Finset.max'_mem zg zh)
 change C.length=2*r at hClen
 have zi:2≤ r:=(mIc.mp hrI).1;have zj:r≤ A.card:=(mIc.mp hrI).2
 have zk:∀ i (hi:i<C.length),(i%2=0→ C[i]∈A)∧(i%2=1→ C[i]∈B):=by obtain ⟨_,_,_,ha⟩:=hC.2;exact ha
 by_cases hdone:r=A.card
 · exact ⟨C,hC.1,by omega,zk⟩
 exfalso
 have zl:∀ C',za C'→ C'.length≤ 2*r:=fun C' hC'=>by
  obtain ⟨m,ye,hml,_⟩:=hC'.2
  have:=Finset.le_max' zg m (mF.mpr ⟨mIc.mpr ⟨ye,by have:=zc C' hC';omega⟩,C',hC',hml⟩);omega
 let w:Fin r→ V:=fun i=>C[2*i.val]'(by omega)
 let b:Fin r→ V:=fun i=>C[2*i.val+1]'(by omega)
 have zm:∀ i,w i∈A:=fun i=>(zk _ (by omega)).1 (by omega)
 have zn:∀ i,b i∈B:=fun i=>(zk _ (by omega)).2 (by omega)
 have zo:=nI hC.1.2.1;let CA:Finset V:=univ.image w;let CB:Finset V:=univ.image b
 have zp:CA.card=r:=by
  rw [cII];· simp
  · intro i j he;ext;have:=cFV (zo (a₁:=⟨2*i.val,by omega⟩) (a₂:=⟨2*j.val,by omega⟩) he);dsimp at this;omega
 have zq:CB.card=r:=by
  rw [cII];· simp
  · intro i j he;ext;have:=cFV (zo (a₁:=⟨2*i.val+1,by omega⟩) (a₂:=⟨2*j.val+1,by omega⟩) he);dsimp at this;omega
 have hpick:∃ x∈A\CA,(a0∉CA→ x=a0):=by
  by_cases ha0C:a0∈CA
  · obtain ⟨x,hx⟩:=cPs.mp (by have:=cSd (show CA⊆A from fun a ha=>by obtain ⟨i,_,rfl⟩:=mI.mp ha;exact zm i);omega:0<(A\CA).card)
    exact ⟨x,hx,fun h=>absurd ha0C h⟩
  · exact ⟨a0,mS.mpr ⟨ha0,ha0C⟩,fun _=>rfl⟩
 obtain ⟨x,hx,hxa0_if⟩:=hpick
 have ⟨hxA,hxCA⟩:=sM hx
 have zr:x∉C:=fun h=>by
  obtain ⟨i,hi,rfl⟩:=gOM h
  by_cases he:i%2=0
  · exact hxCA (mI.mpr ⟨⟨i / 2,by omega⟩,mUv _,by simp [w];congr 1;omega⟩)
  · exact zb _ hxA _ ((zk i hi).2 (by omega)) rfl
 let B':=B\CB
 have zs:B'.card=B.card-r:=by rw [cSd (fun v hv=>by obtain ⟨i,_,rfl⟩:=mI.mp hv;exact zn i),zq]
 have zt:∀ y∈B',y∉C:=fun y hy hm=>by
  obtain ⟨j,hj,he⟩:=gOM hm
  by_cases hp:j%2=0
  · exact zb _ ((zk j hj).1 hp) y (sM hy).1 he
  · exact (sM hy).2 (mI.mpr ⟨⟨j / 2,by omega⟩,mUv _,by dsimp [b];rw [← he];congr 1;omega⟩)
 let Nx:=B'.filter (G.Adj x);let N:Fin r→ Finset V:=fun i=>B'.filter (G.Adj (w i))
 let I:Finset (Fin r):=univ.filter fun i=>G.Adj x (b i)
 set s:=I.card
 let nxt:Fin r→ Fin r:=fun i=>⟨(i.val+1)%r,nLt _ (by omega)⟩
 have zu:l-s≤ Nx.card:=by
  have zd:B.filter (G.Adj x)⊆Nx∪I.image b:=fun y hy=>by
   obtain ⟨hyB,ha⟩:=fM hy
   by_cases hc:y∈CB
   · obtain ⟨i,_,rfl⟩:=mI.mp hc;exact mUR _ (mI.mpr ⟨i,mF.mpr ⟨mUv _,ha⟩,rfl⟩)
   · exact mUL _ (mF.mpr ⟨mS.mpr ⟨hyB,hc⟩,ha⟩)
  have:=(cLE zd).trans (cUL _ _);have:(I.image b).card≤ s:=cIL
  have:=q x hxA;dsimp [dIn] at this;omega
 have zv:∀ i:Fin r,l-r≤ (N i).card:=fun i=>by
  have h1:=dDG G B CB (w i);rw [zq] at h1;have h2:=q (w i) (zm i);dsimp [N,B',dIn] at h1 h2 ⊢;omega
 have hNx_hi:x=a0→ l+1-s≤ Nx.card:=fun hx0=>by
  have zd:B.filter (G.Adj x)⊆Nx∪I.image b:=fun y hy=>by
   obtain ⟨hyB,ha⟩:=fM hy
   by_cases hc:y∈CB
   · obtain ⟨i,_,rfl⟩:=mI.mp hc;exact mUR _ (mI.mpr ⟨i,mF.mpr ⟨mUv _,ha⟩,rfl⟩)
   · exact mUL _ (mF.mpr ⟨mS.mpr ⟨hyB,hc⟩,ha⟩)
  have:=(cLE zd).trans (cUL _ _);have:(I.image b).card≤ s:=cIL
  have:=hx0▸qa0;dsimp [dIn] at this;omega
 have hN_hi:∀ i:Fin r,w i=a0→ l+1-r≤ (N i).card:=fun i hwi=>by
  have h1:=dDG G B CB (w i);rw [zq] at h1;have h2:=hwi▸qa0;dsimp [N,B',dIn] at h1 h2 ⊢;omega
 have zw:∀ (C0:List V) (y:V),IC G C0→ ∀ (hC0l:C0.length=2*r),(∀ z,z∈C0↔ z∈C)→
   (∀ t (ht:t<C0.length),(t%2=0→ C0[t]∈B)∧(t%2=1→ C0[t]∈A))→
   y∈B'→ G.Adj x y→ G.Adj x (C0[0]'(by omega))→ G.Adj (C0[2*r-1]'(by omega)) y→ False:=by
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
   IC G Cr∧Cr.length=2*r∧(∀ z,z∈Cr↔ z∈C)∧
   (rot%2=1→ rev=false→ ∀ t (ht:t<Cr.length),(t%2=0→ Cr[t]∈B)∧(t%2=1→ Cr[t]∈A))∧
   (rot%2=0→ rev=true→ ∀ t (ht:t<Cr.length),(t%2=0→ Cr[t]∈B)∧(t%2=1→ Cr[t]∈A)):=by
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
 · have h0ext:∀ (i0:Fin r),
     1≤ (Nx∩N i0).card→ 2≤ (Nx∩N (nxt i0)).card→ False:=fun i0 h0c h1c=>by
    let i1:=nxt i0
    obtain ⟨y,hy⟩:=cPs.mp (by omega:0<(Nx∩N i0).card)
    obtain ⟨z,hz⟩:=cPs.mp (by have h1:=lSd {y} (Nx∩N i1);rw [cSg] at h1;change 2≤ (Nx∩N i1).card at h1c;omega:0<((Nx∩N i1)\{y}).card)
    have ⟨hyNx,hyN0⟩:=mIn.mp hy
    have ⟨hzI,hzy⟩:=sM hz;have ⟨hzNx,hzN1⟩:=mIn.mp hzI
    have xg:=(fM hyNx).1;have xh:=(fM hzNx).1
    let Cr:=C.drop ((2*i1.val)%C.length)++C.take ((2*i1.val)%C.length)
    have xi:IC G Cr:=iCR hC.1 (2*i1.val);have xj:Cr.length=2*r:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
    let xk:=Cr.take (2*r-1);have xl:xk.length=2*r-1:=by simp [xk,lTk];omega
    have h0:xk[0]'(by omega)=w i1:=by
     dsimp [xk,Cr,w];rw [gTk,iCGR _ _ (by omega) (by omega)];simp only [hClen,aZr]
     congr 1;exact nML (by omega)
    have hl:xk[2*r-2]'(by omega)=w i0:=by
     dsimp [xk,Cr,w,i1,nxt];rw [gTk,iCGR _ _ (by omega) (by omega)];simp only [hClen]
     congr 1;by_cases hwrap:i0.val+1=r
     · rw [hwrap,nMS];simp only [Nat.mul_zero,Nat.zero_add];rw [nML (show 2*r-2<2*r by omega)];omega
     · have hi0:=i0.isLt
       rw [nML (show i0.val+1< r by omega),show 2*(i0.val+1)+(2*r-2)=2*i0.val+2*r by omega,nAR,nML (show 2*i0.val<2*r by omega)]
    have xm:IP G [y,x,z]:=⟨by simp [(zb _ hxA y (sM xg).1).symm,zb _ hxA z (sM xh).1,(by simp at hzy;exact Ne.symm hzy)],
     fun j hj=>match j with|0=>aS (fM hyNx).2|1=>(fM hzNx).2|_+2=>by simp only [lCs,lNl] at hj;omega⟩
    let C':=xk++[y,x,z];have zx:IP G C':=iPA (iPCT xi (by omega)) xm
     (fun u hu ht=>by
      have hm:=(iCMR (2*i1.val) u).mp (mOT hu);simp at ht;rcases ht with rfl|rfl|rfl<;>[exact zt u xg hm;exact zr hm;exact zt u xh hm])
     (fun _ _=>by rw [gLE];simp [xl,show 2*r-1-1=2*r-2 by omega,hl,List.head_cons];exact (fM hyN0).2)
    have zy:C'.length=2*(r+1):=by simp [C',xl];omega
    have:=zl C' ⟨iCP zx (by omega) (by
     rw [show C'[C'.length-1]'(by omega)=z by rw [← gLE (by simp [C'])];simp [C'],
       gAL (by omega),h0];exact aS (fM hzN1).2),
     r+1,by omega,zy,fun t ht=>by
     dsimp [C'];by_cases h1:t< xk.length
     · rw [gAL h1];dsimp [xk,Cr];rw [gTk,iCGR _ _ (by omega) (by omega)]
       have xe:((2*i1.val+t)%C.length)%2=(2*i1.val+t)%2:=mMD _ ⟨r,hClen⟩
       have xf:(2*i1.val+t)%C.length<C.length:=nLt _ (by omega)
       exact ⟨fun hp=>(zk _ xf).1 (by omega),fun hp=>(zk _ xf).2 (by omega)⟩
     · rw [gAR (by omega)]
       rcases (show t-xk.length=0∨t-xk.length=1∨t-xk.length=2 by omega) with h|h|h <;>
        simp [h,hxA,(sM xg).1,(sM xh).1]<;>omega⟩
    omega
   by_cases hxa0:x=a0
   · have hNx2:=hNx_hi hxa0;let i0:Fin r:=⟨0,by omega⟩
     have zf:∀ i:Fin r,2≤ (Nx∩N i).card:=fun i=>by
      have h1:=cUAI Nx (N i);have h2:=cLE (uSb (fSb _ _) (fSb _ _):Nx∪N i⊆B');have:=zv i;omega
     exact h0ext i0 (by have:=zf i0;omega) (zf (nxt i0))
   · have ha0C:a0∈CA:=by by_contra hn;exact hxa0 (hxa0_if hn)
     obtain ⟨i1,_,hwi1⟩:=mI.mp ha0C
     let i0:Fin r:=⟨(i1.val+r-1)%r,nLt _ (by omega)⟩
     have hnxt0:nxt i0=i1:=by
      ext;dsimp [nxt,i0];by_cases h0:i1.val=0
      · rw [h0,show 0+r-1=r-1 by omega,nML (show r-1< r by omega),show r-1+1=r by omega,nMS]
      · have hi1:=i1.isLt
        rw [show i1.val+r-1=(i1.val-1)+r by omega,nAR,nML (show i1.val-1< r by omega),show i1.val-1+1=i1.val by omega,nML hi1]
     have h0c:1≤ (Nx∩N i0).card:=by
      have h1:=cUAI Nx (N i0);have h2:=cLE (uSb (fSb _ _) (fSb _ _):Nx∪N i0⊆B');have:=zv i0;omega
     have h1c:2≤ (Nx∩N i1).card:=by
      have h1:=cUAI Nx (N i1);have h2:=cLE (uSb (fSb _ _) (fSb _ _):Nx∪N i1⊆B');have:=hN_hi i1 hwi1;omega
     exact h0ext i0 h0c (by rw [hnxt0];exact h1c)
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
     by_cases hxa0:x=a0
     · have h1:=hNx_hi hxa0;have h2:=zv i
       have xq:=cLE (uSb (fSb _ _) (fSb _ _):Nx∪N i⊆B');rw [cUD (xn i hi).1] at xq;omega
     · have ha0C:a0∈CA:=by by_contra hn;exact hxa0 (hxa0_if hn)
       obtain ⟨j,_,hwj⟩:=mI.mp ha0C
       by_cases hji:j=i
       · subst hji;have h2:=hN_hi j hwj
         have xq:=cLE (uSb (fSb _ _) (fSb _ _):Nx∪N j⊆B');rw [cUD (xn j hi).1] at xq;omega
       · by_cases hjn:j=nxt i
         · subst hjn;have h2:=hN_hi (nxt i) hwj
           have xq:=cLE (uSb (fSb _ _) (fSb _ _):Nx∪N (nxt i)⊆B');rw [cUD (xn i hi).2] at xq;omega
         · have hNxn:=cLE (uSb (fSb _ _) (fSb _ _):Nx∪N (nxt i)⊆B');rw [cUD (xn i hi).2] at hNxn
           have hNni_eq:(N (nxt i)).card=l-r:=by have:=zv (nxt i);omega
           have hCB_adj:G.Adj (w (nxt i)) (b j):=by
            have hsub:B.filter (G.Adj (w (nxt i)))⊆N (nxt i)∪CB:=fun v hv=>by
             obtain ⟨hvB,hva⟩:=fM hv;by_cases hvC:v∈CB<;>[exact mUR _ hvC;exact mUL _ (mF.mpr ⟨mS.mpr ⟨hvB,hvC⟩,hva⟩)]
            have hdcb:r≤ (CB.filter (G.Adj (w (nxt i)))).card:=by
             have hsub2:B.filter (G.Adj (w (nxt i)))⊆N (nxt i)∪CB.filter (G.Adj (w (nxt i))):=fun v hv=>by
              obtain ⟨hvB,hva⟩:=fM hv;by_cases hvC:v∈CB<;>[exact mUR _ (mF.mpr ⟨hvC,hva⟩);exact mUL _ (mF.mpr ⟨mS.mpr ⟨hvB,hvC⟩,hva⟩)]
             have hc:=(cLE hsub2).trans (cUL _ _);have:=q (w (nxt i)) (zm (nxt i));dsimp [dIn] at this;omega
            have heq:CB.filter (G.Adj (w (nxt i)))=CB:=eSC (fSb _ _) (by rw [zq];exact hdcb)
            have hbjCB:b j∈CB:=mI.mpr ⟨j,mUv _,rfl⟩
            exact (fM (heq.symm▸hbjCB)).2
           have hNxj:1≤ (Nx∩N j).card:=by
            have h1:=cUAI Nx (N j);have h2:=cLE (uSb (fSb _ _) (fSb _ _):Nx∪N j⊆B');have:=hN_hi j hwj;omega
           obtain ⟨y,hy⟩:=cPs.mp hNxj;have ⟨hyNx,hyNj⟩:=mIn.mp hy;have hyB':=(fM hyNx).1
           obtain ⟨C',hC'c,hC'l,hC'a⟩:=jBC_s1_surgery G A B r zi C hC.1 hClen zk i j hji hjn x y hxA (sM hyB').1 zr (zt y hyB') e (fM hyNx).2 (fM hi).2 (fM hyNj).2 hCB_adj
           have:=zl C' ⟨hC'c,r+1,by omega,hC'l,hC'a⟩;omega
   · have xr:∀ i∈I,∀ j∈I,i≠j→ Disjoint (N (nxt i)) (N (nxt j)):=fun i hi j hj hij=>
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
        dsimp [s1];rw [gTk,xy 0 (by omega)];dsimp [b];congr 1;rw [nAR,nML (by omega)]
       have yd:s1[2*(r-d)-1]'(by omega)=w (nxt j):=by
        dsimp [s1];rw [gTk,xy _ (by omega)];dsimp [w,nxt];congr 1
        have h1:=nDM (i.val+d) r;have ye:2*r*((i.val+d) / r)=2*(r*((i.val+d) / r)):=Nat.mul_assoc 2 r _
        rw [show 2*i.val+1+2*r-(2*(r-d)-1)=2*(j.val+1)+2*r*((i.val+d) / r) by omega,nAM,Nat.mul_mod_mul_left]
       have yf:s2[0]'(by omega)=b j:=by
        dsimp [s2];rw [gDr,xy _ (by omega)];dsimp [b];congr 1
        have h1:=nDM (i.val+d) r;have ye:2*r*((i.val+d) / r)=2*(r*((i.val+d) / r)):=Nat.mul_assoc 2 r _
        rw [show 2*i.val+1+2*r-2*(r-d)=(2*j.val+1)+2*r*((i.val+d) / r) by omega,nAM,nML (by omega)]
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
         rw [List.getLast_cons (by simp),gLA _ (by simpa using yk),List.getLast_reverse,hGE,yf]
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
             set yl:=2*i.val+1+2*r-(2*(r-d)+(2*d-1-(t'-(2*(r-d)+1))))
             have xe:(yl%(2*r))%2=yl%2:=mMD _ ⟨r,rfl⟩
             have xf:yl%(2*r)<C.length:=by rw [hClen];exact nLt _ (by omega)
             exact ⟨fun hp=>(zk _ xf).1 (by omega),fun hp=>(zk _ xf).2 (by omega)⟩⟩
       omega
     have ym:Nx.card+∑ i∈I,(N (nxt i)).card≤ B'.card:=by
      have zd:Nx∪I.biUnion (fun i=>N (nxt i))⊆B':=uSb (fSb _ _) (biUnion_subset.mpr fun _ _=>fSb _ _)
      have yn:=cLE zd
      rw [cUD (dL.mpr fun z hz1 hz2=>by obtain ⟨i,hi,hzi⟩:=mBU.mp hz2;exact dL.mp (xn i hi).2 hz1 hzi),cBU xr] at yn;exact yn
     have yo:s*(l-r)≤ ∑ i∈I,(N (nxt i)).card:=by
      calc s*(l-r)=∑ _i∈I,(l-r):=by simp [s]
        _≤ ∑ i∈I,(N (nxt i)).card:=sLS fun i _=>zv (nxt i)
     have yq:2*(s-1)≤ (s-1)*(l-r):=by rw [Nat.mul_comm 2];exact Nat.mul_le_mul_left _ (by omega)
     have yr:s*(l-r)=(l-r)+(s-1)*(l-r):=by
      conv_lhs=>rw [show s=1+(s-1) by omega]
      rw [Nat.add_mul,Nat.one_mul]
     omega

set_option maxHeartbeats 400000 in
private lemma hPB_H3 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (hmn:m≤ n) (hp:2≤ p) (hs_ge:p+2≤ n+m)
  (hN:fCd V=2*n+2*m+2*p-1)
  (f:¬ oL n m p ⊑ Gᶜ)
  (C:List V) (hC:IC G C) (g:C.length=2*(p+1))
  {u v:V} {X:Finset V}
  (o:X⊆C.toFinset) (q:X.card=p+1)
  (r:u∈X) (za:v∈X) (zb:u≠v)
  (zc:dIn G (univ\C.toFinset) u≤ m-2)
  (zd:dIn G (univ\C.toFinset) v≤ m-1)
  (ze:∀ w∈X,dIn G (univ\C.toFinset) w≤ n+m-2):
  (n+m-(p+2))+((C.toFinset\X).filter fun w=>Gᶜ.Adj u w∨Gᶜ.Adj v w).card≤
    ((univ\C.toFinset).filter fun z=>G.Adj u z∧G.Adj v z).card:=by
 set k:=p+1;set s:=n+m;set l:=s-1;set d:=s-(p+2)
 let zf:=C.toFinset;let Z:=univ\zf
 have zg:zf.card=2*k:=by rw [tFC hC.2.1,g]
 have zh:Z.card=2*l-1:=by
  have:=cSd (sUv zf);rw [cUv,hN,zg] at this;dsimp [Z];omega
 let zi:sG V:=
  { Adj:=fun x y=>Gᶜ.Adj x y∧(x=u∧y∈Z→ Gᶜ.Adj v y)∧(y=u∧x∈Z→ Gᶜ.Adj v x)
    symm:=⟨fun _ _ ⟨h1,h2,h3⟩=>⟨aS h1,h3,h2⟩⟩
    loopless:=⟨fun x h=>Gᶜ.loopless.irrefl x h.1⟩ }
 let X':=X.erase v
 have zj:X'.card=k-1:=by rw [cEr za,q]
 have zk:u∈X':=mE.mpr ⟨zb,r⟩
 have zl:Disjoint X' Z:=dL.mpr fun a ha hb=>(sM hb).2 (o (fE ha))
 have hdeg_u:l+1≤ dIn zi Z u:=by
  have zp:Z.filter (zi.Adj u)=Z.filter (fun z=>Gᶜ.Adj u z∧Gᶜ.Adj v z):=by
   ext z;simp only [mF,zi]
   exact ⟨fun ⟨hz,h1,h2,_⟩=>⟨hz,h1,h2 ⟨trivial,hz⟩⟩,
    fun ⟨hz,h1,h2⟩=>⟨hz,h1,fun _=>h2,fun ⟨he,_⟩=>absurd (he▸hz) (fun h=>(sM h).2 (o r))⟩⟩
  rw [← dEq zi,zp];have zq:=cNG Gᶜ Z u v
  have zr:=dCN G Z (fun h=>(sM h).2 (o r));have zs:=dCN G Z (fun h=>(sM h).2 (o za))
  change dIn G Z u≤ m-2 at zc;change dIn G Z v≤ m-1 at zd
  calc l+1≤ dIn Gᶜ Z u+dIn Gᶜ Z v-Z.card:=by omega
    _≤ _:=zq
    _=_:=congrArg Finset.card (by ext z;simp)
 have zm:∀ w∈X',l≤ dIn zi Z w:=fun w hw=>by
  by_cases hwu:w=u
  · subst hwu;omega
  · have zn:w∈zf:=o (fE hw);have zo:w∉Z:=fun h=>(sM h).2 zn
    have zp:Z.filter (zi.Adj w)=Z.filter (Gᶜ.Adj w):=by
     ext z;simp only [mF,zi]
     exact ⟨fun ⟨hz,h1,_,_⟩=>⟨hz,h1⟩,
      fun ⟨hz,h1⟩=>⟨hz,h1,fun ⟨he,_⟩=>absurd he hwu,fun ⟨he,_⟩=>absurd (he▸hz) (fun h=>(sM h).2 (o r))⟩⟩
    rw [← dEq zi,zp,dEq Gᶜ];have zr:=dCN G Z zo;have zt:=ze w (fE hw);change dIn G Z w≤ s-2 at zt;omega
 obtain ⟨Q,hQ,hQl,hQalt⟩:=jBC_thresh zi X' Z l zl (by omega) (by omega) (by omega) zm u zk hdeg_u
 have zu:Q.length=2*k-2:=by omega
 have zv:u∈Q:=by
  let img:=(univ:Finset (Fin (k-1))).image fun j=>Q[2*j.val]
  have zw:img=X':=eSC
   (fun x hx=>by obtain ⟨j,_,rfl⟩:=mI.mp hx;exact (hQalt (2*j.val) (by omega)).1 (by omega))
   (by rw [cII];· simp [zj]
       · intro i j hij;ext;have:=cFV ((nI hQ.2.1) (a₁:=⟨2*i.val,by omega⟩) (a₂:=⟨2*j.val,by omega⟩) hij);dsimp at this;omega)
  obtain ⟨j,_,hj⟩:=mI.mp (zw.symm▸zk);rw [← hj];exact gM _
 obtain ⟨iu,hiu,hiu_eq⟩:=gOM zv
 have zx:iu%2=0:=by
  by_contra hc;exact (sM ((hQalt iu hiu).2 (by omega))).2 (o (fE (hiu_eq▸zk)))
 let Qr:=Q.drop (iu%Q.length)++Q.take (iu%Q.length);have zy:IC zi Qr:=iCR hQ iu
 have zz:Qr.length=2*k-2:=by dsimp [Qr];simp [lAp,lDr,lTk];omega
 have xa:Qr[0]=u:=by dsimp [Qr];rw [iCGR _ _ (by omega) (by omega),← hiu_eq];congr 1;exact nML hiu
 have xb:Qr[2*k-3]∈Z:=by
  dsimp [Qr];rw [iCGR _ _ (by omega) (by omega)]
  exact (hQalt _ (by rw [zu];exact nLt _ (show 0<2*k-2 by omega))).2 (by
   rw [zu];exact (lt_or_ge (iu+(2*k-3)) (2*k-2)).elim
    (fun h=>by rw [nML h];omega) (fun h=>by rw [nSM h,nML (by omega:iu+(2*k-3)-(2*k-2)<2*k-2)];omega))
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
  by_cases he:j%2=0<;>[exact (eM ((hQalt j hj).1 he)).1 rfl;exact (sM ((hQalt j hj).2 (by omega))).2 (o za)]
 let P:=Qr++[v];have hP:IP Gᶜ P:=iPN xe xf fun _=>by rw [gLE];simp [zz];exact xc
 have xg:P.length=2*p+1:=by simp [P,zz];omega
 have xh:P[0]=u:=by dsimp [P];rw [gAL (by omega)];exact xa
 have xi:P[2*p]=v:=by dsimp [P];rw [gAR (by omega)];simp [zz]
 have xj:∀ x∈P,x∈X∨x∈Z:=fun x hx=>by
  rcases mAp.mp hx with h1|h2
  · obtain ⟨j,hj,rfl⟩:=gOM ((iCMR iu x).mp h1)
    by_cases he:j%2=0<;>[exact Or.inl (fE ((hQalt j hj).1 he));exact Or.inr ((hQalt j hj).2 (by omega))]
  · rw [mLSg.mp h2];exact Or.inl za
 let ZP:=Qr.toFinset∩Z
 have xk:ZP.card=k-1:=by
  let img:=(univ:Finset (Fin (k-1))).image fun j=>Q[2*j.val+1]
  have zp:ZP=img:=by
   ext z;simp only [ZP,mIn,mTF,img,mI,mUv,true_and]
   rw [show z∈Qr↔ z∈Q from iCMR iu z]
   constructor
   · rintro ⟨hzQ,hzZ⟩;obtain ⟨j,hj,rfl⟩:=gOM hzQ
     by_cases he:j%2=0
     · exact absurd ((hQalt j hj).1 he) (fun h=>(sM hzZ).2 (o (fE h)))
     · exact ⟨⟨j / 2,by omega⟩,by dsimp;congr 1;omega⟩
   · rintro ⟨j,rfl⟩;exact ⟨gM _,(hQalt (2*j.val+1) (by omega)).2 (by omega)⟩
  rw [zp,cII];· simp
  · intro i j hij;ext;have:=cFV ((nI hQ.2.1) (a₁:=⟨2*i.val+1,by omega⟩) (a₂:=⟨2*j.val+1,by omega⟩) hij);dsimp at this;omega
 let xl:=Z\ZP
 have xm:xl.card=s-1+d:=by
  have h1:=cSd (iSR:ZP⊆Z);rw [zh,xk] at h1;exact h1.trans (by omega)
 let xn:=(zf\X)∪xl
 have xo:∀ x∈xn,x∉P:=fun x hx hp=>by
  rcases mU.mp hx with h1|h2
  · rcases xj x hp with hX|hZ<;>[exact (sM h1).2 hX;exact (sM hZ).2 (sM h1).1]
  · rcases mAp.mp hp with hQ'|hv'
    · exact (sM h2).2 (mIn.mpr ⟨tP hQ',(sM h2).1⟩)
    · exact (sM (sM h2).1).2 (o (mLSg.mp hv'▸za))
 let Su:=xn.filter (Gᶜ.Adj u);let Sv:=xn.filter (Gᶜ.Adj v)
 have xp:n≤ Su.card:=by
  have h1:=dDG Gᶜ Z ZP u;rw [xk] at h1;change dIn Gᶜ Z u-(k-1)≤ dIn Gᶜ xl u at h1
  have h2:dIn Gᶜ xl u≤ Su.card:=by have:=dMn Gᶜ (sbUR:xl⊆xn) u;rwa [show dIn Gᶜ xn u=Su.card from (dEq Gᶜ xn u).symm] at this
  have h3:=dCN G Z (fun h=>(sM h).2 (o r))
  change dIn G Z u≤ m-2 at zc;omega
 have xq:m≤ Sv.card:=by
  have h1:=dDG Gᶜ Z ZP v;rw [xk] at h1;change dIn Gᶜ Z v-(k-1)≤ dIn Gᶜ xl v at h1
  have h2:dIn Gᶜ xl v≤ Sv.card:=by have:=dMn Gᶜ (sbUR:xl⊆xn) v;rwa [show dIn Gᶜ xn v=Sv.card from (dEq Gᶜ xn v).symm] at this
  have h3:=dCN G Z (fun h=>(sM h).2 (o za))
  change dIn G Z v≤ m-1 at zd;omega
 have xr:(Su∪Sv).card≤ s-1:=by
  by_contra hc
  obtain ⟨L,M,hLs,hMs,hLc,hMc,hdj⟩:=dLv xp xq (by omega)
  exact f (bCp P hP xg L M (by omega) (by omega)
   (fun a ha=>xo a (fM (hLs ha)).1) (fun b hb=>xo b (fM (hMs hb)).1)
   hdj (fun a ha=>by rw [xh];exact (fM (hLs ha)).2) (fun b hb=>by rw [xi];exact (fM (hMs hb)).2))
 let Cu:=(zf\X).filter fun w=>Gᶜ.Adj u w∨Gᶜ.Adj v w
 let Zu:=xl.filter fun z=>Gᶜ.Adj u z∨Gᶜ.Adj v z
 have xs:Cu∪Zu=Su∪Sv:=by ext z;simp only [Cu,Zu,Su,Sv,xn,mU,mF];tauto
 have xt:Disjoint Cu Zu:=dL.mpr fun z h1 h2=>(sM (sM (fM h2).1).1).2 (sM (fM h1).1).1
 have xu:s-1+d-(Z.filter fun z=>G.Adj u z∧G.Adj v z).card≤ Zu.card:=by
  let xv:=Z.filter fun z=>G.Adj u z∧G.Adj v z
  have zw:Z.filter (fun z=>Gᶜ.Adj u z∨Gᶜ.Adj v z)⊆Zu∪ZP:=fun z hz=>by
   obtain ⟨hzZ,hbz⟩:=fM hz
   by_cases hzp:z∈ZP<;>[exact mUR _ hzp;exact mUL _ (mF.mpr ⟨mS.mpr ⟨hzZ,hzp⟩,hbz⟩)]
  have xw:Z.filter (fun z=>Gᶜ.Adj u z∨Gᶜ.Adj v z)∪xv=Z:=by
   ext z;simp only [xv,mU,mF,cpAd]
   constructor
   · rintro (⟨hz,_⟩|⟨hz,_⟩)<;>exact hz
   · intro hz
     by_cases h1:G.Adj u z
     · by_cases h2:G.Adj v z
       · exact Or.inr ⟨hz,h1,h2⟩
       · exact Or.inl ⟨hz,Or.inr ⟨fun he=>(sM hz).2 (he▸o za),h2⟩⟩
     · exact Or.inl ⟨hz,Or.inl ⟨fun he=>(sM hz).2 (he▸o r),h1⟩⟩
  have xx:Disjoint (Z.filter (fun z=>Gᶜ.Adj u z∨Gᶜ.Adj v z)) xv:=
   dL.mpr fun z h1 h2=>(fM h1).2.elim (fun hb=>hb.2 (fM h2).2.1) (fun hb=>hb.2 (fM h2).2.2)
  have xy:=cUD xx;rw [xw] at xy
  have xz:=(cLE zw).trans (cUL Zu ZP);rw [zh] at xy;rw [xk] at xz;dsimp [xv] at xy;omega
 rw [← xs,cUD xt] at xr;dsimp [Cu,zf,Z] at xr xu ⊢;omega

private lemma hK_ge_n1 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (hmn:m≤ n) (hp:2≤ p) (hs_ge:p+2≤ n+m)
  (hN:fCd V=2*n+2*m+2*p-1)
  (g:¬ oL n m p⊑G∧¬ oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (o:C.length=2*(p+1))
  (q:n+m-1≤ dIn G (univ\C.toFinset) (C[0])):
  n≤ p:=by
 set k:=p+1;set s:=n+m
 let u:=C.toFinset;let Z:=univ\u;let y:=u.filter fun v=>s-1≤ dIn G Z v
 have za:u.card=2*k:=by rw [tFC hC.2.1,o]
 have zb:∀ (i:ℕ) (hi:i<2*k),C[i]∈y→ dIn G Z (C[(i+2)%(2*k)]'(mLt o (by omega)))≤ m-2:=fun i hi hiH=>by
  let Cr:=C.drop (i%C.length)++C.take (i%C.length);have zc:IC G Cr:=iCR hC i
  have zd:Cr.length=2*k:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
  have ze:Cr.toFinset=u:=by ext x;simp only [u,mTF];exact iCMR i x
  have zf:Cr[0]=C[i]:=by dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];congr 1;rw [o];exact nML hi
  have zg:Cr[2]=C[(i+2)%(2*k)]'(mLt o (by omega)):=by dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];congr 1;simp [o]
  have:=hP2 hm hmn hp g.1 Cr zc zd (by rw [ze,zf];exact (fM hiH).2);rwa [ze,zg] at this
 have zh:∀ (i:ℕ) (hi:i<2*k),C[i]∈y→ C[(i+2)%(2*k)]'(mLt o (by omega))∉y:=fun i hi hiH h2=>by
  have:=zb i hi hiH;have:=(fM h2).2;omega
 have zi:∀ (r:ℕ) (hr:r<2),((univ:Finset (Fin k)).filter fun j=>C[2*j.val+r]∈y).card≤ k / 2:=fun r hr=>by
  let S:=(univ:Finset (Fin k)).filter fun j=>C[2*j.val+r]∈y
  let S':=S.image fun j:Fin k=>(⟨(j.val+1)%k,nLt _ (show 0< k by omega)⟩:Fin k)
  have zj:S'.card=S.card:=by
   rw [cII];intro a b hab;have hv:=cFV hab;dsimp at hv;ext
   by_cases h1:a.val+1=k <;> by_cases h2:b.val+1=k <;>
    (try omega) <;> (try rw [h1,nMS] at hv) <;> (try rw [h2,nMS] at hv) <;>
    (try rw [nML (by omega)] at hv) <;> (try rw [nML (by omega)] at hv) <;> omega
  have zk:Disjoint S S':=dL.mpr fun a ha hb=>by
   obtain ⟨j,hj,rfl⟩:=mI.mp hb
   have zl:2*((j.val+1)%k)+r=(2*j.val+r+2)%(2*k):=by
    by_cases h1:j.val+1=k
    · rw [h1,nMS,show 2*j.val+r+2=r+2*k by omega,nAR,nML (by omega)];omega
    · rw [nML (by omega),nML (by omega)];omega
   exact zh (2*j.val+r) (by omega) (fM hj).2 (by simpa only [zl] using (fM ha).2)
  have zm:=cLU (S∪S');rw [cUD zk,zj,cFin] at zm;change S.card≤ k / 2;omega
 let Se:=(univ:Finset (Fin k)).filter fun j=>C[2*j.val]∈y
 let So:=(univ:Finset (Fin k)).filter fun j=>C[2*j.val+1]∈y
 have zn:y.card=Se.card+So.card:=by
  let Ie:=Se.image fun j=>C[2*j.val];let Io:=So.image fun j=>C[2*j.val+1]
  have zk:Disjoint Ie Io:=dL.mpr fun x hx hy=>by
   obtain ⟨a,_,rfl⟩:=mI.mp hx;obtain ⟨b,_,he⟩:=mI.mp hy
   have:=cFV ((nI hC.2.1) (a₁:=⟨2*b.val+1,by omega⟩) (a₂:=⟨2*a.val,by omega⟩) he);dsimp at this;omega
  have hu:Ie∪Io=y:=by
   ext x;simp only [Ie,Io,Se,So,mU,mI,mF,mUv,true_and]
   exact ⟨by rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)<;>exact hj,fun hx=>by
    obtain ⟨i,hi,rfl⟩:=gOM (mTF.mp (fM hx).1)
    by_cases he:i%2=0
    · exact Or.inl ⟨⟨i / 2,by omega⟩,by simpa [show 2*(i / 2)=i by omega] using hx,by dsimp;congr 1;omega⟩
    · exact Or.inr ⟨⟨i / 2,by omega⟩,by simpa [show 2*(i / 2)+1=i by omega] using hx,by dsimp;congr 1;omega⟩⟩
  have zo:Ie.card=Se.card:=by
   rw [cII];intro a b hab;ext;have:=cFV ((nI hC.2.1) (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨2*b.val,by omega⟩) hab);dsimp at this;omega
  have zp:Io.card=So.card:=by
   rw [cII];intro a b hab;ext;have:=cFV ((nI hC.2.1) (a₁:=⟨2*a.val+1,by omega⟩) (a₂:=⟨2*b.val+1,by omega⟩) hab);dsimp at this;omega
  rw [← hu,cUD zk,zo,zp]
 have hy_le:y.card≤ k:=by
  have h0:=zi 0 (by omega);have h1:=zi 1 (by omega)
  change ((univ:Finset (Fin k)).filter fun j=>C[2*j.val+0]∈y).card≤ k / 2 at h0
  change So.card≤ k / 2 at h1
  have hSe:Se.card≤ k / 2:=by simpa only [aZr] using h0
  omega
 have h2le:dIn G Z (C[2])≤ m-2:=hP2 hm hmn hp g.1 C hC o q
 have h2rle:dIn G Z (C[2*k-2])≤ m-2:=hP2R hm hmn hp g.1 C hC o q
 let U:=u\y
 have hUcard:k≤ U.card:=by have:=cSd (fSb _ u:y⊆u);change U.card=u.card-y.card at this;omega
 have h2U:C[2]∈U:=mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;change s-1≤ dIn G Z (C[2]) at this;omega⟩
 have h2rU:C[2*k-2]∈U:=mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;change s-1≤ dIn G Z (C[2*k-2]) at this;omega⟩
 have hne:C[2]≠C[2*k-2]:=fun h=>by
  have:=cFV ((nI hC.2.1) (a₁:=⟨2,by omega⟩) (a₂:=⟨2*k-2,by omega⟩) h);dsimp at this;omega
 obtain ⟨X0,hX0s,hX0c⟩:=exS (show k-2≤ ((U.erase (C[2])).erase (C[2*k-2])).card by
  rw [cEr (mE.mpr ⟨hne.symm,h2rU⟩),cEr h2U];omega)
 let X:=insert (C[2]) (insert (C[2*k-2]) X0)
 have hXc:X.card=k:=by
  rw [cIn (fun h=>(mIs.mp h).elim hne (fun h'=>(eM (fE (hX0s h'))).1 rfl)),cIn (fun h=>(eM (hX0s h)).1 rfl),hX0c];omega
 have hXs:X⊆U:=iSb h2U (iSb h2rU (hX0s.trans ((eSb _ _).trans (eSb _ _))))
 have hpb:=hPB_H3 hm hmn hp hs_ge hN g.2 C hC o (hXs.trans sdSb) hXc (mIS _ _) (mIO (mIS _ _)) hne
  h2le (by dsimp [Z,u] at h2rle ⊢;omega) (fun w hw=>by by_contra hc;exact (sM (hXs hw)).2 (mF.mpr ⟨(sM (hXs hw)).1,by dsimp [Z,u];omega⟩))
 have hRle:(Z.filter fun z=>G.Adj (C[2]) z∧G.Adj (C[2*k-2]) z).card≤ m-2:=by
  have hsub:(Z.filter fun z=>G.Adj (C[2]) z∧G.Adj (C[2*k-2]) z)⊆Z.filter (G.Adj (C[2])):=
   fun z hz=>mF.mpr ⟨(fM hz).1,(fM hz).2.1⟩
  have:=cLE hsub;rw [dEq] at this;omega
 dsimp [Z,u] at h2le hRle hpb;omega

private lemma hHL_H3 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (e:m≤ n) (hp:2≤ p) (hs_ge:p+2≤ n+m)
  (hN:fCd V=2*n+2*m+2*p-1)
  (g:¬ oL n m p⊑G∧¬ oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (o:C.length=2*(p+1))
  (q:n+m-1≤ dIn G (univ\C.toFinset) (C[0])):
  (C.toFinset.filter fun v=>n+m-1≤ dIn G (univ\C.toFinset) v).card≤ p:=by
 set k:=p+1;set s:=n+m
 let u:=C.toFinset;let Z:=univ\u;let y:=u.filter fun v=>s-1≤ dIn G Z v
 have za:u.card=2*k:=by rw [tFC hC.2.1,o]
 have zb:∀ (i:ℕ) (hi:i<2*k),C[i]∈y→ dIn G Z (C[(i+2)%(2*k)]'(mLt o (by omega)))≤ m-2:=fun i hi hiH=>by
  let Cr:=C.drop (i%C.length)++C.take (i%C.length);have zc:IC G Cr:=iCR hC i
  have zd:Cr.length=2*k:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
  have ze:Cr.toFinset=u:=by ext x;simp only [u,mTF];exact iCMR i x
  have zf:Cr[0]=C[i]:=by dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];congr 1;rw [o];exact nML hi
  have zg:Cr[2]=C[(i+2)%(2*k)]'(mLt o (by omega)):=by dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];congr 1;simp [o]
  have:=hP2 hm e hp g.1 Cr zc zd (by rw [ze,zf];exact (fM hiH).2);rwa [ze,zg] at this
 have zh:∀ (i:ℕ) (hi:i<2*k),C[i]∈y→ C[(i+2)%(2*k)]'(mLt o (by omega))∉y:=fun i hi hiH h2=>by
  have:=zb i hi hiH;have:=(fM h2).2;omega
 have zi:∀ (r:ℕ) (hr:r<2),((univ:Finset (Fin k)).filter fun j=>C[2*j.val+r]∈y).card≤ k / 2:=fun r hr=>by
  let S:=(univ:Finset (Fin k)).filter fun j=>C[2*j.val+r]∈y
  let S':=S.image fun j:Fin k=>(⟨(j.val+1)%k,nLt _ (show 0< k by omega)⟩:Fin k)
  have zj:S'.card=S.card:=by
   rw [cII];intro a b hab;have hv:=cFV hab;dsimp at hv;ext
   by_cases h1:a.val+1=k <;> by_cases h2:b.val+1=k <;>
    (try omega) <;> (try rw [h1,nMS] at hv) <;> (try rw [h2,nMS] at hv) <;>
    (try rw [nML (by omega)] at hv) <;> (try rw [nML (by omega)] at hv) <;> omega
  have zk:Disjoint S S':=dL.mpr fun a ha hb=>by
   obtain ⟨j,hj,rfl⟩:=mI.mp hb
   have zl:2*((j.val+1)%k)+r=(2*j.val+r+2)%(2*k):=by
    by_cases h1:j.val+1=k
    · rw [h1,nMS,show 2*j.val+r+2=r+2*k by omega,nAR,nML (by omega)];omega
    · rw [nML (by omega),nML (by omega)];omega
   exact zh (2*j.val+r) (by omega) (fM hj).2 (by simpa only [zl] using (fM ha).2)
  have zm:=cLU (S∪S');rw [cUD zk,zj,cFin] at zm;change S.card≤ k / 2;omega
 let Se:=(univ:Finset (Fin k)).filter fun j=>C[2*j.val]∈y
 let So:=(univ:Finset (Fin k)).filter fun j=>C[2*j.val+1]∈y
 have zn:y.card=Se.card+So.card:=by
  let Ie:=Se.image fun j=>C[2*j.val];let Io:=So.image fun j=>C[2*j.val+1]
  have zk:Disjoint Ie Io:=dL.mpr fun x hx hy=>by
   obtain ⟨a,_,rfl⟩:=mI.mp hx;obtain ⟨b,_,he⟩:=mI.mp hy
   have:=cFV ((nI hC.2.1) (a₁:=⟨2*b.val+1,by omega⟩) (a₂:=⟨2*a.val,by omega⟩) he);dsimp at this;omega
  have hu:Ie∪Io=y:=by
   ext x;simp only [Ie,Io,Se,So,mU,mI,mF,mUv,true_and]
   exact ⟨by rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)<;>exact hj,fun hx=>by
    obtain ⟨i,hi,rfl⟩:=gOM (mTF.mp (fM hx).1)
    by_cases he:i%2=0
    · exact Or.inl ⟨⟨i / 2,by omega⟩,by simpa [show 2*(i / 2)=i by omega] using hx,by dsimp;congr 1;omega⟩
    · exact Or.inr ⟨⟨i / 2,by omega⟩,by simpa [show 2*(i / 2)+1=i by omega] using hx,by dsimp;congr 1;omega⟩⟩
  have zo:Ie.card=Se.card:=by
   rw [cII];intro a b hab;ext;have:=cFV ((nI hC.2.1) (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨2*b.val,by omega⟩) hab);dsimp at this;omega
  have zp:Io.card=So.card:=by
   rw [cII];intro a b hab;ext;have:=cFV ((nI hC.2.1) (a₁:=⟨2*a.val+1,by omega⟩) (a₂:=⟨2*b.val+1,by omega⟩) hab);dsimp at this;omega
  rw [← hu,cUD zk,zo,zp]
 have zq:Se.card≤ k / 2:=by simpa only [aZr] using zi 0 (by omega)
 have zr:So.card≤ k / 2:=zi 1 (by omega)
 by_contra hc;change ¬ y.card≤ p at hc
 have zs:y.card=k:=by omega
 have zt:Se.card=k / 2:=by omega
 have zu:So.card=k / 2:=by omega
 have zv:k%2=0:=by omega
 have zw:∀ (S:Finset (Fin k)),S.card=k / 2→
   (∀ j:Fin k,j∈S→ (⟨(j.val+1)%k,nLt _ (show 0< k by omega)⟩:Fin k)∉S)→
   (∀ j:Fin k,j∈S↔ j.val%2=0)∨(∀ j:Fin k,j∈S↔ j.val%2=1):=by
  intro S hSc hnoS
  let S':=S.image fun j:Fin k=>(⟨(j.val+1)%k,nLt _ (show 0< k by omega)⟩:Fin k)
  have zx:S'.card=k / 2:=by
   rw [cII];· exact hSc
   · intro a b hab;have hv:=cFV hab;dsimp at hv;ext
     by_cases h1:a.val+1=k <;> by_cases h2:b.val+1=k <;>
      (try omega) <;> (try rw [h1,nMS] at hv) <;> (try rw [h2,nMS] at hv) <;>
      (try rw [nML (by omega)] at hv) <;> (try rw [nML (by omega)] at hv) <;> omega
  have zk:Disjoint S S':=dL.mpr fun a ha hb=>by obtain ⟨b,hbS,rfl⟩:=mI.mp hb;exact hnoS b hbS ha
  have hu:S∪S'=univ:=eq_univ_of_card _ (by rw [cUD zk,hSc,zx,cFin];omega)
  have zy:∀ (j:ℕ) (hj:j+1< k),(⟨j+1,hj⟩:Fin k)∈S↔ (⟨j,by omega⟩:Fin k)∉S:=fun j hj=>
   ⟨fun h1 h0=>hnoS ⟨j,by omega⟩ h0 (by simpa [nML hj] using h1),fun h0=>by
    have zz:(⟨j+1,hj⟩:Fin k)∈S∪S':=hu.symm▸mUv _;by_contra h1
    obtain ⟨b,hbS,hb_eq⟩:=mI.mp ((mU.mp zz).resolve_left h1);have hv:=cFV hb_eq;dsimp at hv
    by_cases hb1:b.val+1=k
    · rw [hb1,nMS] at hv;omega
    · rw [nML (by omega)] at hv;exact h0 ((show (⟨j,by omega⟩:Fin k)=b by ext;dsimp;omega)▸hbS)⟩
  have xb:∀ (j:ℕ) (hj:j< k),((⟨j,hj⟩:Fin k)∈S↔ ((⟨0,by omega⟩:Fin k)∈S↔ j%2=0)):=by
   intro j;induction j with
   | zero=>intro hj;simp
   | succ t ih=>
    intro hj;rw [zy t hj,ih (by omega)]
    by_cases h0:(⟨0,by omega⟩:Fin k)∈S <;> rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;> simp [ht,Nat.add_mod]
  by_cases h0:(⟨0,by omega⟩:Fin k)∈S
  · exact Or.inl fun j=>by have h1:=xb j.val j.isLt;rw [Fin.eta] at h1;exact ⟨fun hj=>(h1.mp hj).mp h0,fun hj=>h1.mpr ⟨fun _=>hj,fun _=>h0⟩⟩
  · exact Or.inr fun j=>by
     have h1:=xb j.val j.isLt;rw [Fin.eta] at h1
     exact ⟨fun hj=>by by_contra h2;exact h0 ((h1.mp hj).mpr (by omega)),fun h2=>h1.mpr ⟨fun hh=>absurd hh h0,fun _=>by omega⟩⟩
 have xc:∀ j:Fin k,j∈Se↔ j.val%2=0:=by
  rcases zw Se zt (fun j hj h1=>by
   have zl:2*((j.val+1)%k)=(2*j.val+2)%(2*k):=by
    by_cases h':j.val+1=k
    · rw [h',nMS,show 2*j.val+2=2*k by omega,nMS]
    · rw [nML (by omega),nML (by omega)];omega
   exact zh (2*j.val) (by omega) (fM hj).2 (by simpa only [zl] using (fM h1).2)) with h|h
  · exact h
  · exfalso;have xd:(⟨0,by omega⟩:Fin k)∈Se:=mF.mpr ⟨mUv _,mF.mpr ⟨tP (gM _),q⟩⟩;have:=(h ⟨0,by omega⟩).mp xd;dsimp at this;omega
 have xe:=zw So zu (fun j hj h1=>by
  have zl:2*((j.val+1)%k)+1=(2*j.val+1+2)%(2*k):=by
   by_cases h':j.val+1=k
   · rw [h',nMS,show 2*j.val+1+2=1+2*k by omega,nAR,nML (by omega)]
   · rw [nML (by omega),nML (by omega)];omega
  exact zh (2*j.val+1) (by omega) (fM hj).2 (by simpa only [zl] using (fM h1).2))
 have xf:C[0]∈y:=mF.mpr ⟨tP (gM _),q⟩
 have xg:C[4]∈y:=(fM ((xc ⟨2,by omega⟩).mpr (by norm_num))).2
 have xh:dIn G Z (C[2])≤ m-2:=by
  have:=zb 0 (by omega) xf;rwa [show C[(0+2)%(2*k)]'(mLt o (by omega))=C[2] by congr 1;exact nML (by omega)] at this
 have xi:dIn G Z (C[6%(2*k)]'(mLt o (by omega)))≤ m-1:=by
  have:=zb 4 (by omega) xg;rw [show (4+2)=6 by norm_num] at this;omega
 have xj:C[2]≠C[6%(2*k)]'(mLt o (by omega)):=fun h=>by
  have:=cFV ((nI hC.2.1) (a₁:=⟨2,by omega⟩) (a₂:=⟨6%(2*k),mLt o (by omega)⟩) h);dsimp at this;rw [nML (by omega)] at this;omega
 have xk:Disjoint (Z.filter (G.Adj (C[2]))) (Z.filter (G.Adj (C[6%(2*k)]'(mLt o (by omega))))):=by
  have xl:m≤ dIn G Z (C[4]):=by have:=(fM xg).2;omega
  have xm:=h1_switch2 hm e hp g.1 C hC o q (d:=4) (by omega) (by omega) xl
  have xn:C[4+2]=C[6%(2*k)]'(mLt o (by omega)):=by congr 1;exact (nML (by omega)).symm
  change Disjoint ((univ\C.toFinset).filter (G.Adj (C[2]))) ((univ\C.toFinset).filter (G.Adj (C[6%(2*k)]'(mLt o (by omega)))))
  rwa [xn] at xm
 let X:=u\y
 have xo:X.card=k:=by have h1:=cSd (fSb _ u:y⊆u);rw [za,zs] at h1;exact h1.trans (by omega)
 have xp:C[2]∈X:=mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;omega⟩
 have xq:C[6%(2*k)]'(mLt o (by omega))∈X:=mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;omega⟩
 have xr:=hPB_H3 hm e hp hs_ge hN g.2 C hC o sdSb xo xp xq xj xh xi
  (fun w hw=>by by_contra hc;exact (sM hw).2 (mF.mpr ⟨(sM hw).1,by dsimp [Z,u];omega⟩))
 have xs:(Z.filter fun z=>G.Adj (C[2]) z∧G.Adj (C[6%(2*k)]'(mLt o (by omega))) z).card=0:=by
  rw [cEZ];ext z;simp only [mF,nMEm,iff_false];rintro ⟨hzZ,h1,h2⟩;exact dL.mp xk (mF.mpr ⟨hzZ,h1⟩) (mF.mpr ⟨hzZ,h2⟩)
 have xt:u\X=y:=by ext z;simp only [X,mS];exact ⟨by rintro ⟨hz,hn⟩;by_contra h;exact hn ⟨hz,h⟩,fun hz=>⟨(fM hz).1,fun h=>h.2 hz⟩⟩
 dsimp only [u,Z] at xs xt;rw [xs,xt] at xr;rcases xe with h1|h2
 · have xu:C[5]∈y:=(fM ((h1 ⟨2,by omega⟩).mpr (by norm_num))).2
   have xv:Gᶜ.Adj (C[2]) (C[5]):=by
    have:=hS1 hm e hp g.1 C hC o q (d:=4) (by omega) (by omega) (by have:=(fM xg).2;dsimp [Z,u] at this;omega)
    rwa [show C[(4+1)%(2*k)]'(mLt o (by omega))=C[5] by congr 1;exact nML (by omega)] at this
   have:1≤ (y.filter fun w=>Gᶜ.Adj (C[2]) w∨Gᶜ.Adj (C[6%(2*k)]'(mLt o (by omega))) w).card:=cPs.mpr ⟨C[5],mF.mpr ⟨xu,Or.inl xv⟩⟩
   omega
 · have xw:C[3]∈y:=(fM ((h2 ⟨1,by omega⟩).mpr (by norm_num))).2
   have xv:Gᶜ.Adj (C[2]) (C[4]):=by
    have:=hS1 hm e hp g.1 C hC o q (d:=3) (by omega) (by omega) (by have:=(fM xw).2;dsimp [Z,u] at this;omega)
    rwa [show C[(3+1)%(2*k)]'(mLt o (by omega))=C[4] by congr 1;exact nML (by omega)] at this
   have:1≤ (y.filter fun w=>Gᶜ.Adj (C[2]) w∨Gᶜ.Adj (C[6%(2*k)]'(mLt o (by omega))) w).card:=cPs.mpr ⟨C[4],mF.mpr ⟨xg,Or.inl xv⟩⟩
   omega

private lemma hSF_H3 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (e:m≤ n) (hp:2≤ p) (hs_ge:p+2≤ n+m)
  (hN:fCd V=2*n+2*m+2*p-1)
  (g:¬ oL n m p⊑G∧¬ oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (i:C.length=2*(p+1))
  (j:n+m-1≤ dIn G (univ\C.toFinset) (C[0]))
  {d:ℕ} (hd1:3≤ d) (hd2:d≤ 2*(p+1)-3)
  (o:m≤ dIn G (univ\C.toFinset) (C[d])):
  m≤ dIn G (univ\C.toFinset) (C[d+2]):=by
 set k:=p+1;set s:=n+m
 let q:=C.toFinset;let Z:=univ\q;let r:=q.filter fun v=>s-1≤ dIn G Z v
 have u:q.card=2*k:=by rw [tFC hC.2.1,i]
 have x:r.card≤ k-1:=hHL_H3 hm e hp hs_ge hN g C hC i j
 have y:dIn G Z (C[2])≤ m-2:=hP2 hm e hp g.1 C hC i j
 by_contra hlt;change ¬ m≤ dIn G Z (C[d+2]) at hlt
 have zb:dIn G Z (C[d+2])≤ m-1:=by omega
 have zc:=hS1 hm e hp g.1 C hC i j hd1 (by omega) o
 rw [show C[(d+1)%(2*k)]'(mLt i (by omega))=C[d+1] by congr 1;exact nML (by omega)] at zc
 have zd:=h1_switch2 hm e hp g.1 C hC i j hd1 hd2 o
 have ze:C[2]≠C[d+2]:=fun h=>by
  have:=cFV ((nI hC.2.1) (a₁:=⟨2,by omega⟩) (a₂:=⟨d+2,by omega⟩) h);dsimp at this;omega
 let U:=(q\r).erase (C[d+1])
 have zf:k≤ U.card:=by
  have h1:(q\r).card=q.card-r.card:=cSd (fSb _ q)
  have h2:(q\r).card-1≤ U.card:=(em (C[d+1]∈q\r)).elim (fun h=>by dsimp [U];rw [cEr h]) (fun h=>by dsimp [U];rw [eENM h];omega)
  change r.card≤ p at x;omega
 have zg:C[2]∈U:=mE.mpr ⟨fun h=>by have:=cFV ((nI hC.2.1) (a₁:=⟨2,by omega⟩) (a₂:=⟨d+1,by omega⟩) h);dsimp at this;omega,
  mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;omega⟩⟩
 have zh:C[d+2]∈U:=mE.mpr ⟨fun h=>by have:=cFV ((nI hC.2.1) (a₁:=⟨d+2,by omega⟩) (a₂:=⟨d+1,by omega⟩) h);dsimp at this;omega,
  mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;omega⟩⟩
 obtain ⟨X0,hX0s,hX0c⟩:=exS (show k-2≤ ((U.erase (C[2])).erase (C[d+2])).card by
  rw [cEr (mE.mpr ⟨ze.symm,zh⟩),cEr zg];omega)
 let X:=insert (C[2]) (insert (C[d+2]) X0)
 have zi:X.card=k:=by
  rw [cIn (fun h=>(mIs.mp h).elim ze (fun h'=>(eM (fE (hX0s h'))).1 rfl)),cIn (fun h=>(eM (hX0s h)).1 rfl),hX0c];omega
 have zj:X⊆U:=iSb zg (iSb zh (hX0s.trans ((eSb _ _).trans (eSb _ _))))
 have zk:=hPB_H3 hm e hp hs_ge hN g.2 C hC i (zj.trans ((eSb _ _).trans sdSb)) zi (mIS _ _) (mIO (mIS _ _)) ze y zb
  (fun w hw=>by by_contra hc;exact (sM (fE (zj hw))).2 (mF.mpr ⟨(sM (fE (zj hw))).1,by dsimp [Z,q];omega⟩))
 have zl:C[d+1]∈q\X:=mS.mpr ⟨tP (gM _),fun h=>(eM (zj h)).1 rfl⟩
 have zm:(Z.filter fun z=>G.Adj (C[2]) z∧G.Adj (C[d+2]) z).card=0:=by
  rw [cEZ];ext z;simp only [mF,nMEm,iff_false];rintro ⟨hzZ,h1,h2⟩;exact dL.mp zd (mF.mpr ⟨hzZ,h1⟩) (mF.mpr ⟨hzZ,h2⟩)
 have zn:1≤ ((q\X).filter fun w=>Gᶜ.Adj (C[2]) w∨Gᶜ.Adj (C[d+2]) w).card:=cPs.mpr ⟨C[d+1],mF.mpr ⟨zl,Or.inl zc⟩⟩
 dsimp [q,Z] at zm zn;omega

set_option maxHeartbeats 400000 in
private lemma hLA_H3 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (e:m≤ n) (hp:2≤ p) (hs_ge:p+2≤ n+m)
  (hN:fCd V=2*n+2*m+2*p-1)
  (g:¬ oL n m p⊑G∧¬ oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (o:C.length=2*(p+1))
  (q:n+m-1≤ dIn G (univ\C.toFinset) (C[0])):
  ∀ (d:ℕ), 2≤ d → ∀ (hd2:d≤ 2*(p+1)-2),
   dIn G (univ\C.toFinset) (C[d])≤ m-1:=by
 set k:=p+1;set s:=n+m
 let r:=C.toFinset;let Z:=univ\r;let u:=r.filter fun v=>s-1≤ dIn G Z v
 have y:r.card=2*k:=by rw [tFC hC.2.1,o]
 have za:dIn G Z (C[2])≤ m-2:=hP2 hm e hp g.1 C hC o q
 have zb:dIn G Z (C[2*k-2])≤ m-2:=hP2R hm e hp g.1 C hC o q
 have zc:∀ (d:ℕ) (hd1:3≤ d) (hd2:d≤ 2*k-3),m≤ dIn G Z (C[d])→ m≤ dIn G Z (C[d+2]):=
  fun d hd1 hd2 zk=>hSF_H3 hm e hp hs_ge hN g C hC o q hd1 hd2 zk
 have zd:∀ (d:ℕ) (hd1:3≤ d) (hd2:d≤ 2*k-3),m≤ dIn G Z (C[d])→ m≤ dIn G Z (C[d-2]):=fun d hd1 hd2 zk=>by
  obtain ⟨Cr,zy,zx,hCr_s0,hCr_el⟩:=hRC (by omega) C hC o
  have zf:Cr[0]=C[0]:=by rw [hCr_el 0 (by omega)];congr 1;simp
  have zg:Cr[2*k-d]=C[d]:=by rw [hCr_el (2*k-d) (by omega)];congr 1;rw [show 2*k-(2*k-d)=d by omega,nML (by omega)]
  have zh:Cr[2*k-d+2]=C[d-2]:=by rw [hCr_el (2*k-d+2) (by omega)];congr 1;rw [show 2*k-(2*k-d+2)=d-2 by omega,nML (by omega)]
  have:=hSF_H3 hm e hp hs_ge hN g Cr zx zy (by rw [hCr_s0,zf];exact q) (d:=2*k-d) (by omega) (by omega) (by rw [hCr_s0,zg];exact zk)
  rwa [hCr_s0,zh] at this
 have zi:∀ (t d:ℕ) (hd1:3≤ d) (hle:d+2*t≤ 2*k-1),m≤ dIn G Z (C[d])→ m≤ dIn G Z (C[d+2*t]):=by
  intro t;induction t with
  | zero=>intro d _ _ h;simpa using h
  | succ t ih=>intro d hd1 hle h;simpa [show d+2*t+2=d+2*(t+1) by omega] using zc (d+2*t) (by omega) (by omega) (ih d hd1 (by omega) h)
 have zj:∀ (t d:ℕ) (hle:1+2*t≤ d) (hd2:d≤ 2*k-3),m≤ dIn G Z (C[d])→ m≤ dIn G Z (C[d-2*t]):=by
  intro t;induction t with
  | zero=>intro d _ _ h;simpa using h
  | succ t ih=>intro d hle hd2 h;simpa [show d-2*t-2=d-2*(t+1) by omega] using zd (d-2*t) (by omega) (by omega) (ih d (by omega) hd2 h)
 intro d hd1 hd2;by_contra hc
 have zk:m≤ dIn G Z (C[d]):=by change ¬ dIn G Z (C[d])≤ m-1 at hc;omega
 by_cases hev:d%2=0
 · by_cases h2:d=2
   · subst h2;omega
   · have zl:=zi ((2*k-2-d) / 2) d (by omega) (by omega) zk
     rw [show C[d+2*((2*k-2-d) / 2)]=C[2*k-2] by congr 1;omega] at zl;omega
 · have zm:∀ (j:ℕ) (hj:j< k),m≤ dIn G Z (C[2*j+1]):=fun j hj=>by
    by_cases hle:d≤ 2*j+1
    · have:=zi ((2*j+1-d) / 2) d (by omega) (by omega) zk;rwa [show C[d+2*((2*j+1-d) / 2)]=C[2*j+1] by congr 1;omega] at this
    · have:=zj ((d-(2*j+1)) / 2) d (by omega) (by omega) zk;rwa [show C[d-2*((d-(2*j+1)) / 2)]=C[2*j+1] by congr 1;omega] at this
   let E:=((univ:Finset (Fin k)).erase ⟨1,by omega⟩).image fun j=>C[2*j.val]
   have zn:E.card=k-1:=by
    rw [cII];· rw [cEr (mUv _),cUv,cFin]
    · intro a b hab;ext;have:=cFV ((nI hC.2.1) (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨2*b.val,by omega⟩) hab);dsimp at this;omega
   have zo:E⊆r:=fun x hx=>by obtain ⟨j,_,rfl⟩:=mI.mp hx;exact tP (gM _)
   have zp:∀ x∈E,Gᶜ.Adj (C[2]) x:=fun x hx=>by
    obtain ⟨j,hj,rfl⟩:=mI.mp hx
    have zq:j.val≠1:=fun he=>(eM hj).1 (by ext;exact he)
    by_cases h0:j.val=0
    · have zr:=hS1 hm e hp g.1 C hC o q (d:=2*k-1) (by omega) (by omega) (by simpa [show 2*(k-1)+1=2*k-1 by omega] using zm (k-1) (by omega))
      rwa [show C[(2*k-1+1)%(2*(p+1))]'(mLt o (by omega))=C[2*j.val] by congr 1;rw [h0,show 2*k-1+1=2*(p+1) by omega,nMS]] at zr
    · have zr:=hS1 hm e hp g.1 C hC o q (d:=2*j.val-1) (by omega) (by omega) (by simpa [show 2*(j.val-1)+1=2*j.val-1 by omega] using zm (j.val-1) (by omega))
      rwa [show C[(2*j.val-1+1)%(2*(p+1))]'(mLt o (by omega))=C[2*j.val] by congr 1;rw [show 2*j.val-1+1=2*j.val by omega,nML (by omega)]] at zr
   have zs:C[2]∉E:=fun h=>by
    obtain ⟨j,hj,he⟩:=mI.mp h;have:=cFV ((nI hC.2.1) (a₁:=⟨2*j.val,by omega⟩) (a₂:=⟨2,by omega⟩) he)
    dsimp at this;exact (eM hj).1 (by ext;dsimp;omega)
   have zt:C[2*k-2]∈E:=mI.mpr ⟨⟨k-1,by omega⟩,mE.mpr ⟨fun he=>by have:=cFV he;dsimp at this;omega,mUv _⟩,by dsimp;congr 1⟩
   have zu:(u\E).card≤ k / 2:=by
    have zv:∀ x∈u\E,∃ j:Fin k,x=C[2*j.val+1]∨x=C[2]:=fun x hx=>by
     obtain ⟨i,hi,rfl⟩:=gOM (mTF.mp (fM (sM hx).1).1)
     by_cases he:i%2=0
     · by_cases xu:i=2
       · exact ⟨⟨0,by omega⟩,Or.inr (by congr 1)⟩
       · exfalso;exact (sM hx).2 (mI.mpr ⟨⟨i / 2,by omega⟩,mE.mpr ⟨fun hh=>xu (by have:=cFV hh;dsimp at this;omega),mUv _⟩,by dsimp;congr 1;omega⟩)
     · exact ⟨⟨i / 2,by omega⟩,Or.inl (by dsimp;congr 1;omega)⟩
    let S:=(univ:Finset (Fin k)).filter fun j=>C[2*j.val+1]∈u
    have zw:∀ (i:ℕ) (hi:i<2*k),C[i]∈u→ C[(i+2)%(2*k)]'(mLt o (by omega))∉u:=fun i hi hiH xu=>by
     let Cr:=C.drop (i%C.length)++C.take (i%C.length);have zx:IC G Cr:=iCR hC i
     have zy:Cr.length=2*k:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
     have ze:Cr.toFinset=r:=by ext x;simp only [r,mTF];exact iCMR i x
     have zf:Cr[0]=C[i]:=by dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];congr 1;rw [o];exact nML hi
     have zz:Cr[2]=C[(i+2)%(2*k)]'(mLt o (by omega)):=by dsimp [Cr];rw [iCGR _ _ (by omega) (by omega)];congr 1;simp [o]
     have xa:=hP2 hm e hp g.1 Cr zx zy (by rw [ze,zf];exact (fM hiH).2);rw [ze,zz] at xa;have xb:=(fM xu).2;dsimp [Z] at xb;omega
    let S':=S.image fun j:Fin k=>(⟨(j.val+1)%k,nLt _ (show 0< k by omega)⟩:Fin k)
    have xc:S'.card=S.card:=by
     rw [cII];intro a b hab;have hv:=cFV hab;dsimp at hv;ext
     by_cases h1:a.val+1=k <;> by_cases xu:b.val+1=k <;>
      (try omega) <;> (try rw [h1,nMS] at hv) <;> (try rw [xu,nMS] at hv) <;>
      (try rw [nML (by omega)] at hv) <;> (try rw [nML (by omega)] at hv) <;> omega
    have xd:Disjoint S S':=dL.mpr fun a ha hb=>by
     obtain ⟨j,hj,rfl⟩:=mI.mp hb
     have xe:2*((j.val+1)%k)+1=(2*j.val+1+2)%(2*k):=by
      by_cases h1:j.val+1=k
      · rw [h1,nMS,show 2*j.val+1+2=1+2*k by omega,nAR,nML (by omega)]
      · rw [nML (by omega),nML (by omega)];omega
     exact zw (2*j.val+1) (by omega) (fM hj).2 (by simpa only [xe] using (fM ha).2)
    have xf:S.card≤ k / 2:=by have:=cLU (S∪S');rw [cUD xd,xc,cFin] at this;omega
    have xg:u\E⊆S.image fun j=>C[2*j.val+1]:=fun x hx=>by
     obtain ⟨j,hj1|rfl⟩:=zv x hx
     · exact mI.mpr ⟨j,mF.mpr ⟨mUv _,hj1▸(sM hx).1⟩,hj1.symm⟩
     · exfalso;have:=(fM (sM hx).1).2;omega
    exact (cLE xg).trans (cIL.trans xf)
   let U:=r\u
   have xh:C[2]∈U:=mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;omega⟩
   have xi:C[2*k-2]∈U:=mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;omega⟩
   have xj:C[2]≠C[2*k-2]:=fun h=>by have:=cFV ((nI hC.2.1) (a₁:=⟨2,by omega⟩) (a₂:=⟨2*k-2,by omega⟩) h);dsimp at this;omega
   have hnp:n≤ p:=hK_ge_n1 hm e hp hs_ge hN g C hC o q
   have xk:∃ F':Finset V,F'⊆(E\u).erase (C[2*k-2])∧k-n≤ (E∩u).card+F'.card∧k≤ (U\F').card:=by
    by_cases hbig:k-n≤ (E∩u).card
    · refine ⟨∅,emSb _,by simpa using hbig,?_⟩
      rw [Finset.sdiff_empty];have hsd:=cSd (fSb _ r:u⊆r);change U.card=r.card-u.card at hsd
      have xl:u.card≤ p:=hHL_H3 hm e hp hs_ge hN g C hC o q;change u.card≤ p at xl;omega
    · have xm:k-n-(E∩u).card≤ ((E\u).erase (C[2*k-2])).card:=by
       have h1:=cSd (iSL:E∩u⊆E);rw [show E\(E∩u)=E\u by ext z;simp only [mS,mIn];tauto] at h1
       rw [cEr (mS.mpr ⟨zt,(sM xi).2⟩)];omega
      obtain ⟨F',hF's,hF'c⟩:=exS xm;refine ⟨F',hF's,by omega,?_⟩
      have xn:F'⊆U:=hF's.trans ((eSb _ _).trans (fun x hx=>mS.mpr ⟨zo (sM hx).1,(sM hx).2⟩))
      have xo:=cSd xn;change (U\F').card=U.card-F'.card at xo
      have xp:=cSd (fSb _ r:u⊆r);change U.card=r.card-u.card at xp
      have xq:u.card=(E∩u).card+(u\E).card:=by
       have:=cUD (show Disjoint (E∩u) (u\E) from dL.mpr fun a ha hb=>(sM hb).2 (mIn.mp ha).1)
       rw [show (E∩u)∪(u\E)=u by ext z;simp only [mU,mIn,mS];tauto] at this;exact this
      have hF'le:F'.card≤ k-n-(E∩u).card:=hF'c.le;omega
   obtain ⟨F',hF's,hF_ge,hUF'_ge⟩:=xk
   have xr:C[2]∈U\F':=mS.mpr ⟨xh,fun h=>zs (sM (fE (hF's h))).1⟩
   have xs:C[2*k-2]∈U\F':=mS.mpr ⟨xi,fun h=>(eM (hF's h)).1 rfl⟩
   obtain ⟨X0,hX0s,hX0c⟩:=exS (show k-2≤ (((U\F').erase (C[2])).erase (C[2*k-2])).card by
    rw [cEr (mE.mpr ⟨xj.symm,xs⟩),cEr xr];omega)
   let X:=insert (C[2]) (insert (C[2*k-2]) X0)
   have xt:X.card=k:=by
    rw [cIn (fun h=>(mIs.mp h).elim xj (fun h'=>(eM (fE (hX0s h'))).1 rfl)),cIn (fun h=>(eM (hX0s h)).1 rfl),hX0c];omega
   have xv:X⊆U\F':=iSb xr (iSb xs (hX0s.trans ((eSb _ _).trans (eSb _ _))))
   have xw:=hPB_H3 hm e hp hs_ge hN g.2 C hC o (xv.trans (sdSb.trans sdSb)) xt (mIS _ _) (mIO (mIS _ _)) xj
    za (by change dIn G Z (C[2*k-2])≤ m-1;omega)
    (fun w hw=>by by_contra hc';exact (sM (sM (xv hw)).1).2 (mF.mpr ⟨(sM (sM (xv hw)).1).1,by dsimp [Z,r] at hc' ⊢;omega⟩))
   have xx:(E∩u)∪F'⊆(r\X).filter fun w=>Gᶜ.Adj (C[2]) w∨Gᶜ.Adj (C[2*k-2]) w:=fun w hw=>
    mF.mpr ((mU.mp hw).elim
     (fun h1=>⟨mS.mpr ⟨zo (mIn.mp h1).1,fun hX=>(sM (sM (xv hX)).1).2 (mIn.mp h1).2⟩,Or.inl (zp w (mIn.mp h1).1)⟩)
     (fun xu=>⟨mS.mpr ⟨zo (sM (fE (hF's xu))).1,fun hX=>(sM (xv hX)).2 xu⟩,Or.inl (zp w (sM (fE (hF's xu))).1)⟩))
   have xy:Disjoint (E∩u) F':=dL.mpr fun w hw1 hw2=>(sM (fE (hF's hw2))).2 (mIn.mp hw1).2
   have xz:k-n≤ ((r\X).filter fun w=>Gᶜ.Adj (C[2]) w∨Gᶜ.Adj (C[2*k-2]) w).card:=by have:=cLE xx;rw [cUD xy] at this;omega
   have ya:(Z.filter fun z=>G.Adj (C[2]) z∧G.Adj (C[2*k-2]) z).card≤ m-2:=by
    have:=cLE (show (Z.filter fun z=>G.Adj (C[2]) z∧G.Adj (C[2*k-2]) z)⊆Z.filter (G.Adj (C[2])) from fun z hz=>mF.mpr ⟨(fM hz).1,(fM hz).2.1⟩)
    rw [dEq] at this;omega
   dsimp [r,Z] at xz ya xw;omega

private lemma hAB_H3 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (d:m≤ n) (hp:2≤ p) (hs_ge:p+2≤ n+m)
  (hN:fCd V=2*n+2*m+2*p-1)
  (f:¬ oL n m p⊑G∧¬ oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (g:C.length=2*(p+1))
  (j:n+m-1≤ dIn G (univ\C.toFinset) (C[0])):
  let Cs:=C.toFinset;let Z:=univ\Cs;let B:=Cs.filter fun v=>dIn G Z v≤ m-1;let A:=Cs\B
  Cs.card=2*(p+1)∧Z.card=2*(n+m)-3∧A⊆{C[2*(p+1)-1],C[0],C[1]}∧
   A.card≤ 3∧B.card=2*(p+1)-A.card:=by
 set k:=p+1;intro Cs Z B A
 have o:Cs.card=2*k:=by rw [tFC hC.2.1,g]
 have q:Z.card=2*(n+m)-3:=by have:=cSd (sUv Cs);rw [cUv,hN,o] at this;dsimp [Z];omega
 have r:=hLA_H3 hm d hp hs_ge hN f C hC g j
 have u:A⊆{C[2*k-1],C[0],C[1]}:=fun x hx=>by
  obtain ⟨i,hi,rfl⟩:=gOM (mTF.mp (sM hx).1)
  by_cases h0:i=0
  · subst h0;simp
  · by_cases h1:i=1
    · subst h1;simp
    · by_cases hl:i=2*k-1
      · subst hl;simp
      · exfalso;exact (sM hx).2 (mF.mpr ⟨tP (gM _),r i (by omega) (by omega)⟩)
 have w:A.card≤ 3:=(cLE u).trans ((cILe _ _).trans (aLAR ((cILe _ _).trans (by simp)) 1))
 have y:B.card=2*k-A.card:=by have h1:A.card=Cs.card-B.card:=cSd (fSb _ Cs);have h2:B.card≤ Cs.card:=cLE (fSb _ Cs);omega
 exact ⟨o,q,u,w,y⟩

private lemma hA2_H3 {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (d:m≤ n) (hp:2≤ p) (hs_ge:p+2≤ n+m)
  (hN:fCd V=2*n+2*m+2*p-1)
  (f:¬ oL n m p⊑G∧¬ oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (g:C.length=2*(p+1))
  (o:n+m-1≤ dIn G (univ\C.toFinset) (C[0]))
  (q:2≤ (C.toFinset\(C.toFinset.filter fun v=>dIn G (univ\C.toFinset) v≤ m-1)).card):
  3≤ m∧n+1≤ p:=by
 set k:=p+1;set s:=n+m
 let Cs:=C.toFinset;let Z:=univ\Cs;let B:=Cs.filter fun v=>dIn G Z v≤ m-1;let A:=Cs\B
 change 2≤ A.card at q
 have ⟨_,_,hAs,hA3,hBc⟩:=hAB_H3 hm d hp hs_ge hN f C hC g o
 have hnp:=hK_ge_n1 hm d hp hs_ge hN f C hC g o
 change A.card≤ 3 at hA3;change B.card=2*k-A.card at hBc
 have hstep:∀ (C0:List V) (hC0:IC G C0) (hC0l:C0.length=2*k) (hC0s:C0.toFinset=Cs),
   s-1≤ dIn G Z (C0[0])→ m≤ dIn G Z (C0[1])→ 3≤ m∧n+1≤ p:=fun C0 hC0 hC0l hC0s hh0 hc1=>by
  let v0:=C0[0];let v1:=C0[1];let v2:=C0[2];let y:=C0[2*k-2];let za:=C0[2*k-1]
  have zb:dIn G Z v2≤ m-2:=by simpa [hC0s,v2] using hP2 hm d hp f.1 C0 hC0 hC0l (by simpa [hC0s,v0] using hh0)
  have zc:dIn G Z y≤ m-2:=by simpa [hC0s,y] using hP2R hm d hp f.1 C0 hC0 hC0l (by simpa [hC0s,v0] using hh0)
  have zd:v2∈B:=mF.mpr ⟨hC0s▸tP (gM _),by omega⟩
  have ze:y∈B:=mF.mpr ⟨hC0s▸tP (gM _),by omega⟩
  have zf:∀ (i j:ℕ) (hi:i<2*k) (hj:j<2*k),i≠j→ C0[i]≠C0[j]:=fun i j hi hj hne he=>
   hne (by have:=cFV ((nI hC0.2.1) (a₁:=⟨i,by omega⟩) (a₂:=⟨j,by omega⟩) he);dsimp at this;exact this)
  have zg:v2≠y:=zf 2 (2*k-2) (by omega) (by omega) (by omega)
  have zh:v0∈A:=mS.mpr ⟨hC0s▸tP (gM _),fun h=>by have:=(fM h).2;dsimp [v0] at this;omega⟩
  have zi:Gᶜ.Adj y v0:=by
   refine ⟨zf (2*k-2) 0 (by omega) (by omega) (by omega),fun hred=>?_⟩
   let Pt:=(C0.drop (1%C0.length)++C0.take (1%C0.length)).take (2*k-2)
   have zj:Pt.length=2*k-2:=by simp [Pt,lTk,lAp,lDr];omega
   have zk:∀ (i:ℕ) (hi:i<2*k-2),Pt[i]=C0[1+i]:=fun i hi=>by
    dsimp [Pt];rw [gTk,iCGR _ _ (by omega) (by omega)];congr 1;exact nML (by omega)
   have zl:v0∉Pt:=fun h=>by obtain ⟨i,hi,he⟩:=gOM h;rw [zk i (by omega)] at he;exact zf (1+i) 0 (by omega) (by omega) (by omega) he
   let Qr:=Pt++[v0];let Q:=Qr.reverse
   have zm:IP G Qr:=iPN (iPCT (iCR hC0 1) (by simp [lAp,lDr,lTk];omega)) zl fun _=>by
    rw [gLE,zk (Pt.length-1) (by omega)];rwa [show C0[1+(Pt.length-1)]=y by dsimp [y];congr 1;omega]
   have zn:Q.length=2*p+1:=by simp [Q,Qr,zj];omega
   have zo:Q[0]=v0:=by dsimp [Q];rw [gRv];simp [Qr,zj]
   have zp:Q[2*p]=v1:=by
    dsimp [Q];simp only [gRv,show Qr.length-1-2*p=0 by simp [Qr,zj];omega];dsimp [Qr];rw [gAL (by rw [zj];omega),zk 0 (by omega)]
   have zq:∀ x∈Q,x∈C0:=fun x hx=>(mAp.mp (mRv.mp hx)).elim (fun h1=>(iCMR 1 x).mp (mOT h1)) (fun h2=>mLSg.mp h2▸gM _)
   have zr:za∉Q:=fun h=>(mAp.mp (mRv.mp h)).elim
    (fun h1=>by obtain ⟨i,hi,he⟩:=gOM h1;rw [zk i (by omega)] at he;exact zf (1+i) (2*k-1) (by omega) (by omega) (by omega) he)
    (fun h2=>zf (2*k-1) 0 (by omega) (by omega) (by omega) (mLSg.mp h2))
   obtain ⟨M,hMs,hMc⟩:=exS (show m≤ (Z.filter (G.Adj v1)).card by rw [dEq];exact hc1)
   let Lc:=Z.filter (G.Adj v0)∪{za}
   have zs:n≤ (Lc\M).card:=by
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
  obtain ⟨X0,hX0s,hX0c⟩:=exS (show k-2≤ ((B.erase v2).erase y).card by rw [cEr (mE.mpr ⟨zg.symm,ze⟩),cEr zd];omega)
  let X:=insert v2 (insert y X0)
  have zy:X.card=k:=by rw [cIn (fun h=>(mIs.mp h).elim zg (fun h'=>(eM (fE (hX0s h'))).1 rfl)),cIn (fun h=>(eM (hX0s h)).1 rfl),hX0c];omega
  have zz:X⊆B:=iSb zd (iSb ze (hX0s.trans ((eSb _ _).trans (eSb _ _))))
  have zw:=hPB_H3 hm d hp hs_ge hN f.2 C0 hC0 hC0l (by rw [hC0s];exact zz.trans (fSb _ _)) zy (mIO (mIS _ _)) (mIS _ _) zg.symm
   (by simpa [hC0s] using zc) (by have:=zb;dsimp [Z] at this ⊢;rw [hC0s];omega)
   (fun w hw=>by have:=(fM (zz hw)).2;dsimp [Z] at this ⊢;rw [hC0s];omega)
  rw [hC0s] at zw
  have h1:1≤ ((Cs\X).filter fun w=>Gᶜ.Adj y w∨Gᶜ.Adj v2 w).card:=
   cPs.mpr ⟨v0,mF.mpr ⟨mS.mpr ⟨(sM zh).1,fun h=>(sM zh).2 (zz h)⟩,Or.inl zi⟩⟩
  have hRle:(Z.filter fun z=>G.Adj y z∧G.Adj v2 z).card≤ m-2:=by
   have:=cLE (show (Z.filter fun z=>G.Adj y z∧G.Adj v2 z)⊆Z.filter (G.Adj y) from fun z hz=>mF.mpr ⟨(fM hz).1,(fM hz).2.1⟩)
   rw [dEq] at this;omega
  dsimp [Cs,Z] at h1 hRle zw;omega
 by_cases h1A:C[1]∈A
 · exact hstep C hC g rfl o (by by_contra hc;exact (sM h1A).2 (mF.mpr ⟨tP (gM _),by omega⟩))
 · have xh:C[2*k-1]∈A:=by
    by_contra hn
    have xi:A⊆{C[0]}:=fun x hx=>by
     have:=hAs hx;simp only [mIs,mSg] at this ⊢;rcases this with rfl|rfl|rfl<;>[exact absurd hx hn;rfl;exact absurd hx h1A]
    have h1:A.card≤ 1:=by simpa [cSg] using cLE xi
    omega
   obtain ⟨Cr,hCrl,hCr,hCrs,hCre⟩:=hRC (by omega) C hC g
   have h0:Cr[0]=C[0]:=by rw [hCre 0 (by omega)];congr 1;simp
   have h1:Cr[1]=C[2*k-1]:=by rw [hCre 1 (by omega)];congr 1;exact nML (by omega)
   exact hstep Cr hCr hCrl hCrs (by rw [h0];exact o) (by rw [h1];by_contra hc;exact (sM xh).2 (mF.mpr ⟨tP (gM _),by omega⟩))

set_option maxHeartbeats 800000 in
private lemma hH3_finish {n m p:ℕ} {V:Type} [Fintype V] {G:sG V}
  (hm:2≤ m) (hmn:m≤ n) (hp:2≤ p) (hs_ge:p+2≤ n+m)
  (hN:fCd V=2*n+2*m+2*p-1)
  (g:¬ oL n m p⊑G∧¬ oL n m p⊑Gᶜ)
  (C:List V) (hC:IC G C) (hCl:C.length=2*(p+1))
  (hhi:n+m-1≤ dIn G (univ\C.toFinset) (C[0])):False:=by
 set k:=p+1;set s:=n+m
 let Cs:=C.toFinset;let Z:=univ\Cs
 let B:=Cs.filter fun v=>dIn G Z v≤ m-1;let A:=Cs\B
 have ⟨hCs_c,hZ_c,hAs,hA3,hBc⟩:=hAB_H3 hm hmn hp hs_ge hN g C hC hCl hhi
 change Cs.card=2*k at hCs_c;change Z.card=2*s-3 at hZ_c
 change A.card≤ 3 at hA3;change B.card=2*k-A.card at hBc
 have hnp:n≤ p:=hK_ge_n1 hm hmn hp hs_ge hN g C hC hCl hhi
 have hA2:2≤ A.card→ 3≤ m∧n+1≤ p:=fun h=>hA2_H3 hm hmn hp hs_ge hN g C hC hCl hhi h
 have hA1:1≤ A.card:=by
  have hc0:C[0]∈A:=mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;dsimp [Z,Cs] at this;omega⟩
  exact cPs.mpr ⟨C[0],hc0⟩
 have hb_ge1:k+m-1≤ B.card:=by
  by_cases h2:2≤ A.card
  · have:=hA2 h2;omega
  · omega
 have hb_ge2:2*m+1≤ B.card:=by
  by_cases h2:2≤ A.card
  · have:=hA2 h2;omega
  · omega
 have hc2_le:dIn G Z (C[2])≤ m-2:=hP2 hm hmn hp g.1 C hC hCl hhi
 have hcm2_le:dIn G Z (C[2*k-2])≤ m-2:=hP2R hm hmn hp g.1 C hC hCl hhi
 have hidx_ne:∀ (i j:ℕ) (hi:i<2*k) (hj:j<2*k),i≠j→ C[i]≠C[j]:=fun i j hi hj hne he=>
  hne (by have:=cFV ((nI hC.2.1) (a₁:=⟨i,by omega⟩) (a₂:=⟨j,by omega⟩) he);dsimp at this;exact this)
 have hc2_B:C[2]∈B:=mF.mpr ⟨tP (gM _),by omega⟩
 have hcm2_B:C[2*k-2]∈B:=mF.mpr ⟨tP (gM _),by omega⟩
 have hc2_ne_cm2:C[2]≠C[2*k-2]:=hidx_ne 2 (2*k-2) (by omega) (by omega) (by omega)
 have hBZ_disj:∀ u∈B,u∉Z:=fun u hu hz=>(sM hz).2 (fM hu).1
 have hB_red:∀ u∈B,dIn G Z u≤ m-1:=fun u hu=>(fM hu).2
 have hB_blue:∀ u∈B,2*n+m-2≤ dIn Gᶜ Z u:=fun u hu=>by
  have:=dCN G Z (fun h=>hBZ_disj u hu h);have:=hB_red u hu;omega
 have hc2_blue:2*n+m-1≤ dIn Gᶜ Z (C[2]):=by
  have:=dCN G Z (fun h=>hBZ_disj _ hc2_B h);omega
 have hcm2_blue:2*n+m-1≤ dIn Gᶜ Z (C[2*k-2]):=by
  have:=dCN G Z (fun h=>hBZ_disj _ hcm2_B h);omega
 -- Blue contacts L and good columns Gcol
 let L:=Z.filter fun z=>∃ u∈B,Gᶜ.Adj u z
 let Gcol:=Z.filter fun z=>m+2≤ dIn Gᶜ B z
 have hL_card:k+n≤ L.card:=by
  have hsub:Z.filter (Gᶜ.Adj (C[2]))⊆L:=fun z hz=>mF.mpr ⟨(fM hz).1,C[2],hc2_B,(fM hz).2⟩
  have:=cLE hsub;rw [dEq] at this;omega
 have hGcol_L:Gcol⊆L:=fun z hz=>by
  have hzZ:=(fM hz).1;have hzdeg:=(fM hz).2
  obtain ⟨u,hu⟩:=cPs.mp (by rw [dEq];omega:0<(B.filter (Gᶜ.Adj z)).card)
  exact mF.mpr ⟨hzZ,u,(fM hu).1,aS (fM hu).2⟩
 have hGcol_card:k≤ Gcol.card:=by
  by_contra hc
  have ha:∑ z∈Z,dIn G B z≤ B.card*(m-1)-2:=by
   rw [hDC]
   have h1:=aSE B (fun u=>dIn G Z u) hc2_B
   have h2:=aSE (B.erase (C[2])) (fun u=>dIn G Z u) (mE.mpr ⟨hc2_ne_cm2.symm,hcm2_B⟩:C[2*k-2]∈B.erase (C[2]))
   let Br:=(B.erase (C[2])).erase (C[2*k-2])
   have h3:∑ u∈Br,dIn G Z u≤ Br.card*(m-1):=by simpa [smCn,smul_eq_mul] using sLS (s:=Br) fun u hu=>hB_red u (fE (fE hu))
   have hBr:Br.card=B.card-2:=by rw [cEr (mE.mpr ⟨hc2_ne_cm2.symm,hcm2_B⟩),cEr hc2_B];omega
   have h2B:2*(m-1)≤ B.card*(m-1):=mLMR _ (by omega)
   change dIn G Z (C[2])+∑ x∈B.erase (C[2]),dIn G Z x=∑ u∈B,dIn G Z u at h1
   change dIn G Z (C[2*k-2])+∑ u∈Br,dIn G Z u=∑ x∈B.erase (C[2]),dIn G Z x at h2
   rw [hBr,Nat.sub_mul] at h3;omega
  have hb:(Z\Gcol).card*(B.card-m-1)≤ ∑ z∈Z,dIn G B z:=by
   refine (?_:(Z\Gcol).card*(B.card-m-1)≤ ∑ z∈Z\Gcol,dIn G B z).trans (smLS (sdSb:Z\Gcol⊆Z))
   simpa [smCn,smul_eq_mul] using sLS (s:=Z\Gcol) (f:=fun _=>B.card-m-1) fun z hz=>by
    have hzZ:=(sM hz).1;have hbl:dIn Gᶜ B z≤ m+1:=by by_contra hh;exact (sM hz).2 (mF.mpr ⟨hzZ,by omega⟩)
    have:=dCN G B (fun h=>hBZ_disj z h hzZ);omega
  have hd:2*s-2-k≤ (Z\Gcol).card:=by
   have:=cSd (fSb _ Z:Gcol⊆Z);change ¬ k≤ Gcol.card at hc;change (Z\Gcol).card=Z.card-Gcol.card at this;omega
  have hf:(2*s-2-k)*(B.card-m-1)≤ B.card*(m-1)-2:=(mLMR _ hd).trans (hb.trans ha)
  have h2bm:2≤ B.card*(m-1):=Nat.mul_le_mul (show 2≤ B.card by omega) (show 1≤ m-1 by omega)
  have hz:((2*s-2-k:ℕ):ℤ)*((B.card-m-1:ℕ):ℤ)≤ (B.card:ℤ)*((m-1:ℕ):ℤ)-2:=by exact_mod_cast hf
  rw [show ((2*s-2-k:ℕ):ℤ)=2*(s:ℤ)-2-k by omega,show ((B.card-m-1:ℕ):ℤ)=(B.card:ℤ)-m-1 by omega,
      show ((m-1:ℕ):ℤ)=(m:ℤ)-1 by omega] at hz
  have hz1:(2:ℤ)≤ m:=by omega
  have hz2:(m:ℤ)≤ n:=by omega
  have hz3:(s:ℤ)=n+m:=by omega
  have hz4:(k:ℤ)≤ s-1:=by omega
  have hz5:(2:ℤ)*m+1≤ B.card:=by omega
  nlinarith only [hz,hz1,hz2,hz3,hz4,hz5]
 -- Every edge between Gcol and L is red
 have hGL_red:∀ z∈Gcol,∀ w∈L,z≠w→ G.Adj z w:=fun z hz w hw hzw=>by
  by_contra hnr
  have hzZ:=(fM hz).1;have hzdeg:=(fM hz).2
  have hwZ:=(fM hw).1;obtain ⟨u1,hu1B,hwu1⟩:=(fM hw).2
  let ul:=if u1=C[2] then C[2*k-2] else C[2]
  have hulB:ul∈B:=by dsimp [ul];split_ifs<;>assumption
  have hul_ne:u1≠ul:=by dsimp [ul];split_ifs with h<;>[exact h▸hc2_ne_cm2;exact h]
  have hul_blue:2*n+m-1≤ dIn Gᶜ Z ul:=by dsimp [ul];split_ifs<;>assumption
  have hMge:m≤ (((B.erase u1).erase ul).filter (Gᶜ.Adj z)).card:=by
   rw [dEq];have h1:=dDG Gᶜ B {u1,ul} z
   rw [show B\{u1,ul}=(B.erase u1).erase ul by ext x;simp [mS,mE,mIs,mSg];tauto] at h1
   have:({u1,ul}:Finset V).card≤ 2:=(cILe _ _).trans (by simp);omega
  obtain ⟨M,hMs,hMc⟩:=exS hMge
  have hMB:M⊆B:=hMs.trans ((fSb _ _).trans ((eSb _ _).trans (eSb _ _)))
  have hu1_nM:u1∉M:=fun h=>(eM (fE (fM (hMs h)).1)).1 rfl
  have hul_nM:ul∉M:=fun h=>(eM (fM (hMs h)).1).1 rfl
  have hrest_ge:k-3≤ (((B\M).erase u1).erase ul).card:=by
   have h1:=cSd hMB
   rw [cEr (mE.mpr ⟨hul_ne.symm,mS.mpr ⟨hulB,hul_nM⟩⟩),cEr (mS.mpr ⟨hu1B,hu1_nM⟩),h1];omega
  obtain ⟨Mid,hMids,hMidc⟩:=exS hrest_ge
  let qs:=u1::(Mid.toList++[ul])
  have hqs_l:qs.length=k-1:=by simp [qs,lTL,hMidc];omega
  have hqs_nd:qs.Nodup:=nCs.mpr ⟨fun h=>(mAp.mp h).elim (fun h1=>(eM (fE (hMids (tM h1)))).1 rfl) (fun h2=>hul_ne (mLSg.mp h2)),
   nAp.mpr ⟨nTL _,nSg ul,fun a ha b hb he=>(eM (hMids (tM ha))).1 (he.trans (mLSg.mp hb))⟩⟩
  have hqs_B:∀ q∈qs,q∈B:=fun q hq=>by
   simp [qs,mCs,mAp] at hq;rcases hq with rfl|h1|rfl
   · exact hu1B
   · exact (sM (fE (fE (hMids h1)))).1
   · exact hulB
  have hqs_nM:∀ q∈qs,q∉M:=fun q hq=>by
   simp [qs,mCs,mAp] at hq;rcases hq with rfl|h1|rfl
   · exact hu1_nM
   · exact (sM (fE (fE (hMids h1)))).2
   · exact hul_nM
  let W:=(Z.erase z).erase w
  have hW_c:Z.card-2≤ W.card:=by rw [cEr (mE.mpr ⟨hzw.symm,hwZ⟩),cEr hzZ];omega
  obtain ⟨Pm,hPm,hPml,hPm0,hPmlast,hPmmem,hPmW_eq⟩:=gLk (G:=Gᶜ) (W:=W) qs hqs_nd
   (fun q hq hW=>hBZ_disj q (hqs_B q hq) (fE (fE hW))) (by intro h;simp [h] at hqs_l;omega)
   (fun i hi=>by
    have h1:=hB_blue _ (hqs_B _ (gM (l:=qs) (n:=i) (by omega)))
    have h2:=hB_blue _ (hqs_B _ (gM (l:=qs) (n:=i+1) hi))
    let Af:=Z.filter fun x=>Gᶜ.Adj qs[i] x∧Gᶜ.Adj qs[i+1] x
    have hc:dIn Gᶜ Z qs[i]+dIn Gᶜ Z qs[i+1]-Z.card≤ Af.card:=by convert cNG Gᶜ Z qs[i] qs[i+1]
    have hsub:Af\(Z\W)⊆W.filter fun x=>Gᶜ.Adj qs[i] x∧Gᶜ.Adj qs[i+1] x:=fun x hx=>
     mF.mpr ⟨by by_contra hn;exact (sM hx).2 (mS.mpr ⟨(fM (sM hx).1).1,hn⟩),(fM (sM hx).1).2⟩
    have hle:=lSd (Z\W) Af;have hsd:=(cSd (show W⊆Z from (eSb _ _).trans (eSb _ _)))
    have hcle:=cLE hsub
    change Af.card-(Z\W).card≤ (Af\(Z\W)).card at hle
    change (Z\W).card=Z.card-W.card at hsd
    have hsubW:Af\(Z\W)⊆W.filter (fun x=>Gᶜ.Adj qs[i] x∧Gᶜ.Adj qs[i+1] x):=hsub
    have hqs1:qs.length-1≤ (W.filter (fun x=>Gᶜ.Adj qs[i] x∧Gᶜ.Adj qs[i+1] x)).card:=by
     have h2n:2*n-2≤ Af.card:=by omega
     have h2zw:(Z\W).card≤ 2:=by omega
     have hfin:Af.card-(Z\W).card≤ (W.filter (fun x=>Gᶜ.Adj qs[i] x∧Gᶜ.Adj qs[i+1] x)).card:=hle.trans hcle
     omega
    convert hqs1)
  have hP0:Pm[0]'(by omega)=u1:=by rw [hPm0 (by omega)];rfl
  have hPlast:Pm[Pm.length-1]'(by omega)=ul:=by
   rw [hPmlast (by omega),show qs[qs.length-1]'(by omega)=qs[Mid.toList.length+1]'(by simp [qs]) by congr 1;simp [qs,lTL,hMidc]]
   simp [qs]
  have hP_sub:∀ x∈Pm,x∈B∨x∈W:=fun x hx=>(hPmmem x hx).imp (hqs_B x) id
  have hz_nPm:z∉Pm:=fun h=>(hP_sub z h).elim (fun hB=>hBZ_disj z hB hzZ) (fun hW=>(eM (fE hW)).1 rfl)
  have hw_nPm:w∉Pm:=fun h=>(hP_sub w h).elim (fun hB=>hBZ_disj w hB hwZ) (fun hW=>(eM hW).1 rfl)
  let Pr:=z::w::Pm;let P:=Pr.reverse
  have hPr:IP Gᶜ Pr:=iPC (iPC hPm hw_nPm (fun _=>by rw [hGE,hP0];exact aS hwu1))
   (fun h=>(mCs.mp h).elim hzw hz_nPm) (fun _=>⟨hzw,hnr⟩)
  have hP:IP Gᶜ P:=iPR hPr
  have hPl:P.length=2*p+1:=by simp [P,Pr,hPml,hqs_l];omega
  have hP_ul:P[0]'(by omega)=ul:=by
   dsimp [P];rw [gRv]
   have h1:Pr[Pr.length-1-0]'(by simp [Pr,hPml,hqs_l])=Pr[(Pm.length-1)+1+1]'(by simp [Pr,hPml,hqs_l];omega):=by
    congr 1;simp [Pr,hPml,hqs_l];omega
   rw [h1];exact hPlast
  have hP_z:P[2*p]'(by omega)=z:=by
   dsimp [P];rw [gRv];simp only [show Pr.length-1-2*p=0 by simp [Pr,hPml,hqs_l];omega];rfl
  let PZ:=P.toFinset∩Z
  have hPZ_c:PZ.card≤ k:=by
   let img:=insert z (insert w (Pm.toFinset∩W))
   have hsub:PZ⊆img:=fun x hx=>by
    have hxP:=mRv.mp (mTF.mp (mIn.mp hx).1);have hxZ:=(mIn.mp hx).2
    simp [Pr] at hxP;rcases hxP with rfl|rfl|hpm
    · exact mIS _ _
    · exact mIO (mIS _ _)
    · exact mIO (mIO (mIn.mpr ⟨tP hpm,(hP_sub x hpm).elim (fun hB=>absurd hxZ (hBZ_disj x hB)) id⟩))
   have hPmW_le:(Pm.toFinset∩W).card≤ k-2:=by rw [hPmW_eq,hqs_l];omega
   have h1:=cILe z (insert w (Pm.toFinset∩W))
   have h2:=cILe w (Pm.toFinset∩W)
   have h3:=cLE hsub
   have hk3:3≤ k:=by omega
   have h4:PZ.card≤ (Pm.toFinset∩W).card+2:=by
    calc PZ.card ≤ (insert z (insert w (Pm.toFinset∩W))).card := h3
      _ ≤ (insert w (Pm.toFinset∩W)).card + 1 := h1
      _ ≤ (Pm.toFinset∩W).card + 1 + 1 := Nat.add_le_add_right h2 1
      _ = (Pm.toFinset∩W).card + 2 := by omega
   omega
  let Lf:=(Z\PZ).filter (Gᶜ.Adj ul)
  have hLf_c:n≤ Lf.card:=by
   dsimp [Lf];rw [dEq];have h1:=dDG Gᶜ Z PZ ul;omega
  exact g.2 (bCp P hP hPl Lf M hLf_c (by omega)
   (fun a ha hp=>(sM (fM ha).1).2 (mIn.mpr ⟨tP hp,(sM (fM ha).1).1⟩))
   (fun b hb hp=>by
    have hbP:=mRv.mp hp;simp [Pr] at hbP;rcases hbP with rfl|rfl|hpm
    · exact hBZ_disj b (hMB hb) hzZ
    · exact hBZ_disj b (hMB hb) hwZ
    · exact (hPmmem b hpm).elim (fun hq=>hqs_nM b hq hb) (fun hW=>hBZ_disj b (hMB hb) (fE (fE hW))))
   (dL.mpr fun a ha hb=>hBZ_disj a (hMB hb) (sM (fM ha).1).1)
   (fun a ha=>by rw [hP_ul];exact (fM ha).2)
   (fun b hb=>by rw [hP_z];exact (fM (hMs hb)).2))
 -- Build final red oddLinkedDoubleStar n m p
 have hz0_ex:∃ z0∈Z∩L,G.Adj (C[0]) z0:=by
  have h1:=cUAI (Z.filter (G.Adj (C[0]))) L
  have h2:=cLE (uSb (fSb _ _) (fSb _ _):Z.filter (G.Adj (C[0]))∪L⊆Z)
  rw [dEq] at h1;change s-1≤ dIn G Z (C[0]) at hhi;obtain ⟨z0,hz0⟩:=cPs.mp (by omega:0<(Z.filter (G.Adj (C[0]))∩L).card)
  exact ⟨z0,mIn.mpr ⟨(fM (mIn.mp hz0).1).1,(mIn.mp hz0).2⟩,(fM (mIn.mp hz0).1).2⟩
 obtain ⟨z0,hz0,hC0z0⟩:=hz0_ex
 have ⟨hz0Z,hz0L⟩:=mIn.mp hz0
 obtain ⟨Gsub,hGsubs,hGsubc⟩:=exS (show k-2≤ (Gcol.erase z0).card by
  have:(Gcol.erase z0).card≥ Gcol.card-1:=(em (z0∈Gcol)).elim (fun h=>by rw [cEr h]) (fun h=>by rw [eENM h];omega);omega)
 let gs:=Gsub.toList
 have hgs_l:gs.length=k-2:=by rw [lTL,hGsubc]
 have hgs_nd:gs.Nodup:=nTL _
 have hgs_G:∀ x∈gs,x∈Gcol:=fun x hx=>fE (hGsubs (tM hx))
 have hz0_ngs:z0∉gs:=fun h=>(eM (hGsubs (tM h))).1 rfl
 have hPgs:IP G (z0::gs):=⟨nCs.mpr ⟨hz0_ngs,hgs_nd⟩,fun i hi=>by
  cases i with
  | zero=>dsimp;exact aS (hGL_red _ (hgs_G _ (gM _)) z0 hz0L (fun he=>hz0_ngs (he▸gM _)))
  | succ i'=>
   dsimp;have hi1:i'< gs.length:=by simp at hi;omega
   have hi2:i'+1< gs.length:=by simp at hi;omega
   exact hGL_red _ (hgs_G _ (gM hi1)) _ (hGcol_L (hgs_G _ (gM hi2)))
    (fun he=>by have:=cFV ((nI hgs_nd) (a₁:=⟨i',hi1⟩) (a₂:=⟨i'+1,hi2⟩) he);dsimp at this;omega)⟩
 let PC:=(C.take k).reverse
 have hPCl:PC.length=k:=by simp [PC,lTk];omega
 have hPC:IP G PC:=iPR (iPCT (iPCT hC le_rfl |> fun _=>hC) (by omega))
 have hPR_p:IP G (PC++(z0::gs)):=iPA hPC hPgs
  (fun x h1 h2=>by
   have hxC:x∈Cs:=tP (mOT (mRv.mp h1))
   rcases mCs.mp h2 with rfl|hg'
   · exact (sM hz0Z).2 hxC
   · exact (sM (fM (hgs_G x hg')).1).2 hxC)
  (fun _ _=>by
   rw [gLE];simp only [PC,hPCl,gRv,gTk,List.head_cons]
   have h0:(C.take k).length-1-(k-1)=0:=by simp [lTk,hCl];omega
   rw [show C[(C.take k).length-1-(k-1)]=C[0] by congr 1];exact hC0z0)
 let PR:=PC++(z0::gs)
 have hPRl:PR.length=2*p+1:=by simp [PR,hPCl,hgs_l];omega
 have hPR_0:PR[0]'(by omega)=C[k-1]'(by omega):=by
  dsimp [PR,PC];rw [gAL (by rw [lRv,lTk,hCl];omega),gRv]
  simp only [lTk,hCl,show min k (2*k)=k by omega,Nat.sub_zero,gTk]
 have hPR_last:PR[2*p]'(by omega)=gs[gs.length-1]'(by omega):=by
  dsimp [PR];rw [gAR (by omega)]
  have he:(z0::gs)[2*p-PC.length]'(by simp [hPCl,hgs_l];omega)=(z0::gs)[(gs.length-1)+1]'(by simp;omega):=by
   congr 1;omega
  rw [he,gCS]
 let Crem:=Cs\(C.take k).toFinset
 have hCrem_c:Crem.card=k:=by
  have h1:=cSd (show (C.take k).toFinset⊆Cs from fun x hx=>tP (mOT (mTF.mp hx)))
  rw [tFC (hC.2.1.sublist (tSb _ _)),lTk,hCl,show min k (2*k)=k by omega,hCs_c] at h1;exact h1.trans (by omega)
 have hCrem_red:m≤ dIn G Crem (C[k-1]'(by omega)):=by
  by_contra hc
  have hkm1_nCrem:C[k-1]'(by omega)∉Crem:=fun h=>
   (sM h).2 (tP (List.mem_iff_getElem.mpr ⟨k-1,by rw [lTk,hCl];omega,by rw [gTk]⟩))
  have hbl:k-m+1≤ dIn Gᶜ Crem (C[k-1]'(by omega)):=by
   have h1:=dCN G Crem hkm1_nCrem;omega
  let F:=Crem.filter (Gᶜ.Adj (C[k-1]'(by omega)))
  have hFc:k-m+1≤ F.card:=by rw [← dEq] at *;exact hbl
  let u:=C[2]'(by omega);let v:=if k=3 then C[1]'(by omega) else C[k-1]'(by omega)
  have hvB:v∈B:=by
   by_cases hk3:k=3
   · simp [v,hk3];have h2A:A.card=1:=by
      by_contra hne;have:=hA2 (by omega);omega
     have hc0A:C[0]∈A:=mS.mpr ⟨tP (gM _),fun h=>by have:=(fM h).2;dsimp [Z,Cs] at this;omega⟩
     have hAeq:A={C[0]}:=eSC (fun x hx=>by
      have hsub:=cLE (iSb hc0A (sgSb.mpr hx))
      by_contra hn;have:({C[0],x}:Finset V).card=2:=by rw [cIn (by simp [Ne.symm (by simpa using hn)]),cSg]
      omega) (by rw [cSg];exact h2A.ge)
     have h1nA:C[1]∉A:=fun h=>by
      have:=mSg.mp (hAeq▸h);exact hidx_ne 1 0 (by omega) (by omega) (by omega) this
     by_contra hn;exact h1nA (mS.mpr ⟨tP (gM _),hn⟩)
   · simp [v,hk3];exact mF.mpr ⟨tP (gM _),by
      have:=hLA_H3 hm hmn hp hs_ge hN g C hC hCl hhi (k-1) (by omega) (by omega);omega⟩
  have hvu:u≠v:=by
   dsimp [u,v];split_ifs with hk3
   · exact hidx_ne 2 1 (by omega) (by omega) (by omega)
   · exact hidx_ne 2 (k-1) (by omega) (by omega) (by omega)
  have hv_nCrem:v∉Crem:=fun h=>by
   dsimp [v] at h;split_ifs at h with hk3
   · exact (sM h).2 (tP (by rw [List.mem_iff_getElem];exact ⟨1,by simp [lTk,hCl];omega,by rw [gTk]⟩))
   · exact (sM h).2 (tP (by rw [List.mem_iff_getElem];exact ⟨k-1,by simp [lTk,hCl];omega,by rw [gTk]⟩))
  have hu_nCrem:u∉Crem:=fun h=>(sM h).2 (tP (by rw [List.mem_iff_getElem];exact ⟨2,by simp [lTk,hCl];omega,by rw [gTk]⟩))
  let FB:=F∩B
  have hF_le:F.card≤ FB.card+1:=by
   have h1:F⊆FB∪{C[2*k-1]}:=fun x hx=>by
    have hxCrem:=(fM hx).1;have hxC:=(sM hxCrem).1
    by_cases hxB:x∈B
    · exact mUL _ (mIn.mpr ⟨hx,hxB⟩)
    · have hxA:=hAs (mS.mpr ⟨hxC,hxB⟩)
      simp only [mIs,mSg] at hxA
      rcases hxA with rfl|rfl|rfl
      · exact mUR _ (mSg.mpr rfl)
      · exact absurd (tP (by rw [List.mem_iff_getElem];exact ⟨0,by simp [lTk,hCl];omega,by rw [gTk]⟩)) (sM hxCrem).2
      · exact absurd (tP (by rw [List.mem_iff_getElem];exact ⟨1,by simp [lTk,hCl];omega,by rw [gTk]⟩)) (sM hxCrem).2
   exact (cLE h1).trans ((cUL _ _).trans (by simp))
  have hF_pair:∀ w∈FB,Gᶜ.Adj u w∨Gᶜ.Adj v w:=fun w hw=>by
   have hwF:=(mIn.mp hw).1
   by_cases hk3:k=3
   · -- k = 3 => n = m = 2, handle directly via C[2] vs C[4] or hPB_H3 with C[k-1]=C[2]
     exact Or.inl (by
      have hvw:v=C[1]:=by simp [v,hk3]
      have:C[k-1]'(by omega)=u:=by dsimp [u];congr 1;omega
      rw [← this];exact (fM hwF).2)
   · exact Or.inr (by simp [v,hk3];exact (fM hwF).2)
  have hR_le:(Z.filter fun z=>G.Adj u z∧G.Adj v z).card≤ m-2:=by
   have:=cLE (show (Z.filter fun z=>G.Adj u z∧G.Adj v z)⊆Z.filter (G.Adj u) from fun z hz=>mF.mpr ⟨(fM hz).1,(fM hz).2.1⟩)
   rw [dEq] at this;dsimp [u] at this ⊢;omega
  have hPB_bound:∀ (F0:Finset V),F0⊆FB→ F0.card≤ B.card-k→
    (s-(p+2))+F0.card≤ m-2:=fun F0 hF0s hF0c=>by
   have hu_nF0:u∉F0:=fun h=>hu_nCrem (fM (mIn.mp (hF0s h)).1).1
   have hv_nF0:v∉F0:=fun h=>hv_nCrem (fM (mIn.mp (hF0s h)).1).1
   have hX0ge:k-2≤ (((B\F0).erase u).erase v).card:=by
    have h1:=cSd (hF0s.trans iSR);change (B\F0).card=B.card-F0.card at h1
    rw [cEr (mE.mpr ⟨hvu.symm,mS.mpr ⟨hvB,hv_nF0⟩⟩),cEr (mS.mpr ⟨hc2_B,hu_nF0⟩),h1];omega
   obtain ⟨X0,hX0s,hX0c⟩:=exS hX0ge
   let X:=insert u (insert v X0)
   have hXc:X.card=k:=by
    rw [cIn (fun h=>(mIs.mp h).elim hvu (fun h'=>(eM (fE (hX0s h'))).1 rfl)),cIn (fun h=>(eM (hX0s h)).1 rfl),hX0c];omega
   have hXB:X⊆B:=iSb hc2_B (iSb hvB (hX0s.trans ((eSb _ _).trans ((eSb _ _).trans sdSb))))
   have hpb:=hPB_H3 hm hmn hp hs_ge hN g.2 C hC hCl (hXB.trans (fSb _ _)) hXc (mIS _ _) (mIO (mIS _ _)) hvu
    hc2_le (hB_red v hvB) (fun w hw=>by have hwB:=hB_red w (hXB hw);change dIn G Z w≤ s-2;omega)
   have hF0_sub:F0⊆(Cs\X).filter fun w=>Gᶜ.Adj u w∨Gᶜ.Adj v w:=fun w hw=>
    mF.mpr ⟨mS.mpr ⟨(fM (mIn.mp (hF0s hw)).2).1,
     fun hX=>(mIs.mp hX).elim (fun he=>hu_nF0 (he▸hw)) (fun h'=>(mIs.mp h').elim (fun he=>hv_nF0 (he▸hw)) (fun hx=>(sM (fE (fE (hX0s hx)))).2 hw))⟩,
     hF_pair w (hF0s hw)⟩
   have hcle:=cLE hF0_sub
   change (s-(p+2))+((Cs\X).filter fun w=>Gᶜ.Adj u w∨Gᶜ.Adj v w).card≤ (Z.filter fun z=>G.Adj u z∧G.Adj v z).card at hpb
   have htot:s-(p+2)+F0.card≤ (Z.filter fun z=>G.Adj u z∧G.Adj v z).card:=
    (Nat.add_le_add_left hcle _).trans hpb
   exact htot.trans hR_le
  by_cases hcase:FB.card≤ B.card-k
  · have hbnd:=hPB_bound FB (fun _ h=>h) hcase
    have hFB_ge:k-m≤ FB.card:=by linarith
    have hs_eq:s=n+m:=rfl
    have hk_eq:k=p+1:=rfl
    have hnm_le:n≤ m-1:=by
     have hsub_le:s-(p+2)+(k-m)≤ m-2:=(Nat.add_le_add_left hFB_ge _).trans hbnd
     omega
    omega
  · obtain ⟨F0,hF0s,hF0c⟩:=exS (show B.card-k≤ FB.card by omega)
    have hbnd:=hPB_bound F0 hF0s hF0c.le
    have hna:n+1≤ A.card:=by
     have h1:s-(p+2)+(B.card-k)≤ m-2:=hF0c.symm ▸ hbnd
     have h2:B.card=2*k-A.card:=hBc
     have hs_eq:s=n+m:=rfl
     have hk_eq:k=p+1:=rfl
     omega
    by_cases h2:2≤ A.card
    · have hm3:3≤ m:=(hA2 h2).1;linarith
    · linarith
 let Lred:=L\(z0::gs).toFinset
 have hLred_c:n≤ Lred.card:=by
  have h1:=lSd (z0::gs).toFinset L;change L.card-(z0::gs).toFinset.card≤ Lred.card at h1
  have h2:(z0::gs).toFinset.card=k-1:=by rw [tFC (nCs.mpr ⟨hz0_ngs,hgs_nd⟩)];simp [hgs_l];omega
  omega
 obtain ⟨Mred,hMreds,hMredc⟩:=exS hCrem_red
 have hMredC:Mred⊆Crem:=hMreds.trans (fSb _ _)
 exact g.1 (bCp PR.reverse (iPR hPR_p) (by simp [hPRl]) Lred Mred hLred_c (by omega)
  (fun a ha hp=>by
   have haL:=(sM ha).1;have han:=(sM ha).2;have haZ:=(fM haL).1
   have hp':=mRv.mp hp;rcases mAp.mp hp' with h1|h2
   · exact (sM haZ).2 (tP (mOT (mRv.mp h1)))
   · exact han (tP h2))
  (fun b hb hp=>by
   have hbCr:=hMredC hb;have hp':=mRv.mp hp
   rcases mAp.mp hp' with h1|h2
   · exact (sM hbCr).2 (tP (mRv.mp h1))
   · rcases mCs.mp h2 with rfl|hg'
     · exact (sM hz0Z).2 (sM hbCr).1
     · exact (sM (fM (hgs_G b hg')).1).2 (sM hbCr).1)
  (dL.mpr fun a ha hb=>(sM (fM (sM ha).1).1).2 (sM (hMredC hb)).1)
  (fun a ha=>by
   have h0:PR.reverse[0]'(by rw [lRv,hPRl];omega)=gs[gs.length-1]'(by omega):=by
    rw [gRv];simpa [hPRl] using hPR_last
   rw [h0];exact hGL_red _ (hgs_G _ (gM _)) a (sM ha).1 (fun he=>(sM ha).2 (tP (mCs.mpr (Or.inr (he▸gM _))))))
  (fun b hb=>by
   have hl:PR.reverse[2*p]'(by rw [lRv,hPRl];omega)=C[k-1]'(by omega):=by
    rw [gRv];simpa [hPRl] using hPR_0
   rw [hl];exact (fM (hMreds hb)).2))

private lemma hCycle_of_emb {k l : ℕ} {H : sG (Fin (2 * k + 2 * l - 1))}
  (hk : 3 ≤ k)
  (hf : ∃ f : Fin (2 * k) ↪ Fin (2 * k + 2 * l - 1),
    (∀ i j : Fin (2 * k), j.val = (i.val + 1) % (2 * k) → H.Adj (f i) (f j)) ∧
    ∃ L : Finset (Fin (2 * k + 2 * l - 1)),
      l ≤ L.card ∧ ∀ u ∈ L, (∀ i : Fin (2 * k), f i ≠ u) ∧
        ∀ z : Fin (2 * k), z.val = 0 → H.Adj (f z) u) :
  ∃ C : List (Fin (2 * k + 2 * l - 1)),
    IC H C ∧ C.length = 2 * k ∧ ∃ h0 : 0 < C.length, l ≤ dIn H (univ \ C.toFinset) (C[0]'h0) := by
 obtain ⟨f, hadj, L, hLc, hLprop⟩ := hf
 let C := List.ofFn f
 have hCl : C.length = 2 * k := by simp [C]
 have hC : IC H C := iCF (by omega) f f.injective (fun j hj =>
  hadj ⟨j, hj⟩ ⟨(j + 1) % (2 * k), nLt _ (by omega)⟩ rfl)
 refine ⟨C, hC, hCl, by omega, ?_⟩
 have h0_eq : C[0]'(by omega) = f ⟨0, by omega⟩ := by
  dsimp [C]; simp [gFn]
 have hsub : L ⊆ (univ \ C.toFinset).filter (H.Adj (C[0]'(by omega))) := fun u hu => by
  obtain ⟨hdisj, hgu⟩ := hLprop u hu
  refine mF.mpr ⟨mS.mpr ⟨mUv u, fun hmem => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := mFn.mp (mTF.mp hmem)
    exact hdisj i hi
  · rw [h0_eq]; exact hgu ⟨0, by omega⟩ rfl
 rw [← dEq]
 exact hLc.trans (cLE hsub)

private lemma hEH_from_H1_H2 (h1 : H1) (h2 : H2) {k l : ℕ}
  (G : sG (Fin (2 * k + 2 * l - 1))) (hk : 3 ≤ k) (hl : k ≤ l) :
  (∃ C : List (Fin (2 * k + 2 * l - 1)),
    IC G C ∧ C.length = 2 * k ∧ ∃ h0 : 0 < C.length, l ≤ dIn G (univ \ C.toFinset) (C[0]'h0)) ∨
  (∃ C : List (Fin (2 * k + 2 * l - 1)),
    IC Gᶜ C ∧ C.length = 2 * k ∧ ∃ h0 : 0 < C.length, l ≤ dIn Gᶜ (univ \ C.toFinset) (C[0]'h0)) := by
 by_cases hub : ∃ v : Fin (2 * k + 2 * l - 1), k + l ≤ dIn G univ v ∨ k + l ≤ dIn Gᶜ univ v
 · obtain ⟨v, hv⟩ := hub
   have hw : ∃ (S : Finset (Fin (2 * k + 2 * l - 1))),
       k + l ≤ S.card ∧ ((∀ u ∈ S, G.Adj v u) ∨ (∀ u ∈ S, Gᶜ.Adj v u)) := by
    rcases hv with hG | hGc
    · exact ⟨univ.filter (G.Adj v), by rwa [dEq], Or.inl fun u hu => (fM hu).2⟩
    · exact ⟨univ.filter (Gᶜ.Adj v), by rwa [dEq], Or.inr fun u hu => (fM hu).2⟩
   rcases h2 k l hk hl G ⟨v, hw⟩ with hr | hb
   · exact Or.inl (hCycle_of_emb hk hr)
   · exact Or.inr (hCycle_of_emb hk hb)
 · push Not at hub
   have hreg : ∀ v : Fin (2 * k + 2 * l - 1),
       ∃ S : Finset (Fin (2 * k + 2 * l - 1)),
         S.card = k + l - 1 ∧ ∀ u, u ∈ S ↔ G.Adj v u := fun v => by
    have ⟨hG, hGc⟩ := hub v
    have hsum := dCM G univ (mUv v)
    rw [cUv, cFin] at hsum
    refine ⟨univ.filter (G.Adj v), by rw [dEq]; omega, fun u => by simp [mF, mUv]⟩
   rcases h1 k l hk hl G hreg with hr | hb
   · exact Or.inl (hCycle_of_emb hk hr)
   · exact Or.inr (hCycle_of_emb hk hb)

private lemma hCyc_map {V W : Type*} [Fintype V] [Fintype W]
  (e : V ≃ W) (H : sG V) (C : List V) {k l : ℕ}
  (hC : IC H C) (hCl : C.length = 2 * k) (h0 : 0 < C.length)
  (hhi : l ≤ dIn H (univ \ C.toFinset) (C[0]'h0)) :
  ∃ C' : List W, IC (SimpleGraph.comap e.symm H) C' ∧ C'.length = 2 * k ∧
    ∃ h0' : 0 < C'.length, l ≤ dIn (SimpleGraph.comap e.symm H) (univ \ C'.toFinset) (C'[0]'h0') := by
 let C' := C.map e
 have hC'l : C'.length = 2 * k := by simp [C', hCl]
 have h3 : 3 ≤ C'.length := by rw [hC'l, ← hCl]; exact hC.1
 have hC' : IC (SimpleGraph.comap e.symm H) C' :=
  ⟨h3, hC.2.1.map e.injective, fun i hi => by
   have hi' : i < C.length := by simpa [C'] using hi
   change H.Adj (e.symm C'[i]) (e.symm (C'[(i + 1) % C'.length]'(nLt _ (by omega))))
   simp only [C', gMp, lMp, Equiv.symm_apply_apply]
   exact hC.2.2 i hi'⟩
 refine ⟨C', hC', hC'l, by rw [hC'l, ← hCl]; exact h0, ?_⟩
 have hsub : ((univ \ C.toFinset).filter (H.Adj (C[0]'h0))).image e ⊆
     (univ \ C'.toFinset).filter ((SimpleGraph.comap e.symm H).Adj (C'[0]'(by rw [hC'l, ← hCl]; exact h0))) := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := mI.mp hw
  obtain ⟨hvZ, hva⟩ := fM hv
  refine mF.mpr ⟨mS.mpr ⟨mUv _, fun hm => ?_⟩, ?_⟩
  · obtain ⟨u, hu, hue⟩ := List.mem_map.mp (mTF.mp hm)
    exact (sM hvZ).2 (tP (e.injective hue ▸ hu))
  · change H.Adj (e.symm C'[0]) (e.symm (e v))
    simp only [C', gMp, Equiv.symm_apply_apply]
    exact hva
 rw [← dEq]
 have hc : (((univ \ C.toFinset).filter (H.Adj (C[0]'h0))).image e).card =
     dIn H (univ \ C.toFinset) (C[0]'h0) := by
  rw [cII _ e.injective, dEq]
 exact hhi.trans (hc ▸ cLE hsub)

theorem main : H1 → H2 → OMA.R_ramsey_number_odd_linked_double_stars_R1.H3 := by
 intro h1 h2 n m p hm hmn hp hs_ge hn_le G
 by_contra hno
 have d : ¬ oL n m p ⊑ G ∧ ¬ oL n m p ⊑ Gᶜ := not_or.mp hno
 have hEq : 2 * (p + 1) + 2 * (n + m - 1) - 1 = 2 * n + 2 * m + 2 * p - 1 := by omega
 let e : Fin (2 * (p + 1) + 2 * (n + m - 1) - 1) ≃ Fin (2 * n + 2 * m + 2 * p - 1) := finCongr hEq
 let G' : sG (Fin (2 * (p + 1) + 2 * (n + m - 1) - 1)) := SimpleGraph.comap e G
 have hN' : fCd (Fin (2 * n + 2 * m + 2 * p - 1)) = 2 * n + 2 * m + 2 * p - 1 := by simp
 rcases hEH_from_H1_H2 h1 h2 G' (by omega) (by omega) with ⟨C, hC, hCl, h0, hhi⟩ | ⟨C, hC, hCl, h0, hhi⟩
 · have hGeq : SimpleGraph.comap e.symm G' = G := by
    ext u v; change G.Adj (e (e.symm u)) (e (e.symm v)) ↔ G.Adj u v; simp
   obtain ⟨C', hC', hC'l, _, hhi'⟩ := hCyc_map e G' C hC hCl h0 (by convert hhi)
   rw [hGeq] at hC' hhi'
   exact hH3_finish hm hmn hp hs_ge hN' d C' hC' hC'l (by convert hhi')
 · have hGceq : SimpleGraph.comap e.symm G'ᶜ = Gᶜ := by
    ext u v; simp [SimpleGraph.comap_adj, cpAd, G']
   obtain ⟨C', hC', hC'l, _, hhi'⟩ := hCyc_map e G'ᶜ C hC hCl h0 (by convert hhi)
   rw [hGceq] at hC' hhi'
   exact hH3_finish hm hmn hp hs_ge hN' ⟨d.2, by rw [compl_compl]; exact d.1⟩ C' hC' hC'l (by convert hhi')

end OMA.R_ramsey_number_odd_linked_double_stars_R1_H3_R1
