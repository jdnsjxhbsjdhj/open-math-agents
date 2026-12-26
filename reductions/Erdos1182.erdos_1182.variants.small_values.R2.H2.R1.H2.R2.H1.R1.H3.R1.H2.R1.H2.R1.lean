import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Use an independent seven-set and four exterior vertices. Sorting the seven
support columns gives a finite four-row model. The finite certificate subproblem
has four weight patterns: four singleton supports, three singleton supports
and one double, or two overlapping-support patterns. It eliminates these
configurations in the graph branch with at least two singleton attachments.
The other graph branch has at most one singleton attachment at every maximum
independent set. The finite claim is separated from the graph transport
to keep independent kernel checks tractable. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))) →
  47 ≤ Nat.card P.edgeSet →
  (∀ S:Finset (Fin 18),S.card=7→P.IsIndepSet (S:Set (Fin 18))→
    ((univ\S).filter fun x=>(S.filter (P.Adj x)).card=1).card≤1) →
  False

def H2 : Prop :=
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))) →
  47 ≤ Nat.card P.edgeSet →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18)) ∧
    2≤((univ\S).filter fun x=>(S.filter (P.Adj x)).card=1).card) →
  (∀ (S:Finset (Fin 18)),S.card=7→P.IsIndepSet (S:Set (Fin 18))→
    ∀ (x:Fin 4↪Fin 18),(∀ i,x i∉S)→∀ k:Fin 4,
      (∀ i:Fin 4,(S.filter (P.Adj (x i))).card=![![1,1,1,1,0],![1,1,1,2,0],![1,1,1,3,0],![1,1,2,2,0]] k ⟨i.val,by omega⟩)→
      (2≤k.val→∃ u∈S,∃ i j:Fin 4,i<j ∧ P.Adj (x i) u ∧ P.Adj (x j) u)→False) →
  False

def H3 : Prop :=
  let d7W (k:Fin 4):Fin 5→Nat:=
    ![![1,1,1,1,0],![1,1,1,2,0],![1,1,1,3,0],![1,1,2,2,0]] k
  let d7ExtEdge (m:Nat) (i j:Fin 4):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    decide (a<b) && m.testBit (b*(b-1)/2+a)
  let d7Edge (L:List Nat) (m:Nat) (i j:Fin 11):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<7 then if b<7 then false else (L[a]?.getD 0).testBit (b-7)
    else decide (a<b) && m.testBit ((b-7)*(b-8)/2+a-7)
  let d6OK (m:Nat):Prop:=
    ¬(m.testBit 0=true ∧ m.testBit 1=true ∧ m.testBit 2=true) ∧
    ¬(m.testBit 0=true ∧ m.testBit 3=true ∧ m.testBit 4=true) ∧
    ¬(m.testBit 1=true ∧ m.testBit 3=true ∧ m.testBit 5=true) ∧
    ¬(m.testBit 2=true ∧ m.testBit 4=true ∧ m.testBit 5=true)
  let rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length
  ∀ (k:Fin 4) (L:List Nat),L.length=7→L.Pairwise (·≤·)→(∀ r∈L,r<16)→
    (∀ i:Fin 5,rowCount L i=d7W k i)→
    ∀ m:Fin 64,d6OK m.val→
    (∀ i j:Fin 4,i<j→ d7ExtEdge m.val i j=true→∀ r∈L,¬(r.testBit i.val=true ∧ r.testBit j.val=true)) →
    (∀ i j:Fin 4,i<j→ d7W k ⟨i.val,by omega⟩=1→d7W k ⟨j.val,by omega⟩=1→
      ∀ r∈L,¬(r.testBit i.val=true ∧ r.testBit j.val=true)) →
    (2≤k.val→∃ r∈L,∃ i j:Fin 4,i<j ∧ r.testBit i.val=true ∧ r.testBit j.val=true) →
    ∃ f:Fin 10↪Fin 11,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→d7Edge L m.val (f i) (f j)=false

set_option maxHeartbeats 1000000 in
theorem packed_d7Single (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (S:Finset (Fin 18)) (hS:S.card=7) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤7)
    (x:Fin 4↪Fin 18) (hx:∀ i,x i∉S)
    (i j:Fin 4) (hij:i<j) (hi:(S.filter (P.Adj (x i))).card=1)
    (hj:(S.filter (P.Adj (x j))).card=1)
    (u:Fin 18) (hu:u∈S) (hiu:P.Adj (x i) u) (hju:P.Adj (x j) u):False:=by
  classical
  have hfi:(S.filter (P.Adj (x i)))={u}:=by
    obtain ⟨v,hv⟩:=card_eq_one.mp hi
    have hmem:u∈S.filter (P.Adj (x i)):=mem_filter.mpr ⟨hu,hiu⟩
    rw [hv] at hmem
    rw [hv,mem_singleton.mp hmem]
  have hfj:(S.filter (P.Adj (x j)))={u}:=by
    obtain ⟨v,hv⟩:=card_eq_one.mp hj
    have hmem:u∈S.filter (P.Adj (x j)):=mem_filter.mpr ⟨hu,hju⟩
    rw [hv] at hmem
    rw [hv,mem_singleton.mp hmem]
  let T:=S.erase u
  let A:Finset (Fin 18):=insert (x i) (insert (x j) T)
  have hxi:x i∉T:=fun h=>hx i (mem_erase.mp h).2
  have hxj:x j∉T:=fun h=>hx j (mem_erase.mp h).2
  have hne:x i≠x j:=x.injective.ne hij.ne
  have hnot:x i∉insert (x j) T:=by simp [hne,hxi]
  have hA:A.card=8:=by rw [show A=insert (x i) (insert (x j) T) from rfl,card_insert_of_notMem hnot,card_insert_of_notMem hxj,show T=S.erase u from rfl,card_erase_of_mem hu,hS]
  have hno (a:Fin 18) (ha:a∈T):¬P.Adj (x i) a:=fun h=>by
    have hh:a∈S.filter (P.Adj (x i)):=mem_filter.mpr ⟨(mem_erase.mp ha).2,h⟩
    rw [hfi] at hh
    exact (mem_erase.mp ha).1 (mem_singleton.mp hh)
  have hno' (a:Fin 18) (ha:a∈T):¬P.Adj (x j) a:=fun h=>by
    have hh:a∈S.filter (P.Adj (x j)):=mem_filter.mpr ⟨(mem_erase.mp ha).2,h⟩
    rw [hfj] at hh
    exact (mem_erase.mp ha).1 (mem_singleton.mp hh)
  have hIJ:¬P.Adj (x i) (x j):=fun h=>P.isIndepSet_neighborSet_of_triangleFree ht u hiu.symm hju.symm hne h
  have hAI:P.IsIndepSet (A:Set (Fin 18)):=by
    intro a ha b hb hab had
    change a∈insert (x i) (insert (x j) T) at ha
    change b∈insert (x i) (insert (x j) T) at hb
    simp only [mem_insert] at ha hb
    rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb
    all_goals first | exact hab rfl | exact hIJ had | exact hIJ had.symm |
      exact hno _ hb had | exact hno _ ha had.symm | exact hno' _ hb had | exact hno' _ ha had.symm |
      exact hI (mem_erase.mp ha).2 (mem_erase.mp hb).2 hab had
  have hh:=hα A hAI
  omega

set_option maxHeartbeats 1500000 in
theorem packed_d7Model (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (L:List Nat) (s:Fin 7↪Fin 18) (x:Fin 4↪Fin 18)
    (hsS:∀ i,s i∈S) (hgdis:∀ i j,s i≠x j) (m:Fin 64)
    (hLget:∀ a:Fin 7,∀ b:Fin 4,(L[a.val]?.getD 0).testBit b.val=decide (P.Adj (s a) (x b)))
    (hExt:∀ i j:Fin 4,
      (let a:=min i.val j.val
       let b:=max i.val j.val
       decide (a<b) && m.val.testBit (b*(b-1)/2+a))=true↔P.Adj (x i) (x j)) :
    ∀ i j:Fin 11,P.Adj (Fin.append s x i) (Fin.append s x j)→
      (let a:=min i.val j.val
       let b:=max i.val j.val
       if a<7 then if b<7 then false else (L[a]?.getD 0).testBit (b-7)
       else decide (a<b) && m.val.testBit ((b-7)*(b-8)/2+a-7))=true := by
  classical
  let d7Edge (L:List Nat) (m:Nat) (i j:Fin 11):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<7 then if b<7 then false else (L[a]?.getD 0).testBit (b-7)
    else decide (a<b) && m.testBit ((b-7)*(b-8)/2+a-7)
  let g:Fin 11↪Fin 18:=⟨Fin.append s x,Fin.append_injective_iff.mpr ⟨s.injective,x.injective,hgdis⟩⟩
  have hmodelLT (i j:Fin 11) (hij:i<j) (had:P.Adj (g i) (g j)):d7Edge L m.val i j=true:=by
    have hi:i.val<j.val:=hij
    unfold d7Edge
    simp only [min_eq_left hi.le,max_eq_right hi.le]
    by_cases h7:i.val<7
    · simp only [if_pos h7]
      let a:Fin 7:=⟨i.val,h7⟩
      have hie:i=Fin.castAdd 4 a:=Fin.ext rfl
      by_cases hj7:j.val<7
      · simp only [if_pos hj7,Bool.false_eq_true]
        let b:Fin 7:=⟨j.val,hj7⟩
        have hje:j=Fin.castAdd 4 b:=Fin.ext rfl
        rw [hie,hje] at had
        have hh:P.Adj (s a) (s b):=by simpa [g] using had
        exact hI (hsS a) (hsS b) hh.ne hh
      · simp only [if_neg hj7]
        let b:Fin 4:=⟨j.val-7,by omega⟩
        have hje:j=Fin.natAdd 7 b:=Fin.ext (by dsimp [b];omega)
        rw [hie,hje] at had
        have hh:P.Adj (s a) (x b):=by simpa [g] using had
        exact (hLget a b).trans (decide_eq_true hh)
    · simp only [if_neg h7,decide_eq_true hi,true_and]
      let a:Fin 4:=⟨i.val-7,by omega⟩
      let b:Fin 4:=⟨j.val-7,by omega⟩
      have hie:i=Fin.natAdd 7 a:=Fin.ext (by dsimp [a];omega)
      have hje:j=Fin.natAdd 7 b:=Fin.ext (by dsimp [b];omega)
      rw [hie,hje] at had
      have hh:P.Adj (x a) (x b):=by simpa [g] using had
      have hlt:a.val<b.val:=by dsimp [a,b];omega
      have H:=(hExt a b).mpr hh
      simp only [min_eq_left hlt.le,max_eq_right hlt.le,decide_eq_true hlt,true_and] at H
      have heq:(j.val-7)*(j.val-8)/2+i.val-7=b.val*(b.val-1)/2+a.val:=by
        change (j.val-7)*(j.val-8)/2+i.val-7=(j.val-7)*(j.val-7-1)/2+(i.val-7)
        rw [show j.val-7-1=j.val-8 by omega]
        omega
      change m.val.testBit ((j.val-7)*(j.val-8)/2+i.val-7)=true
      rw [heq]
      exact H
  have hmodel (i j:Fin 11) (had:P.Adj (g i) (g j)):d7Edge L m.val i j=true:=by
    rcases lt_trichotomy i j with h|h|h
    · exact hmodelLT i j h had
    · subst j;exact (P.irrefl had).elim
    · have hh:=hmodelLT j i h had.symm
      simpa only [d7Edge,min_comm,max_comm] using hh
  exact hmodel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem packed_d7Actual (hcert:H3) (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (S:Finset (Fin 18)) (hS:S.card=7) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤7)
    (x:Fin 4↪Fin 18) (hx:∀ i,x i∉S) (k:Fin 4)
    (hw:∀ i:Fin 4,(S.filter (P.Adj (x i))).card=![![1,1,1,1,0],![1,1,1,2,0],![1,1,1,3,0],![1,1,2,2,0]] k ⟨i.val,by omega⟩)
    (hover:2≤k.val→∃ u∈S,∃ i j:Fin 4,i<j ∧ P.Adj (x i) u ∧ P.Adj (x j) u):
    ∃ f:Fin 10↪Fin 18,∀ i j,i<j→
      (72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j):=by
  classical
  let d7W (k:Fin 4):Fin 5→Nat:=
    ![![1,1,1,1,0],![1,1,1,2,0],![1,1,1,3,0],![1,1,2,2,0]] k
  let d7ExtEdge (m:Nat) (i j:Fin 4):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    decide (a<b) && m.testBit (b*(b-1)/2+a)
  let d7Edge (L:List Nat) (m:Nat) (i j:Fin 11):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<7 then if b<7 then false else (L[a]?.getD 0).testBit (b-7)
    else decide (a<b) && m.testBit ((b-7)*(b-8)/2+a-7)
  let d6OK (m:Nat):Prop:=
    ¬(m.testBit 0=true ∧ m.testBit 1=true ∧ m.testBit 2=true) ∧
    ¬(m.testBit 0=true ∧ m.testBit 3=true ∧ m.testBit 4=true) ∧
    ¬(m.testBit 1=true ∧ m.testBit 3=true ∧ m.testBit 5=true) ∧
    ¬(m.testBit 2=true ∧ m.testBit 4=true ∧ m.testBit 5=true)
  let rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length
  let d6Tag (p:Fin 6→Bool):Nat:=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
    (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
  have d6TagLt : ∀ p:Fin 6→Bool,d6Tag p<64:=by decide +revert
  have d6TagBit : ∀ (p:Fin 6→Bool) (i:Fin 6),(d6Tag p).testBit i.val=p i:=by decide +revert
  let d7Tag (p:Fin 4→Bool):Nat:=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)
  have d7TagLt : ∀ p:Fin 4→Bool,d7Tag p<16:=by decide +revert
  have d7TagBit : ∀ (p:Fin 4→Bool) (i:Fin 4),(d7Tag p).testBit i.val=p i:=by decide +revert
  have d7Tag4 : ∀ p:Fin 4→Bool,(d7Tag p).testBit 4=false:=by decide +revert
  change ∀ i:Fin 4,(S.filter (P.Adj (x i))).card=d7W k ⟨i.val,by omega⟩ at hw
  let code (u:Fin 18):Nat:=d7Tag (fun i=>decide (P.Adj u (x i)))
  let l:=S.toList.mergeSort (fun a b=>decide (code a≤code b))
  let L:=l.map code
  have hp:l.Perm S.toList:=List.mergeSort_perm _ _
  have hl:l.length=7:=hp.length_eq.trans (by simp [hS])
  have hnL:l.Nodup:=hp.nodup_iff.mpr S.nodup_toList
  have hs (u:Fin 18):u∈l↔u∈S:=hp.mem_iff.trans Finset.mem_toList
  have hlen:L.length=7:=by simp [L,hl]
  have hsort:L.Pairwise (·≤·):=by
    apply List.pairwise_map.mpr
    apply (List.pairwise_mergeSort
      (le:=fun a b:Fin 18=>decide (code a≤code b))
      (fun a b c hab hbc=>decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b=>by rcases le_total (code a) (code b) with h|h <;> simp [h]) _).imp
    exact fun h=>of_decide_eq_true h
  have hbit (u:Fin 18) (i:Fin 4):(code u).testBit i.val=decide (P.Adj u (x i)):=d7TagBit (fun j=>decide (P.Adj u (x j))) i
  have hhi:∀ r∈L,r<16:=by
    intro r hr
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hr
    have hh:=d7TagLt (fun i=>decide (P.Adj u (x i)))
    exact hh
  have hbal (i:Fin 4):rowCount L ⟨i.val,by omega⟩=(S.filter (P.Adj (x i))).card:=by
    unfold rowCount L
    rw [List.filter_map,List.length_map]
    have he':(fun u=> (code u).testBit i.val)=(fun u=>decide (P.Adj (x i) u)):=by
      funext u
      rw [hbit,P.adj_comm]
    change (l.filter (fun u=>(code u).testBit i.val)).length=(S.filter (P.Adj (x i))).card
    rw [he',(hp.filter _).length_eq]
    have heq:(S.toList.filter (fun u=>decide (P.Adj (x i) u))).toFinset=S.filter (P.Adj (x i)):=by ext u;simp
    rw [←heq,List.toFinset_card_of_nodup ((S.nodup_toList).filter _)]
  have hbal4:rowCount L 4=0:=by
    unfold rowCount L
    rw [List.filter_map,List.length_map]
    have he':(fun u=> (code u).testBit 4)=(fun _=>false):=funext fun u=>d7Tag4 (fun i=>decide (P.Adj u (x i)))
    change (l.filter (fun u=>(code u).testBit 4)).length=0
    rw [he']
    simp
  have hw4:d7W k 4=0:=by fin_cases k <;> rfl
  have hc:∀ i:Fin 5,rowCount L i=d7W k i:=by
    intro i
    by_cases hi:i.val<4
    · let j:Fin 4:=⟨i.val,hi⟩
      exact (hbal j).trans (hw j)
    · have he:i=4:=Fin.ext (by omega)
      rw [he,hbal4,hw4]
  let s:Fin 7↪Fin 18:=⟨fun i=>l[i.val]'(by rw [hl];exact i.isLt),fun i j he=>Fin.ext ((List.Nodup.getElem_inj_iff hnL).mp he)⟩
  have hsS (i:Fin 7):s i∈S:=(hs _).mp (List.getElem_mem _)
  have hgdis (i:Fin 7) (j:Fin 4):s i≠x j:=fun he=>hx j (he ▸ hsS i)
  let g:Fin 11↪Fin 18:=⟨Fin.append s x,Fin.append_injective_iff.mpr ⟨s.injective,x.injective,hgdis⟩⟩
  let p:Fin 6→Bool:=![decide (P.Adj (x 0) (x 1)),decide (P.Adj (x 0) (x 2)),
    decide (P.Adj (x 1) (x 2)),decide (P.Adj (x 0) (x 3)),
    decide (P.Adj (x 1) (x 3)),decide (P.Adj (x 2) (x 3))]
  let m:Fin 64:=⟨d6Tag p,d6TagLt p⟩
  have hbitm (i:Fin 6):m.val.testBit i.val=p i:=d6TagBit p i
  have b0:m.val.testBit 0=p 0:=hbitm 0
  have b1:m.val.testBit 1=p 1:=hbitm 1
  have b2:m.val.testBit 2=p 2:=hbitm 2
  have b3:m.val.testBit 3=p 3:=hbitm 3
  have b4:m.val.testBit 4=p 4:=hbitm 4
  have b5:m.val.testBit 5=p 5:=hbitm 5
  have htri (i j k:Fin 4) (hne:j≠k) (hij:P.Adj (x i) (x j))
      (hik:P.Adj (x i) (x k)) (hjk:P.Adj (x j) (x k)):False:=
    P.isIndepSet_neighborSet_of_triangleFree ht _ hij hik (x.injective.ne hne) hjk
  have hm:d6OK m.val:=by
    unfold d6OK
    rw [b0,b1,b2,b3,b4,b5]
    dsimp [p]
    simp only [decide_eq_true_eq]
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨a,b,c⟩;exact htri 0 1 2 (by decide) a b c
    · rintro ⟨a,b,c⟩;exact htri 0 1 3 (by decide) a b c
    · rintro ⟨a,b,c⟩;exact htri 0 2 3 (by decide) a b c
    · rintro ⟨a,b,c⟩;exact htri 1 2 3 (by decide) a b c
  have hExt (i j:Fin 4):d7ExtEdge m.val i j=true↔P.Adj (x i) (x j):=by
    fin_cases i <;> fin_cases j
    all_goals first
      | (change false=true↔_; simp)
      | (change m.val.testBit 0=true↔_; rw [b0];simp [p,P.adj_comm])
      | (change m.val.testBit 1=true↔_; rw [b1];simp [p,P.adj_comm])
      | (change m.val.testBit 2=true↔_; rw [b2];simp [p,P.adj_comm])
      | (change m.val.testBit 3=true↔_; rw [b3];simp [p,P.adj_comm])
      | (change m.val.testBit 4=true↔_; rw [b4];simp [p,P.adj_comm])
      | (change m.val.testBit 5=true↔_; rw [b5];simp [p,P.adj_comm])
    all_goals exact P.adj_comm _ _
  have hsingle (i j:Fin 4) (hij:i<j) (hi:d7W k ⟨i.val,by omega⟩=1) (hj:d7W k ⟨j.val,by omega⟩=1)
      (u:Fin 18) (hu:u∈S) (hiu:P.Adj (x i) u) (hju:P.Adj (x j) u):False:=
    packed_d7Single P ht S hS hI hα x hx i j hij ((hw i).trans hi) ((hw j).trans hj) u hu hiu hju
  have hv :
    (∀ i j:Fin 4,i<j→ d7ExtEdge m.val i j=true→∀ r∈L,¬(r.testBit i.val=true ∧ r.testBit j.val=true)) ∧
    (∀ i j:Fin 4,i<j→ d7W k ⟨i.val,by omega⟩=1→d7W k ⟨j.val,by omega⟩=1→
      ∀ r∈L,¬(r.testBit i.val=true ∧ r.testBit j.val=true)) ∧
    (2≤k.val→∃ r∈L,∃ i j:Fin 4,i<j ∧ r.testBit i.val=true ∧ r.testBit j.val=true):=by
    refine ⟨?_,?_,?_⟩
    · intro i j hij he r hr hboth
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hr
      rw [hbit,hbit] at hboth
      exact P.isIndepSet_neighborSet_of_triangleFree ht u (of_decide_eq_true hboth.1) (of_decide_eq_true hboth.2) (x.injective.ne hij.ne) ((hExt _ _).mp he)
    · intro i j hij hi hj r hr hboth
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hr
      rw [hbit,hbit] at hboth
      exact hsingle i j hij hi hj u ((hs u).mp hu) (of_decide_eq_true hboth.1).symm (of_decide_eq_true hboth.2).symm
    · intro hk
      obtain ⟨u,hu,i,j,hij,hi,hj⟩:=hover hk
      exact ⟨code u,List.mem_map.mpr ⟨u,(hs u).mpr hu,rfl⟩,i,j,hij,by rw [hbit];exact decide_eq_true hi.symm,by rw [hbit];exact decide_eq_true hj.symm⟩
  have hLget (a:Fin 7) (b:Fin 4):(L[a.val]?.getD 0).testBit b.val=decide (P.Adj (s a) (x b)):=by
    have hget:(L[a.val]?.getD 0)=code (s a):=by
      rw [List.getElem?_eq_getElem (by omega : a.val<L.length)]
      simp [L,s]
      rfl
    rw [hget]
    exact hbit (s a) b
  have hmodel (i j:Fin 11) (had:P.Adj (g i) (g j)):d7Edge L m.val i j=true:=
    packed_d7Model P S hI L s x hsS hgdis m hLget hExt i j had
  obtain ⟨c,hc'⟩:=hcert k L hlen hsort hhi hc m hm hv.1 hv.2.1 hv.2.2
  refine ⟨c.trans g,?_⟩
  intro i j hij hh had
  exact Bool.noConfusion ((hmodel _ _ had).symm.trans (hc' i j hij hh))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 P hm hn hα h7 hE
  by_cases he : ∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18)) ∧
    2≤((univ\S).filter fun x=>(S.filter (P.Adj x)).card=1).card
  · exact (h2 P hm hn hα h7 hE he (fun S hS hI x hx k hw hover=>hn (packed_d7Actual h3 P hm.1 S hS hI hα x hx k hw hover))).elim
  · exact (h1 P hm hn hα h7 hE (fun S hS hI=>by
      by_contra! h
      exact he ⟨S,hS,hI,by omega⟩)).elim

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1
