import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Overlapping double attachments form a C4 or P5 carrier separated from
a five- or four-vertex independent set. Every nonembedding extension must
meet a common intersection gate, so nine remaining vertices would be
independent. The finite normal-form and map claim is separated from transport. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
def H1 : Prop :=
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))) →
  47 ≤ Nat.card P.edgeSet →
  (∀ S:Finset (Fin 18),S.card=7→P.IsIndepSet (S:Set (Fin 18))→
    ((univ\S).filter fun x=>(S.filter (P.Adj x)).card=1).card≤1) →
  (∀ S:Finset (Fin 18),S.card=7→P.IsIndepSet (S:Set (Fin 18))→
    ∀ x:Fin 2↪Fin 18,(∀ i,x i∉S)→
      (∀ i,(S.filter (P.Adj (x i))).card=2)→
      ¬∃ u∈S,P.Adj (x 0) u ∧ P.Adj (x 1) u) →
  (∀ S:Finset (Fin 18),S.card=7→P.IsIndepSet (S:Set (Fin 18))→
    ((univ\S).filter fun x=>(S.filter (P.Adj x)).card=2).card≤1) →
  False

def H2 : Prop :=
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))) →
  47 ≤ Nat.card P.edgeSet →
  (∀ S:Finset (Fin 18),S.card=7→P.IsIndepSet (S:Set (Fin 18))→
    ((univ\S).filter fun x=>(S.filter (P.Adj x)).card=1).card≤1) →
  (∀ S:Finset (Fin 18),S.card=7→P.IsIndepSet (S:Set (Fin 18))→
    ∀ x:Fin 2↪Fin 18,(∀ i,x i∉S)→
      (∀ i,(S.filter (P.Adj (x i))).card=2)→
      ¬∃ u∈S,P.Adj (x 0) u ∧ P.Adj (x 1) u) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18)) ∧
    2≤((univ\S).filter fun x=>(S.filter (P.Adj x)).card=2).card) →
  False

def H3 : Prop :=
  let dcBase (k:Fin 2) (i j:Fin 9):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if k=0 then decide ((a=5∨a=6)∧(b=7∨b=8))
    else decide ((a=4∨a=5)∧b=7 ∨ (a=5∨a=6)∧b=8)
  let dcValid (k:Fin 2) (t:Nat):Bool:=
    decide (∀ i j:Fin 9,i<j→dcBase k i j=true→¬(t.testBit i.val=true ∧ t.testBit j.val=true))
  let dcWeight (k:Fin 2) (t:Nat):Nat:=((List.finRange 5).filter fun i=>decide (i.val<5-k.val) && t.testBit i.val).length
  let dcGate (k:Fin 2) (t:Nat):Bool:=
    decide (3≤dcWeight k t ∨ k=1 ∧ dcWeight k t=2 ∧ t.testBit 4=true)
  let dcEdge (k:Fin 2) (t:Nat) (i j:Fin 10):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if b=9 then decide (a<9) && t.testBit a
    else dcBase k (Fin.ofNat 9 a) (Fin.ofNat 9 b)
  let rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length
  let dcRows (k:Fin 2):List Nat:=if k=0 then [0,0,0,0,0,3,3] else [0,0,0,0,1,2,3]
  ∀ L:List Nat,L.length=7→L.Pairwise (·≤·)→(∀ r∈L,r<4)→
    (∀ i:Fin 5,rowCount L i=(![2,2,0,0,0]:Fin 5→Nat) i)→
    (L.any fun r=>r.testBit 0 && r.testBit 1)=true→
    ∃ k:Fin 2,L=dcRows k ∧
      ∀ t:Fin 512,dcValid k t.val=true→dcGate k t.val=false→
      ∃ f:Fin 10↪Fin 10,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→dcEdge k t.val (f i) (f j)=false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem packed_dcClosure (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤7)
    (k:Fin 2) (g:Fin 9↪Fin 18)
    (hbase:
      let dcBase (k:Fin 2) (i j:Fin 9):Bool:=
        let a:=min i.val j.val
        let b:=max i.val j.val
        if k=0 then decide ((a=5∨a=6)∧(b=7∨b=8))
        else decide ((a=4∨a=5)∧b=7 ∨ (a=5∨a=6)∧b=8)
      ∀ i j:Fin 9,i<j→(P.Adj (g i) (g j)↔dcBase k i j=true))
    (hcert: 
      let dcBase (k:Fin 2) (i j:Fin 9):Bool:=
        let a:=min i.val j.val
        let b:=max i.val j.val
        if k=0 then decide ((a=5∨a=6)∧(b=7∨b=8))
        else decide ((a=4∨a=5)∧b=7 ∨ (a=5∨a=6)∧b=8)
      let dcValid (k:Fin 2) (t:Nat):Bool:=
        decide (∀ i j:Fin 9,i<j→dcBase k i j=true→¬(t.testBit i.val=true ∧ t.testBit j.val=true))
      let dcWeight (k:Fin 2) (t:Nat):Nat:=((List.finRange 5).filter fun i=>decide (i.val<5-k.val) && t.testBit i.val).length
      let dcGate (k:Fin 2) (t:Nat):Bool:=
        decide (3≤dcWeight k t ∨ k=1 ∧ dcWeight k t=2 ∧ t.testBit 4=true)
      let dcEdge (k:Fin 2) (t:Nat) (i j:Fin 10):Bool:=
        let a:=min i.val j.val
        let b:=max i.val j.val
        if b=9 then decide (a<9) && t.testBit a
        else dcBase k (Fin.ofNat 9 a) (Fin.ofNat 9 b)
      ∀ t:Fin 512,dcValid k t.val=true→dcGate k t.val=false→
            ∃ f:Fin 10↪Fin 10,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→dcEdge k t.val (f i) (f j)=false
) : False:=by
  classical
  let dcBase (k:Fin 2) (i j:Fin 9):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if k=0 then decide ((a=5∨a=6)∧(b=7∨b=8))
    else decide ((a=4∨a=5)∧b=7 ∨ (a=5∨a=6)∧b=8)
  let dcValid (k:Fin 2) (t:Nat):Bool:=
    decide (∀ i j:Fin 9,i<j→dcBase k i j=true→¬(t.testBit i.val=true ∧ t.testBit j.val=true))
  let dcWeight (k:Fin 2) (t:Nat):Nat:=((List.finRange 5).filter fun i=>decide (i.val<5-k.val) && t.testBit i.val).length
  let dcGate (k:Fin 2) (t:Nat):Bool:=
    decide (3≤dcWeight k t ∨ k=1 ∧ dcWeight k t=2 ∧ t.testBit 4=true)
  let dcEdge (k:Fin 2) (t:Nat) (i j:Fin 10):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if b=9 then decide (a<9) && t.testBit a
    else dcBase k (Fin.ofNat 9 a) (Fin.ofNat 9 b)
  let carrierTag5 (p:Fin 5→Bool):Nat:=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
    (if p 3 then 8 else 0)+(if p 4 then 16 else 0)
  let d7Tag (p:Fin 4→Bool):Nat:=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)
  let dcTag9 (p:Fin 9→Bool):Nat:=
    carrierTag5 (fun i=>p (Fin.castAdd 4 i))+
      32*d7Tag (fun i=>p (Fin.natAdd 5 i))
  have dcTag9Lt : ∀ p:Fin 9→Bool,dcTag9 p<512:=by decide +revert
  have dcTag9Bit : ∀ (p:Fin 9→Bool) (i:Fin 9),(dcTag9 p).testBit i.val=p i:=by decide +revert
  have dcGateCut : ∀ k:Fin 2,∀ p:Fin 9→Bool,
    dcGate k (dcTag9 p)=dcGate k (carrierTag5 (fun i=>p (Fin.castAdd 4 i))) :=by decide +revert
  have dcGateMeet : ∀ k:Fin 2,∀ p q:Fin 5→Bool,
      dcGate k (carrierTag5 p)=true→dcGate k (carrierTag5 q)=true→
      ∃ i,p i=true∧q i=true:=by decide +revert
  change ∀ i j:Fin 9,i<j→(P.Adj (g i) (g j)↔dcBase k i j=true) at hbase
  change ∀ t:Fin 512,dcValid k t.val=true→dcGate k t.val=false→
          ∃ f:Fin 10↪Fin 10,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→dcEdge k t.val (f i) (f j)=false at hcert
  have dcLocal (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (g:Fin 9↪Fin 18)
      (hbase:∀ i j:Fin 9,i<j→(P.Adj (g i) (g j)↔dcBase k i j=true))
      (z:Fin 18) (hz:∀ i:Fin 9,g i≠z)
      (hgate:dcGate k (dcTag9 (fun i=>decide (P.Adj (g i) z)))=false):
      ∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j):=by
    classical
    let p:Fin 9→Bool:=fun i=>decide (P.Adj (g i) z)
    let t:Fin 512:=⟨dcTag9 p,dcTag9Lt p⟩
    have hb (i:Fin 9):t.val.testBit i.val=p i:=dcTag9Bit p i
    have ht':dcValid k t.val=true:=by
      unfold dcValid
      simp only [decide_eq_true_eq]
      intro i j hij had
      rintro ⟨hi,hj⟩
      rw [hb] at hi hj
      exact P.isIndepSet_neighborSet_of_triangleFree ht z (of_decide_eq_true hi).symm (of_decide_eq_true hj).symm (g.injective.ne hij.ne) ((hbase _ _ hij).mpr had)
    let G:Fin 10↪Fin 18:=⟨Fin.append g (fun _ : Fin 1=>z),
      Fin.append_injective_iff.mpr ⟨g.injective,fun _ _ _=>Subsingleton.elim _ _,fun i _=>hz i⟩⟩
    have hg (i:Fin 9):G (Fin.castAdd 1 i)=g i:=by
      change Fin.append g (fun _ : Fin 1=>z) (Fin.castAdd 1 i)=g i
      exact Fin.append_left _ _ _
    have hgz:G 9=z:=by
      change Fin.append g (fun _ : Fin 1=>z) (Fin.natAdd 9 (0:Fin 1))=z
      exact Fin.append_right _ _ _
    have hmodelLT (i j:Fin 10) (hij:i<j) (had:P.Adj (G i) (G j)):dcEdge k t.val i j=true:=by
      have hi:i.val<j.val:=hij
      unfold dcEdge
      simp only [min_eq_left hi.le,max_eq_right hi.le]
      have hi9:i.val<9:=by omega
      let a:Fin 9:=⟨i.val,hi9⟩
      have hie:i=Fin.castAdd 1 a:=Fin.ext rfl
      by_cases hj:j.val=9
      · simp only [if_pos hj,decide_eq_true hi9,true_and]
        have hje:j=9:=Fin.ext hj
        have H:P.Adj (g a) z:=by simpa only [hie,hje,hg,hgz] using had
        exact (hb a).trans (decide_eq_true H)
      · simp only [if_neg hj]
        let b:Fin 9:=⟨j.val,by omega⟩
        have hje:j=Fin.castAdd 1 b:=Fin.ext rfl
        have H:P.Adj (g a) (g b):=by simpa only [hie,hje,hg] using had
        have he1:Fin.ofNat 9 i.val=a:=Fin.ext (Nat.mod_eq_of_lt hi9)
        have he2:Fin.ofNat 9 j.val=b:=Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [he1,he2]
        exact (hbase a b hij).mp H
    have hmodel (i j:Fin 10) (had:P.Adj (G i) (G j)):dcEdge k t.val i j=true:=by
      rcases lt_trichotomy i j with h|h|h
      · exact hmodelLT i j h had
      · subst j;exact (P.irrefl had).elim
      · have hh:=hmodelLT j i h had.symm
        simpa only [dcEdge,min_comm,max_comm] using hh
    obtain ⟨c,hc⟩:=hcert t ht' hgate
    refine ⟨c.trans G,?_⟩
    intro i j hij hh had
    exact Bool.noConfusion ((hmodel _ _ had).symm.trans (hc i j hij hh))
  let A:Finset (Fin 18):=univ.map g
  let R:=univ\A
  have hA:A.card=9:=by simp [A]
  have hR:R.card=9:=by rw [show R=univ\A from rfl,card_sdiff_of_subset (subset_univ _),card_univ,hA];rfl
  have H (z:Fin 18) (hz:z∈R):
      dcGate k (carrierTag5 (fun i=>decide (P.Adj (g (Fin.castAdd 4 i)) z)))=true:=by
    have hzd (i:Fin 9):g i≠z:=fun h=>(mem_sdiff.mp hz).2 (mem_map.mpr ⟨i,mem_univ _,h⟩)
    rw [←dcGateCut k (fun i=>decide (P.Adj (g i) z))]
    by_contra! hh
    exact hn (dcLocal P ht g hbase z hzd (Bool.eq_false_of_not_eq_true hh))
  have hI:P.IsIndepSet (R:Set (Fin 18)):=by
    intro z hz w hw hne had
    obtain ⟨i,hi,hj⟩:=dcGateMeet k (fun i=>decide (P.Adj (g (Fin.castAdd 4 i)) z))
      (fun i=>decide (P.Adj (g (Fin.castAdd 4 i)) w)) (H z hz) (H w hw)
    exact P.isIndepSet_neighborSet_of_triangleFree ht (g (Fin.castAdd 4 i)) (of_decide_eq_true hi) (of_decide_eq_true hj) hne had
  have hb:=hα R hI
  omega


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem packed_dcDoubleGate (hcert:H3) (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤7)
    (S:Finset (Fin 18)) (hS:S.card=7) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (x:Fin 2↪Fin 18) (hx:∀ i,x i∉S)
    (hw:∀ i:Fin 2,(S.filter (P.Adj (x i))).card=2)
    (hover:∃ u∈S,P.Adj (x 0) u ∧ P.Adj (x 1) u):
    False:=by
  classical
  let dcTag2 (p:Fin 2→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)
  have dcTag2Lt : ∀ p:Fin 2→Bool,dcTag2 p<4:=by decide +revert
  have dcTag2Bit : ∀ (p:Fin 2→Bool) (i:Fin 2),(dcTag2 p).testBit i.val=p i:=by decide +revert
  have dcTag2High : ∀ (p:Fin 2→Bool) (i:Fin 5),(2 : Nat) ≤ i.val→(dcTag2 p).testBit i.val=false:=by decide +revert
  let dcRows (k:Fin 2):List Nat:=if k=0 then [0,0,0,0,0,3,3] else [0,0,0,0,1,2,3]
  let dcReindex (k:Fin 2):Fin 7≃Fin 7:=if k=0 then Equiv.refl _ else Equiv.swap 5 6
  let dcBase (k:Fin 2) (i j:Fin 9):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if k=0 then decide ((a=5∨a=6)∧(b=7∨b=8))
    else decide ((a=4∨a=5)∧b=7 ∨ (a=5∨a=6)∧b=8)
  let rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length
  have dcRowsBit : ∀ k:Fin 2,∀ i:Fin 7,∀ j:Fin 2,
    ((dcRows k)[(dcReindex k i).val]?.getD 0).testBit j.val=
      dcBase k (Fin.castAdd 2 i) (Fin.natAdd 7 j):=by decide +revert
  have dcBaseLow : ∀ k:Fin 2,∀ i j:Fin 7,dcBase k (Fin.castAdd 2 i) (Fin.castAdd 2 j)=false:=by decide +revert
  have dcBaseHigh : ∀ k:Fin 2,∀ i j:Fin 2,dcBase k (Fin.natAdd 7 i) (Fin.natAdd 7 j)=false:=by decide +revert
  let code (u:Fin 18):Nat:=dcTag2 (fun i=>decide (P.Adj u (x i)))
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
  have hbit (u:Fin 18) (i:Fin 2):(code u).testBit i.val=decide (P.Adj u (x i)):=dcTag2Bit (fun j=>decide (P.Adj u (x j))) i
  have hhi:∀ r∈L,r<4:=by
    intro r hr
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hr
    exact dcTag2Lt (fun j=>decide (P.Adj u (x j)))
  have hbal (i:Fin 2):rowCount L ⟨i.val,by omega⟩=(S.filter (P.Adj (x i))).card:=by
    unfold rowCount L
    rw [List.filter_map,List.length_map]
    have he':(fun u=> (code u).testBit i.val)=(fun u=>decide (P.Adj (x i) u)):=by
      funext u
      rw [hbit,P.adj_comm]
    change (l.filter (fun u=>(code u).testBit i.val)).length=(S.filter (P.Adj (x i))).card
    rw [he',(hp.filter _).length_eq]
    have heq:(S.toList.filter (fun u=>decide (P.Adj (x i) u))).toFinset=S.filter (P.Adj (x i)):=by ext u;simp
    rw [←heq,List.toFinset_card_of_nodup ((S.nodup_toList).filter _)]
  have hbalHi (i:Fin 5) (hi:(2 : Nat) ≤ i.val):rowCount L i=0:=by
    unfold rowCount L
    rw [List.filter_map,List.length_map]
    have he':(fun u=> (code u).testBit i.val)=(fun _=>false):=funext fun u=>dcTag2High (fun j=>decide (P.Adj u (x j))) i hi
    change (l.filter (fun u=>(code u).testBit i.val)).length=0
    rw [he'];simp
  have hc:∀ i:Fin 5,rowCount L i=(![2,2,0,0,0]:Fin 5→Nat) i:=by
    intro i
    fin_cases i
    · exact (hbal 0).trans (hw 0)
    · exact (hbal 1).trans (hw 1)
    · exact hbalHi 2 (by decide)
    · exact hbalHi 3 (by decide)
    · exact hbalHi 4 (by decide)
  obtain ⟨u,hu,hu0,hu1⟩:=hover
  have hAny:(L.any fun r=>r.testBit 0 && r.testBit 1)=true:=by
    apply List.any_eq_true.mpr
    refine ⟨code u,List.mem_map.mpr ⟨u,(hs u).mpr hu,rfl⟩,?_⟩
    have h0:(code u).testBit (0:Fin 2).val=true:=(hbit u 0).trans (decide_eq_true hu0.symm)
    have h1:(code u).testBit (1:Fin 2).val=true:=(hbit u 1).trans (decide_eq_true hu1.symm)
    exact Bool.and_eq_true_iff.mpr ⟨h0,h1⟩
  obtain ⟨k,hk,hfinite⟩:=hcert L hlen hsort hhi hc hAny
  change L=dcRows k at hk
  let s:Fin 7↪Fin 18:=⟨fun i=>l[i.val]'(by rw [hl];exact i.isLt),fun i j he=>Fin.ext ((List.Nodup.getElem_inj_iff hnL).mp he)⟩
  let r:Fin 7≃Fin 7:=dcReindex k
  let s':Fin 7↪Fin 18:=r.toEmbedding.trans s
  have hsS (i:Fin 7):s' i∈S:=(hs _).mp (List.getElem_mem _)
  have hgdis (i:Fin 7) (j:Fin 2):s' i≠x j:=fun he=>hx j (he ▸ hsS i)
  let g:Fin 9↪Fin 18:=⟨Fin.append s' x,Fin.append_injective_iff.mpr ⟨s'.injective,x.injective,hgdis⟩⟩
  have hgS (i:Fin 7):g (Fin.castAdd 2 i)=s' i:=by
    change Fin.append s' x (Fin.castAdd 2 i)=s' i
    exact Fin.append_left _ _ _
  have hgX (i:Fin 2):g (Fin.natAdd 7 i)=x i:=by
    change Fin.append s' x (Fin.natAdd 7 i)=x i
    exact Fin.append_right _ _ _
  apply packed_dcClosure P ht hn hα k g _ hfinite
  change ∀ i j:Fin 9,i<j→(P.Adj (g i) (g j)↔dcBase k i j=true)
  intro i j hij
  have hi:i.val<j.val:=hij
  by_cases hi7:i.val<7
  · let a:Fin 7:=⟨i.val,hi7⟩
    have hie:i=Fin.castAdd 2 a:=Fin.ext rfl
    by_cases hj7:j.val<7
    · let b:Fin 7:=⟨j.val,hj7⟩
      have hje:j=Fin.castAdd 2 b:=Fin.ext rfl
      rw [hie,hje,hgS,hgS,dcBaseLow]
      simp only [Bool.false_eq_true]
      exact iff_false_intro fun h=>hI (hsS a) (hsS b) h.ne h
    · let b:Fin 2:=⟨j.val-7,by omega⟩
      have hje:j=Fin.natAdd 7 b:=Fin.ext (by dsimp [b];omega)
      rw [hie,hje,hgS,hgX,←dcRowsBit,←hk]
      have hget:(L[(dcReindex k a).val]?.getD 0)=code (s' a):=by
        rw [List.getElem?_eq_getElem (by rw [hlen];exact (dcReindex k a).isLt)]
        simp [L,s',s,r]
        rfl
      rw [hget,hbit]
      exact ⟨decide_eq_true,of_decide_eq_true⟩
  · let a:Fin 2:=⟨i.val-7,by omega⟩
    let b:Fin 2:=⟨j.val-7,by omega⟩
    have hie:i=Fin.natAdd 7 a:=Fin.ext (by dsimp [a];omega)
    have hje:j=Fin.natAdd 7 b:=Fin.ext (by dsimp [b];omega)
    have hab:a<b:=by change a.val<b.val;dsimp [a,b];omega
    have ha:a=0:=Fin.ext (by have := a.isLt;have := b.isLt;change a.val<b.val at hab;omega)
    have hb:b=1:=Fin.ext (by have := a.isLt;have := b.isLt;change a.val<b.val at hab;omega)
    rw [hie,hje,hgX,hgX,dcBaseHigh,ha,hb]
    simp only [Bool.false_eq_true]
    exact iff_false_intro fun h=>P.isIndepSet_neighborSet_of_triangleFree ht u hu0.symm hu1.symm (x.injective.ne (by decide)) h


theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 P hm hn hα h7 hE hsingle
  have hg : (∀ S:Finset (Fin 18),S.card=7→P.IsIndepSet (S:Set (Fin 18))→
    ∀ x:Fin 2↪Fin 18,(∀ i,x i∉S)→
      (∀ i,(S.filter (P.Adj (x i))).card=2)→
      ¬∃ u∈S,P.Adj (x 0) u ∧ P.Adj (x 1) u) := by
    intro S hs hi x hx hw hover
    exact packed_dcDoubleGate h3 P hm.1 hn hα S hs hi x hx hw hover
  by_cases he : ∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18)) ∧
    2≤((univ\S).filter fun x=>(S.filter (P.Adj x)).card=2).card
  · exact h2 P hm hn hα h7 hE hsingle hg he
  · exact h1 P hm hn hα h7 hE hsingle hg (fun S hs hi=>by
      by_contra! h
      exact he ⟨S,hs,hi,by omega⟩)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
