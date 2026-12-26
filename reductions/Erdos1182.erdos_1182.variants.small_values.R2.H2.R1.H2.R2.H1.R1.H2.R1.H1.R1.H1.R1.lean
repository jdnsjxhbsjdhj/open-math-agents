import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! The degree-four case has at least six exterior singleton supports at its
four-neighborhood. At an independent six-set, four singleton attachments
are impossible in the first mask: select a fifth low attachment (otherwise
eight remaining exterior vertices are independent), normalize the six
independent vertices and the five exterior ones, and use the finite cover
certificate. Full supports are unique for twin-free hosts. The finite
11-vertex embedding claim is separated as an independently checkable child.
The other graph branch has all degrees five or six. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_maximal_common :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y), ∃ z,P.Adj x z ∧ P.Adj y z := by
  have maximal_common (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y):∃ z,P.Adj x z ∧ P.Adj y z:=by
    classical
    obtain ⟨s,hx,hy,hX,hY⟩:=P.exists_of_maximal_cliqueFree_not_adj (n:=2) hm hne hn
    have hs:s.card=1:=by
      have h:=hX.card_eq
      rw [card_insert_of_notMem hx] at h
      omega
    obtain ⟨z,hz⟩:=card_pos.mp (show 0<s.card by omega)
    refine ⟨z,hX.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (fun he=>hx (he.symm ▸ hz)),hY.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (fun he=>hy (he.symm ▸ hz))⟩
  exact @maximal_common

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_countAdj_cross :
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  ∀ (P:SimpleGraph (Fin 18)) (A B:Finset (Fin 18)), (∑ u∈A,countAdj P B u)=∑ v∈B,countAdj P A v := by
  intro countAdj
  have countAdj_cross (P:SimpleGraph (Fin 18)) (A B:Finset (Fin 18)):
      (∑ u∈A,countAdj P B u)=∑ v∈B,countAdj P A v:=by
    classical
    calc
      _ = ∑ u∈A,∑ v∈B,if P.Adj u v then (1:Nat) else 0:=by
        apply Finset.sum_congr rfl
        intro u hu
        simp [countAdj,Finset.sum_boole]
      _ = ∑ v∈B,∑ u∈A,if P.Adj u v then (1:Nat) else 0:=Finset.sum_comm
      _ = _:=by
        apply Finset.sum_congr rfl
        intro v hv
        calc
          _=∑ u∈A,if P.Adj v u then (1:Nat) else 0:=by
            apply Finset.sum_congr rfl;intro u hu
            by_cases h:P.Adj u v
            · simp [h,h.symm]
            · have h':¬P.Adj v u:=fun ha=>h ha.symm
              simp [h,h']
          _=_:=by simp [countAdj,Finset.sum_boole]
  exact @countAdj_cross

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_first_degree_upper :
  ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
    (v:Fin 18), P.degree v ≤ 6 := by
  have first_degree_upper (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
      (v:Fin 18):P.degree v ≤ 6:=by
    classical
    have hI:P.IsIndepSet (P.neighborFinset v:Set (Fin 18)):=by
      simpa only [coe_neighborFinset] using P.isIndepSet_neighborSet_of_triangleFree ht v
    simpa only [card_neighborFinset_eq_degree] using hα _ hI
  exact @first_degree_upper

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_first_neighbor_support :
  ∀ (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
    (v:Fin 18), (
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    (∀ x∈X,1≤(S.filter (P.Adj x)).card) ∧
    (∀ w∈S,((X.filter fun x=>S.filter (P.Adj x)={w})).card+S.card ≤ 7) ∧
    (∑ x∈X,(S.filter (P.Adj x)).card)≤5*S.card) := by
  let countAdj (P:SimpleGraph (Fin 18)) (A:Finset (Fin 18)) (u:Fin 18):Nat:=(A.filter (P.Adj u)).card
  have maximal_common : ∀ (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      {x y:Fin 18} (hne:x≠y) (hn:¬P.Adj x y), ∃ z,P.Adj x z ∧ P.Adj y z := @packed_maximal_common
  have countAdj_cross : ∀ (P:SimpleGraph (Fin 18)) (A B:Finset (Fin 18)), (∑ u∈A,countAdj P B u)=∑ v∈B,countAdj P A v := @packed_countAdj_cross
  have first_degree_upper : ∀ (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
      (v:Fin 18), P.degree v ≤ 6 := @packed_first_degree_upper
  have first_neighbor_support (P:SimpleGraph (Fin 18))
      (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
      (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18)) → A.card ≤ 6)
      (v:Fin 18) : (
      let S:=P.neighborFinset v
      let X:=univ\insert v S
      (∀ x∈X,1≤(S.filter (P.Adj x)).card) ∧
      (∀ w∈S,((X.filter fun x=>S.filter (P.Adj x)={w})).card+S.card ≤ 7) ∧
      (∑ x∈X,(S.filter (P.Adj x)).card)≤5*S.card) :=by
    classical
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    have hvS:v∉S:=by simp [S]
    have hI:P.IsIndepSet (S:Set (Fin 18)):=by
      simpa only [S,coe_neighborFinset] using P.isIndepSet_neighborSet_of_triangleFree hm.1 v
    have hx (x:Fin 18) (hx:x∈X):x≠v ∧ ¬P.Adj v x:=by
      have H: x∉insert v S:=(mem_sdiff.mp hx).2
      simpa [mem_insert,S,mem_neighborFinset] using H
    refine ⟨?_,?_,?_⟩
    · intro x h
      obtain ⟨hn,ha⟩:=hx x h
      obtain ⟨w,hvw,hxw⟩:=maximal_common P hm hn.symm ha
      exact card_pos.mpr ⟨w,mem_filter.mpr ⟨(P.mem_neighborFinset _ _).mpr hvw,hxw⟩⟩
    · intro w hw
      let T:=X.filter fun x=>S.filter (P.Adj x)={w}
      have hdis:Disjoint T (S.erase w):=by
        apply Finset.disjoint_left.mpr
        intro x ht hs
        exact (mem_sdiff.mp (mem_filter.mp ht).1).2 (mem_insert_of_mem (mem_erase.mp hs).2)
      have hT (x:Fin 18) (ht:x∈T):P.Adj w x:=by
        have H: w∈S.filter (P.Adj x):=by rw [(mem_filter.mp ht).2];simp
        exact (mem_filter.mp H).2.symm
      have hInd:P.IsIndepSet ((T∪S.erase w:Finset (Fin 18)):Set (Fin 18)):=by
        intro a ha b hb hne had
        rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with h'|h'
        · exact (P.isIndepSet_neighborSet_of_triangleFree hm.1 _ (hT a h) (hT b h') hne had)
        · have H:b∈S.filter (P.Adj a):=mem_filter.mpr ⟨(mem_erase.mp h').2,had⟩
          rw [(mem_filter.mp h).2] at H
          exact (mem_erase.mp h').1 (mem_singleton.mp H)
        · have H:a∈S.filter (P.Adj b):=mem_filter.mpr ⟨(mem_erase.mp h).2,had.symm⟩
          rw [(mem_filter.mp h').2] at H
          exact (mem_erase.mp h).1 (mem_singleton.mp H)
        · exact hI (mem_erase.mp h).2 (mem_erase.mp h').2 hne had
      have H:=hα _ hInd
      rw [card_union_of_disjoint hdis,card_erase_of_mem hw] at H
      change T.card+(S.card-1)≤6 at H
      change T.card+S.card≤7
      have hpos:0 < S.card:=card_pos.mpr ⟨w,hw⟩
      omega
    · change (∑ x∈X,countAdj P S x)≤5*S.card
      rw [countAdj_cross P X S]
      calc
        _ ≤ ∑ w∈S,(5:Nat) := ?_
        _ = _ := by simp [Nat.mul_comm]
      apply Finset.sum_le_sum
      intro w hw
      have hv:P.Adj w v:=((P.mem_neighborFinset _ _).mp hw).symm
      have hs:insert v (X.filter (P.Adj w))⊆P.neighborFinset w:=by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact (P.mem_neighborFinset _ _).mpr hv
        · exact (P.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
      have hvX:v∉X.filter (P.Adj w):=fun h=>(mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_self _ _)
      have H:=card_le_card hs
      rw [card_insert_of_notMem hvX,card_neighborFinset_eq_degree] at H
      have h6:=first_degree_upper P hm.1 hα w
      change (X.filter (P.Adj w)).card ≤ 5
      omega
  exact @first_neighbor_support


def H1 : Prop :=
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →
  (∀ v, 4 ≤ P.degree v ∧ P.degree v ≤ 6) →
  (∀ u v, (∀ x, P.Adj u x ↔ P.Adj v x) → u=v) →
  (∃ v:Fin 18,P.degree v=4) →
  (∀ v,P.degree v=4→
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    6≤(X.filter fun x=>(S.filter (P.Adj x)).card=1).card) →
  (∀ S:Finset (Fin 18),S.card=6→P.IsIndepSet (S:Set (Fin 18))→
    ((univ\S).filter fun x=>(S.filter (P.Adj x)).card=1).card≤3) →
  (∀ S:Finset (Fin 18),S.card=6→∀ u v,
    (S.filter (P.Adj u)).card=6→(S.filter (P.Adj v)).card=6→u=v) →
  False

def H2 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤6) →
  (∀ v, 4 ≤ P.degree v ∧ P.degree v ≤ 6) →
  (∀ u v, (∀ x, P.Adj u x ↔ P.Adj v x) → u=v) →
  (∀ v,5≤P.degree v) →
  (∀ S:Finset (Fin 18),S.card=6→P.IsIndepSet (S:Set (Fin 18))→
    ((univ\S).filter fun x=>(S.filter (P.Adj x)).card=1).card≤3) →
  (∀ S:Finset (Fin 18),S.card=6→∀ u v,
    (S.filter (P.Adj u)).card=6→(S.filter (P.Adj v)).card=6→u=v) →
  ∃ q∈([0x9a056606c244428c22514a45243c0186141121,0x1026c0193542ab0d45282965528b8020808400c,0x46194a2564640e115266142d14dc0303122121] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true

def H3 : Prop :=
  let f6Outer (m:Nat) (i j:Fin 5):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    decide (a<b) && m.testBit (b*(b-1)/2+a)
  let f6TriFree (m:Nat):Prop:=
    ∀ i j k:Fin 5,i<j→j<k→¬(f6Outer m i j=true ∧ f6Outer m i k=true ∧ f6Outer m j k=true)
  let f6Weight (t:Nat):Nat:=((List.finRange 6).filter fun i=>t.testBit i.val).length
  let f6SupportOK (t:Nat):Prop:=
    1≤f6Weight t ∧ f6Weight t≤3 ∧ (f6Weight t=1→∀ i:Fin 4,t.testBit i.val=false)
  let f6Edge (t m:Nat) (i j:Fin 11):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<6 then
      if b<6 then false else if b<10 then decide (a=b-6) else t.testBit a
    else decide (a<b) && m.testBit ((b-6)*(b-7)/2+a-6) &&
      (!(decide (b=10)) || !(t.testBit (a-6)))
  ∀ t:Fin 64,f6SupportOK t.val→∀ m:Fin 1024,f6TriFree m.val→
    ∃ B:Fin 1024,(∀ i j:Fin 5,f6Outer m.val i j=true→f6Outer B.val i j=true) ∧
      ∃ f:Fin 10↪Fin 11,∀ i j,i<j→
        (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→f6Edge t.val B.val (f i) (f j)=false

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_d6TagLt :
  let d6Tag (p:Fin 6→Bool):Nat:=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
    (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
  ∀ p:Fin 6→Bool,d6Tag p<64 := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_d6TagBit :
  let d6Tag (p:Fin 6→Bool):Nat:=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
    (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
  ∀ (p:Fin 6→Bool) (i:Fin 6),(d6Tag p).testBit i.val=p i := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_f6Tag10Lt :
  let f6Tag10 (p:Fin 10→Bool):Nat:=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+
    (if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+
    (if p 8 then 256 else 0)+(if p 9 then 512 else 0)
  ∀ p:Fin 10→Bool,f6Tag10 p<1024 := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_f6Tag10Bit :
  let f6Tag10 (p:Fin 10→Bool):Nat:=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+
    (if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+
    (if p 8 then 256 else 0)+(if p 9 then 512 else 0)
  ∀ (p:Fin 10→Bool) (i:Fin 10),(f6Tag10 p).testBit i.val=p i := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem packed_f6Local (hcert:H3) (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (S:Finset (Fin 18)) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (s:Fin 6↪Fin 18) (hsS:∀ i,s i∈S)
    (x:Fin 5↪Fin 18) (hx:∀ i,x i∉S)
    (hmatch:∀ i:Fin 4,P.Adj (s ⟨i.val,by omega⟩) (x ⟨i.val,by omega⟩))
    (hs:∀ i:Fin 6,∀ j:Fin 5,j.val<4→P.Adj (s i) (x j)→i.val=j.val)
    (hweight:let T:Finset (Fin 6):=univ.filter fun i=>P.Adj (s i) (x 4)
      1≤T.card ∧ T.card≤3 ∧ (T.card=1→∀ i:Fin 4,¬P.Adj (s ⟨i.val,by omega⟩) (x 4))) :
    ∃ f:Fin 10↪Fin 18,∀ i j,i<j→
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j):=by
  classical
  let f6Outer (m:Nat) (i j:Fin 5):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    decide (a<b) && m.testBit (b*(b-1)/2+a)
  let f6TriFree (m:Nat):Prop:=
    ∀ i j k:Fin 5,i<j→j<k→¬(f6Outer m i j=true ∧ f6Outer m i k=true ∧ f6Outer m j k=true)
  let f6Weight (t:Nat):Nat:=((List.finRange 6).filter fun i=>t.testBit i.val).length
  let f6SupportOK (t:Nat):Prop:=
    1≤f6Weight t ∧ f6Weight t≤3 ∧ (f6Weight t=1→∀ i:Fin 4,t.testBit i.val=false)
  let f6Edge (t m:Nat) (i j:Fin 11):Bool:=
    let a:=min i.val j.val
    let b:=max i.val j.val
    if a<6 then
      if b<6 then false else if b<10 then decide (a=b-6) else t.testBit a
    else decide (a<b) && m.testBit ((b-6)*(b-7)/2+a-6) &&
      (!(decide (b=10)) || !(t.testBit (a-6)))
  let d6Tag (p:Fin 6→Bool):Nat:=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
    (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
  let f6Tag10 (p:Fin 10→Bool):Nat:=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+
    (if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+
    (if p 8 then 256 else 0)+(if p 9 then 512 else 0)
  have d6TagLt : ∀ p:Fin 6→Bool,d6Tag p<64 := packed_d6TagLt
  have d6TagBit : ∀ (p:Fin 6→Bool) (i:Fin 6),(d6Tag p).testBit i.val=p i := packed_d6TagBit
  have f6Tag10Lt : ∀ p:Fin 10→Bool,f6Tag10 p<1024 := packed_f6Tag10Lt
  have f6Tag10Bit : ∀ (p:Fin 10→Bool) (i:Fin 10),(f6Tag10 p).testBit i.val=p i := packed_f6Tag10Bit
  let g:Fin 11↪Fin 18:=⟨Fin.append s x,Fin.append_injective_iff.mpr ⟨s.injective,x.injective,fun i j he=>hx j (he ▸ hsS i)⟩⟩
  let pt:Fin 6→Bool:=fun i=>decide (P.Adj (s i) (x 4))
  let t:Fin 64:=⟨d6Tag pt,d6TagLt pt⟩
  have hbt (i:Fin 6):t.val.testBit i.val=pt i:=d6TagBit pt i
  have hw:f6Weight t.val=((univ:Finset (Fin 6)).filter fun i=>P.Adj (s i) (x 4)).card:=by
    unfold f6Weight
    have he:(fun i:Fin 6=>t.val.testBit i.val)=pt:=funext hbt
    rw [he]
    rw [←List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter pt)]
    congr 1
    ext i
    simp [pt]
  have ht':f6SupportOK t.val:=by
    unfold f6SupportOK
    rw [hw]
    refine ⟨hweight.1,hweight.2.1,?_⟩
    intro h i
    rw [show i.val=(⟨i.val,by omega⟩:Fin 6).val from rfl,hbt]
    exact decide_eq_false (hweight.2.2 h i)
  let p:Fin 10→Bool:=![decide (P.Adj (x 0) (x 1)),decide (P.Adj (x 0) (x 2)),
    decide (P.Adj (x 1) (x 2)),decide (P.Adj (x 0) (x 3)),
    decide (P.Adj (x 1) (x 3)),decide (P.Adj (x 2) (x 3)),
    decide (P.Adj (x 0) (x 4)),decide (P.Adj (x 1) (x 4)),
    decide (P.Adj (x 2) (x 4)),decide (P.Adj (x 3) (x 4))]
  let m:Fin 1024:=⟨f6Tag10 p,f6Tag10Lt p⟩
  have hbm (i:Fin 10):m.val.testBit i.val=p i:=f6Tag10Bit p i
  have b0:m.val.testBit 0=p 0:=hbm 0
  have b1:m.val.testBit 1=p 1:=hbm 1
  have b2:m.val.testBit 2=p 2:=hbm 2
  have b3:m.val.testBit 3=p 3:=hbm 3
  have b4:m.val.testBit 4=p 4:=hbm 4
  have b5:m.val.testBit 5=p 5:=hbm 5
  have b6:m.val.testBit 6=p 6:=hbm 6
  have b7:m.val.testBit 7=p 7:=hbm 7
  have b8:m.val.testBit 8=p 8:=hbm 8
  have b9:m.val.testBit 9=p 9:=hbm 9
  have hext (i j:Fin 5):f6Outer m.val i j=true↔P.Adj (x i) (x j):=by
    fin_cases i <;> fin_cases j
    all_goals first
      | (change false=true↔_;simp)
      | (change m.val.testBit 0=true↔_;rw [b0];simp [p,P.adj_comm])
      | (change m.val.testBit 1=true↔_;rw [b1];simp [p,P.adj_comm])
      | (change m.val.testBit 2=true↔_;rw [b2];simp [p,P.adj_comm])
      | (change m.val.testBit 3=true↔_;rw [b3];simp [p,P.adj_comm])
      | (change m.val.testBit 4=true↔_;rw [b4];simp [p,P.adj_comm])
      | (change m.val.testBit 5=true↔_;rw [b5];simp [p,P.adj_comm])
      | (change m.val.testBit 6=true↔_;rw [b6];simp [p,P.adj_comm])
      | (change m.val.testBit 7=true↔_;rw [b7];simp [p,P.adj_comm])
      | (change m.val.testBit 8=true↔_;rw [b8];simp [p,P.adj_comm])
      | (change m.val.testBit 9=true↔_;rw [b9];simp [p,P.adj_comm])
    all_goals exact P.adj_comm _ _
  have hm:f6TriFree m.val:=by
    intro i j k hij hjk h
    exact P.isIndepSet_neighborSet_of_triangleFree ht _ ((hext i j).mp h.1)
      ((hext i k).mp h.2.1) (x.injective.ne hjk.ne) ((hext j k).mp h.2.2)
  obtain ⟨B0,hcover,cert,hgood⟩:=hcert t ht' m hm
  let B:=B0.val
  have hB (i j:Fin 5) (h:P.Adj (x i) (x j)):f6Outer B i j=true:=
    hcover i j ((hext i j).mpr h)
  have hmodelLT (i j:Fin 11) (hij:i<j) (had:P.Adj (g i) (g j)):f6Edge t.val B i j=true:=by
    have hi:i.val<j.val:=hij
    unfold f6Edge
    simp only [min_eq_left hi.le,max_eq_right hi.le]
    by_cases h6:i.val<6
    · simp only [if_pos h6]
      let a:Fin 6:=⟨i.val,h6⟩
      have hie:i=Fin.castAdd 5 a:=Fin.ext rfl
      by_cases hj6:j.val<6
      · simp only [if_pos hj6,Bool.false_eq_true]
        let b:Fin 6:=⟨j.val,hj6⟩
        have hje:j=Fin.castAdd 5 b:=Fin.ext rfl
        rw [hie,hje] at had
        have hh:P.Adj (s a) (s b):=by simpa [g] using had
        exact hI (hsS a) (hsS b) hh.ne hh
      · simp only [if_neg hj6]
        let b:Fin 5:=⟨j.val-6,by omega⟩
        have hje:j=Fin.natAdd 6 b:=Fin.ext (by dsimp [b];omega)
        rw [hie,hje] at had
        have hh:P.Adj (s a) (x b):=by simpa [g] using had
        by_cases hj10:j.val<10
        · simp only [if_pos hj10,decide_eq_true_eq]
          exact hs a b (by dsimp [b];omega) hh
        · simp only [if_neg hj10]
          have hb:b=4:=Fin.ext (by dsimp [b];omega)
          rw [hb] at hh
          exact (hbt a).trans (decide_eq_true hh)
    · simp only [if_neg h6,decide_eq_true hi,Bool.true_and,Bool.and_eq_true]
      let a:Fin 5:=⟨i.val-6,by omega⟩
      let b:Fin 5:=⟨j.val-6,by omega⟩
      have hie:i=Fin.natAdd 6 a:=Fin.ext (by dsimp [a];omega)
      have hje:j=Fin.natAdd 6 b:=Fin.ext (by dsimp [b];omega)
      rw [hie,hje] at had
      have hh:P.Adj (x a) (x b):=by simpa [g] using had
      have hlt:a.val<b.val:=by dsimp [a,b];omega
      have H:=hB a b hh
      unfold f6Outer at H
      simp only [min_eq_left hlt.le,max_eq_right hlt.le,decide_eq_true hlt,Bool.true_and] at H
      have heq:(j.val-6)*(j.val-7)/2+i.val-6=b.val*(b.val-1)/2+a.val:=by
        change (j.val-6)*(j.val-7)/2+i.val-6=(j.val-6)*(j.val-6-1)/2+(i.val-6)
        rw [show j.val-6-1=j.val-7 by omega]
        omega
      constructor
      · rw [heq];exact H
      · by_cases hj10:j.val=10
        · simp only [hj10,decide_true,Bool.not_true,Bool.false_or,Bool.not_eq_true']
          let c:Fin 4:=⟨i.val-6,by omega⟩
          have ha:a=⟨c.val,by omega⟩:=Fin.ext rfl
          have hb:b=4:=Fin.ext (by dsimp [b];omega)
          rw [ha,hb] at hh
          have hna:¬P.Adj (s ⟨c.val,by omega⟩) (x 4):=fun had'=>
            P.isIndepSet_neighborSet_of_triangleFree ht _ (hmatch c) had' hh.ne hh
          exact (hbt ⟨c.val,by omega⟩).trans (decide_eq_false hna)
        · simp [hj10]
  have hmodel (i j:Fin 11) (had:P.Adj (g i) (g j)):f6Edge t.val B i j=true:=by
    rcases lt_trichotomy i j with h|h|h
    · exact hmodelLT i j h had
    · subst j;exact (P.irrefl had).elim
    · have hh:=hmodelLT j i h had.symm
      simpa only [f6Edge,min_comm,max_comm] using hh
  refine ⟨cert.trans g,?_⟩
  intro i j hij hh had
  exact Bool.noConfusion ((hmodel _ _ had).symm.trans (hgood i j hij hh))

set_option maxHeartbeats 3000000 in
theorem packed_f6SinglePair (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (S:Finset (Fin 18)) (hS:S.card=6) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤6)
    (x y u:Fin 18) (hx:x∉S) (hy:y∉S) (hne:x≠y)
    (hfx:S.filter (P.Adj x)={u}) (hfy:S.filter (P.Adj y)={u}):False:=by
  classical
  have hm:u∈S.filter (P.Adj x):=by rw [hfx];simp
  have hu:u∈S:=(mem_filter.mp hm).1
  have hxu:P.Adj x u:=(mem_filter.mp hm).2
  have hyu:P.Adj y u:=(mem_filter.mp (show u∈S.filter (P.Adj y) by rw [hfy];simp)).2
  let T:=S.erase u
  let A:Finset (Fin 18):=insert x (insert y T)
  have hxT:x∉T:=fun h=>hx (mem_erase.mp h).2
  have hyT:y∉T:=fun h=>hy (mem_erase.mp h).2
  have hnot:x∉insert y T:=by simp [hne,hxT]
  have hA:A.card=7:=by rw [show A=insert x (insert y T) from rfl,card_insert_of_notMem hnot,card_insert_of_notMem hyT,show T=S.erase u from rfl,card_erase_of_mem hu,hS]
  have hno (a:Fin 18) (ha:a∈T):¬P.Adj x a:=fun h=>by
    have hh:a∈S.filter (P.Adj x):=mem_filter.mpr ⟨(mem_erase.mp ha).2,h⟩
    rw [hfx] at hh
    exact (mem_erase.mp ha).1 (mem_singleton.mp hh)
  have hno' (a:Fin 18) (ha:a∈T):¬P.Adj y a:=fun h=>by
    have hh:a∈S.filter (P.Adj y):=mem_filter.mpr ⟨(mem_erase.mp ha).2,h⟩
    rw [hfy] at hh
    exact (mem_erase.mp ha).1 (mem_singleton.mp hh)
  have hxy:¬P.Adj x y:=fun h=>P.isIndepSet_neighborSet_of_triangleFree ht u hxu.symm hyu.symm hne h
  have hAI:P.IsIndepSet (A:Set (Fin 18)):=by
    intro a ha b hb hab had
    change a∈insert x (insert y T) at ha
    change b∈insert x (insert y T) at hb
    simp only [mem_insert] at ha hb
    rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb
    all_goals first | exact hab rfl | exact hxy had | exact hxy had.symm |
      exact hno _ hb had | exact hno _ ha had.symm | exact hno' _ hb had | exact hno' _ ha had.symm |
      exact hI (mem_erase.mp ha).2 (mem_erase.mp hb).2 hab had
  have hh:=hα A hAI
  omega

set_option maxHeartbeats 3000000 in
theorem packed_f6SingletonCard (hcert:H3) (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤6)
    (S:Finset (Fin 18)) (hS:S.card=6) (hI:P.IsIndepSet (S:Set (Fin 18))):
    ((univ\S).filter fun x=>(S.filter (P.Adj x)).card=1).card≤3:=by
  classical
  let X:=univ\S
  let L:=X.filter fun x=>(S.filter (P.Adj x)).card=1
  change L.card≤3
  by_contra! hc
  have hX:X.card=12:=by rw [show X=univ\S from rfl,card_sdiff_of_subset (subset_univ _),card_univ,hS];rfl
  obtain ⟨U,hUL,hU⟩:=exists_subset_card_eq (show 4≤L.card by omega)
  let xe:Fin 4≃U:=Fintype.equivOfCardEq (by simp [hU])
  let x:Fin 4↪Fin 18:=⟨fun i=>(xe i).val,fun i j he=>xe.injective (Subtype.ext he)⟩
  have hx (i:Fin 4):x i∈L:=hUL (xe i).property
  have hxX (i:Fin 4):x i∈X:=(mem_filter.mp (hx i)).1
  have hxN (i:Fin 4):x i∉S:=(mem_sdiff.mp (hxX i)).2
  have hsc (i:Fin 4):∃ s:Fin 18,S.filter (P.Adj (x i))={s}:=card_eq_one.mp (mem_filter.mp (hx i)).2
  let a (i:Fin 4):Fin 18:=Classical.choose (hsc i)
  have ha (i:Fin 4):S.filter (P.Adj (x i))={a i}:=Classical.choose_spec (hsc i)
  have haS (i:Fin 4):a i∈S:=filter_subset _ _ (show a i∈S.filter (P.Adj (x i)) by rw [ha];simp)
  have had (i:Fin 4):P.Adj (a i) (x i):=(mem_filter.mp (show a i∈S.filter (P.Adj (x i)) by rw [ha];simp)).2.symm
  have hai:Function.Injective a:=by
    intro i j he
    by_contra hij
    exact packed_f6SinglePair P ht S hS hI hα (x i) (x j) (a i) (hxN i) (hxN j) (x.injective.ne hij) (ha i) (by rw [ha,he])
  let A:Finset (Fin 18):=univ.image a
  have hA:A.card=4:=by rw [show A=univ.image a from rfl,card_image_of_injective _ hai];simp
  have hAS:A⊆S:=by
    intro y hy
    obtain ⟨i,_,rfl⟩:=mem_image.mp hy
    exact haS i
  let R:=S\A
  have hR:R.card=2:=by rw [show R=S\A from rfl,card_sdiff_of_subset hAS,hS,hA]
  let re:Fin 2≃R:=Fintype.equivOfCardEq (by simp [hR])
  let r (i:Fin 2):Fin 18:=(re i).val
  have hri:Function.Injective r:=fun i j he=>re.injective (Subtype.ext he)
  have hrS (i:Fin 2):r i∈S:=(mem_sdiff.mp (re i).property).1
  have hrd (i:Fin 4) (j:Fin 2):a i≠r j:=by
    intro he
    exact (mem_sdiff.mp (re j).property).2 (mem_image.mpr ⟨i,mem_univ _,he⟩)
  let s:Fin 6↪Fin 18:=⟨Fin.append a r,Fin.append_injective_iff.mpr ⟨hai,hri,hrd⟩⟩
  have hsS (i:Fin 6):s i∈S:=by
    refine Fin.addCases (m:=4) (n:=2) (fun i=>?_) (fun j=>?_) i
    · simpa [s] using haS i
    · simpa [s] using hrS j
  have hssurj:S=univ.map s:=by
    symm;apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩:=mem_map.mp hv
      exact hsS i
    · rw [card_map,card_univ,hS];rfl
  let Y:=X\U
  have hUX:U⊆X:=hUL.trans (filter_subset _ _)
  have hY:Y.card=8:=by rw [show Y=X\U from rfl,card_sdiff_of_subset hUX,hX,hU]
  obtain ⟨y,hy,hylow⟩:∃ y∈Y,(S.filter (P.Adj y)).card≤3:=by
    by_contra! h
    have hYI:P.IsIndepSet (Y:Set (Fin 18)):=by
      intro u hu v hv hne hadj
      have hd:Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)):=by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        exact P.isIndepSet_neighborSet_of_triangleFree ht z (mem_filter.mp hz).2.symm (mem_filter.mp hz').2.symm hne hadj
      have hh:=card_le_card (union_subset (filter_subset (P.Adj u) S) (filter_subset (P.Adj v) S))
      rw [card_union_of_disjoint hd,hS] at hh
      have h1:=h u hu
      have h2:=h v hv
      omega
    have hh:=hα Y hYI
    omega
  have hyX:y∈X:=(mem_sdiff.mp hy).1
  have hyS:y∉S:=(mem_sdiff.mp hyX).2
  have hyU:y∉U:=(mem_sdiff.mp hy).2
  have hypos:1≤(S.filter (P.Adj y)).card:=by
    by_contra! h
    have hz:S.filter (P.Adj y)=∅:=card_eq_zero.mp (by omega)
    have hno (z:Fin 18) (hzS:z∈S):¬P.Adj y z:=fun had=>by
      have hmem:z∈S.filter (P.Adj y):=mem_filter.mpr ⟨hzS,had⟩
      rw [hz] at hmem;exact notMem_empty _ hmem
    have hInd:P.IsIndepSet ((insert y S:Finset (Fin 18)):Set (Fin 18)):=by
      intro u hu v hv hne had
      change u∈insert y S at hu
      change v∈insert y S at hv
      simp only [mem_insert] at hu hv
      rcases hu with rfl|hu <;> rcases hv with rfl|hv
      · exact hne rfl
      · exact hno _ hv had
      · exact hno _ hu had.symm
      · exact hI hu hv hne had
    have hh:=hα _ hInd
    rw [card_insert_of_notMem hyS,hS] at hh
    omega
  let x5:Fin 5↪Fin 18:=⟨Fin.append x (fun _:Fin 1=>y),Fin.append_injective_iff.mpr
    ⟨x.injective,fun i j _=>Subsingleton.elim i j,fun i j he=>hyU (he ▸ (xe i).property)⟩⟩
  have hx5 (i:Fin 5):x5 i∉S:=by
    refine Fin.addCases (m:=4) (n:=1) (fun j=>?_) (fun j=>?_) i
    · simpa [x5] using hxN j
    · simpa [x5] using hyS
  have hx54:x5 4=y:=by rfl
  have hmatch (i:Fin 4):P.Adj (s ⟨i.val,by omega⟩) (x5 ⟨i.val,by omega⟩):=by
    change P.Adj (s (Fin.castAdd 2 i)) (x5 (Fin.castAdd 1 i))
    simpa [s,x5] using had i
  have hsup (i:Fin 6) (j:Fin 5) (hj:j.val<4) (h:P.Adj (s i) (x5 j)):i.val=j.val:=by
    let k:Fin 4:=⟨j.val,hj⟩
    have he:j=Fin.castAdd 1 k:=Fin.ext rfl
    rw [he] at h
    have hh:P.Adj (s i) (x k):=by simpa [x5] using h
    have hm:s i∈S.filter (P.Adj (x k)):=mem_filter.mpr ⟨hsS i,hh.symm⟩
    rw [ha] at hm
    have H:s i=a k:=mem_singleton.mp hm
    have H':s (Fin.castAdd 2 k)=a k:=by simp [s]
    exact congrArg Fin.val (s.injective (H.trans H'.symm))
  let T:Finset (Fin 6):=univ.filter fun i=>P.Adj (s i) (x5 4)
  have hTmap:T.map s=S.filter (P.Adj y):=by
    ext z
    simp only [mem_map,mem_filter,mem_univ,true_and,T,hx54]
    constructor
    · rintro ⟨i,hi,rfl⟩;exact ⟨hsS i,hi.symm⟩
    · rintro ⟨hz,hz'⟩
      rw [hssurj] at hz
      obtain ⟨i,_,rfl⟩:=mem_map.mp hz
      exact ⟨i,hz'.symm,rfl⟩
  have hTc:T.card=(S.filter (P.Adj y)).card:=by rw [←hTmap,card_map]
  have hweight:1≤T.card ∧ T.card≤3 ∧ (T.card=1→∀ i:Fin 4,¬P.Adj (s ⟨i.val,by omega⟩) (x5 4)):=by
    refine ⟨hTc.symm ▸ hypos,hTc.symm ▸ hylow,?_⟩
    intro h i had'
    have had'':P.Adj (a i) y:=by
      rw [hx54] at had'
      change P.Adj (s (Fin.castAdd 2 i)) y at had'
      simpa [s] using had'
    obtain ⟨z,hz⟩:=card_eq_one.mp (show (S.filter (P.Adj y)).card=1 by rw [←hTc,h])
    have hm:a i∈S.filter (P.Adj y):=mem_filter.mpr ⟨haS i,had''.symm⟩
    rw [hz] at hm
    have he:a i=z:=mem_singleton.mp hm
    exact packed_f6SinglePair P ht S hS hI hα (x i) y (a i) (hxN i) hyS (fun he=>hyU (he ▸ (xe i).property)) (ha i) (by rwa [he])
  exact hn (packed_f6Local hcert P ht S hI s hsS x5 hx5 hmatch hsup hweight)

set_option maxHeartbeats 3000000 in
theorem packed_f6DegreeFourSingleton (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤6)
    (v:Fin 18) (hv:P.degree v=4):
    let S:=P.neighborFinset v
    let X:=univ\insert v S
    6≤(X.filter fun x=>(S.filter (P.Adj x)).card=1).card:=by
  classical
  let S:=P.neighborFinset v
  let X:=univ\insert v S
  let ar (x:Fin 18):Nat:=(S.filter (P.Adj x)).card
  have hvS:v∉S:=by simp [S]
  have hS:S.card=4:=by simpa [S,card_neighborFinset_eq_degree] using hv
  have hX:X.card=13:=by rw [show X=univ\insert v S from rfl,card_sdiff_of_subset (subset_univ _),card_insert_of_notMem hvS,hS,card_univ];rfl
  obtain ⟨hpos,_,hbudget⟩:=packed_first_neighbor_support P hm hα v
  change (∀ x∈X,1≤ar x) at hpos
  change (∑ x∈X,ar x)≤5*S.card at hbudget
  let L:=X.filter fun x=>ar x=1
  let H:=X\L
  have hLsub:L⊆X:=filter_subset _ _
  have hpart:L∪H=X:=union_sdiff_of_subset hLsub
  have hdis:Disjoint L H:=disjoint_sdiff
  have hcard:L.card+H.card=X.card:=by rw [←card_union_of_disjoint hdis,hpart]
  have hLsum:∑ x∈L,ar x=L.card:=by
    calc
      _=∑ x∈L,(1:Nat):=sum_congr rfl fun x hx=>(mem_filter.mp hx).2
      _=_:=by simp
  have hHsum:2*H.card≤∑ x∈H,ar x:=by
    calc
      _=∑ x∈H,(2:Nat):=by simp [Nat.mul_comm]
      _≤_:=sum_le_sum fun x hx=>by
        have hp:=hpos x (mem_sdiff.mp hx).1
        have hn:ar x≠1:=fun he=>(mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
        omega
  rw [←hpart,sum_union hdis,hLsum,hS] at hbudget
  change 6≤L.card
  omega

theorem packed_f6FullUnique (P:SimpleGraph (Fin 18))
    (hdeg:∀ v,P.degree v≤6)
    (htf:∀ u v,(∀ x,P.Adj u x↔P.Adj v x)→u=v)
    (S:Finset (Fin 18)) (hS:S.card=6) (u v:Fin 18)
    (hu:(S.filter (P.Adj u)).card=6) (hv:(S.filter (P.Adj v)).card=6):u=v:=by
  classical
  have he (w:Fin 18) (hw:(S.filter (P.Adj w)).card=6):P.neighborFinset w=S:=by
    have hf:S.filter (P.Adj w)=S:=eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hs:S⊆P.neighborFinset w:=by
      intro z hz
      have hmem:z∈S.filter (P.Adj w):=by rw [hf];exact hz
      exact (P.mem_neighborFinset _ _).mpr (mem_filter.mp hmem).2
    have hle:=hdeg w
    symm;exact eq_of_subset_of_card_le hs (by rw [card_neighborFinset_eq_degree,hS];exact hle)
  have hh:(P.neighborFinset u)=(P.neighborFinset v):=(he u hu).trans (he v hv).symm
  apply htf u v
  intro z
  rw [←P.mem_neighborFinset,←P.mem_neighborFinset,hh]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 P hm hn hα hdeg htf
  have hg:=packed_f6SingletonCard h3 P hm.1 hn hα
  have hf:=packed_f6FullUnique P (fun v=>(hdeg v).2) htf
  by_cases he:∃ v:Fin 18,P.degree v=4
  · exact (h1 P hm hn hα hdeg htf he (packed_f6DegreeFourSingleton P hm hα) hg hf).elim
  · apply h2 P hm hn hα hdeg htf _ hg hf
    intro v
    have hh:=hdeg v
    have hne:P.degree v≠4:=fun h=>he ⟨v,h⟩
    omega
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
