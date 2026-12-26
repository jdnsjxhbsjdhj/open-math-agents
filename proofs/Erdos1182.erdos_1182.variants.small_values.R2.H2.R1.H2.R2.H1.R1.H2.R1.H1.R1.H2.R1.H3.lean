import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Exhaustive isomorphism covering by adding one vertex at a time.
For each of nine final canonical graphs, verify the mandatory vertex in
every admissible independent support; transport along the certified isomorphism. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H3
def d6Tag (p:Fin 6→Bool):Nat:=
  (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
  (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)

theorem d6TagLt : ∀ p:Fin 6→Bool,d6Tag p<64:=by decide
theorem d6TagBit : ∀ (p:Fin 6→Bool) (i:Fin 6),(d6Tag p).testBit i.val=p i:=by decide


def tcMask {n:Nat} (m:Nat) (i j:Fin n):Bool:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  decide (a<b) && m.testBit (b*(b-1)/2+a)

def tcModel {n:Nat} (m:Nat) (p:Fin n→Bool) (i j:Fin (n+1)):Bool:=
  if hi:i.val<n then
    if hj:j.val<n then tcMask m ⟨i.val,hi⟩ ⟨j.val,hj⟩ else p ⟨i.val,hi⟩
  else if hj:j.val<n then p ⟨j.val,hj⟩ else false

def tcBoolGood {n:Nat} (E:Fin n→Fin n→Bool):Prop:=
  (∀ i:Fin n,((univ:Finset (Fin n)).filter fun j=>E i j=true).card≤3) ∧
  (∀ i j k:Fin n,i<j→j<k→¬(E i j=true ∧ E i k=true ∧ E j k=true)) ∧
  (∀ i j k l:Fin n,i<j→j<k→k<l→¬(E i j=false ∧ E i k=false ∧ E i l=false ∧ E j k=false ∧ E j l=false ∧ E k l=false))

def tcTag {n:Nat} (p:Fin n→Bool):Nat:=
  (List.finRange n).foldr (fun i a=>if p i then 2^i.val+a else a) 0

def tcPerm (n c:Nat) (i:Fin n):Fin n:=⟨(c/n^i.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def tcMasksTbl : List (List Nat) := [[0], [0], [0, 1], [0, 4, 6], [12, 30, 32, 44, 48, 56], [160, 224, 236, 368, 432, 496, 504, 672, 736], [1184, 3440, 5792, 6816, 7672, 7840, 7904, 13057, 14164, 14728, 15240, 17568, 20236, 22176, 25760], [104096, 244616, 255136, 382624, 414209, 477448, 747616, 844964, 1159504]]
def tcMasks (n:Nat):List Nat:=tcMasksTbl[n]?.getD []

def tcGood (n m:Nat) (p:Fin n→Bool) (a c:Nat):Prop:=
  a∈tcMasks (n+1) ∧ Function.Injective (tcPerm (n+1) c) ∧
  ∀ i j:Fin (n+1),tcModel m p i j=tcMask a (tcPerm (n+1) c i) (tcPerm (n+1) c j)



def tcValidDec {n:Nat} (E:Fin n→Fin n→Bool):Decidable (tcBoolGood E):=by unfold tcBoolGood;infer_instance
def tcValidB {n:Nat} (E:Fin n→Fin n→Bool):Bool:=@decide (tcBoolGood E) (tcValidDec E)
theorem tcValidB_true {n:Nat} (E:Fin n→Fin n→Bool) (h:tcBoolGood E):tcValidB E=true:=
  @decide_eq_true (tcBoolGood E) (tcValidDec E) h
def tcGoodDec (n m:Nat) (p:Fin n→Bool) (a c:Nat):Decidable (tcGood n m p a c):=by unfold tcGood Function.Injective;infer_instance
def tcGoodB (n m:Nat) (p:Fin n→Bool) (a c:Nat):Bool:=@decide (tcGood n m p a c) (tcGoodDec n m p a c)
theorem tcGoodB_sound (n m:Nat) (p:Fin n→Bool) (a c:Nat) (h:tcGoodB n m p a c=true):tcGood n m p a c:=
  @of_decide_eq_true (tcGood n m p a c) (tcGoodDec n m p a c) h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem tcCell0 :
  ∃ cert:Nat→Fin (2^0)→Nat×Nat,
    (tcMasks 0).all (fun m=>
      (List.finRange (2^0)).all (fun (b:Fin (2^0))=>
        !(tcValidB (tcModel m (fun i:Fin 0=>b.val.testBit i.val))) ||
        tcGoodB 0 m (fun i:Fin 0=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(0,(0,0))]
  let cert (m:Nat) (b:Fin (2^0)):Nat×Nat:=((rows.find? (fun r=>r.1==m*2^0+b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem tcCell1 :
  ∃ cert:Nat→Fin (2^1)→Nat×Nat,
    (tcMasks 1).all (fun m=>
      (List.finRange (2^1)).all (fun (b:Fin (2^1))=>
        !(tcValidB (tcModel m (fun i:Fin 1=>b.val.testBit i.val))) ||
        tcGoodB 1 m (fun i:Fin 1=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(0,(0,2)),(1,(1,2))]
  let cert (m:Nat) (b:Fin (2^1)):Nat×Nat:=((rows.find? (fun r=>r.1==m*2^1+b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem tcCell2 :
  ∃ cert:Nat→Fin (2^2)→Nat×Nat,
    (tcMasks 2).all (fun m=>
      (List.finRange (2^2)).all (fun (b:Fin (2^2))=>
        !(tcValidB (tcModel m (fun i:Fin 2=>b.val.testBit i.val))) ||
        tcGoodB 2 m (fun i:Fin 2=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(0,(0,21)),(1,(4,19)),(2,(4,21)),(3,(6,21)),(4,(4,7)),(5,(6,11)),(6,(6,15))]
  let cert (m:Nat) (b:Fin (2^2)):Nat×Nat:=((rows.find? (fun r=>r.1==m*2^2+b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem tcCell3 :
  ∃ cert:Nat→Fin (2^3)→Nat×Nat,
    (tcMasks 3).all (fun m=>
      (List.finRange (2^3)).all (fun (b:Fin (2^3))=>
        !(tcValidB (tcModel m (fun i:Fin 3=>b.val.testBit i.val))) ||
        tcGoodB 3 m (fun i:Fin 3=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(32,210)),(2,(32,216)),(3,(48,201)),(4,(32,228)),(5,(48,225)),(6,(48,228)),(7,(56,228)),(32,(32,120)),(33,(12,228)),(34,(48,156)),(35,(44,216)),(36,(48,180)),(37,(44,228)),(48,(48,57)),(49,(44,114)),(50,(44,120)),(51,(30,228)),(52,(56,180))]
  let cert (m:Nat) (b:Fin (2^3)):Nat×Nat:=((rows.find? (fun r=>r.1==m*2^3+b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem tcCell4 :
  ∃ cert:Nat→Fin (2^4)→Nat×Nat,
    (tcMasks 4).all (fun m=>
      (List.finRange (2^4)).all (fun (b:Fin (2^4))=>
        !(tcValidB (tcModel m (fun i:Fin 4=>b.val.testBit i.val))) ||
        tcGoodB 4 m (fun i:Fin 4=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(192,(160,586)),(193,(224,714)),(194,(224,1022)),(195,(368,1398)),(196,(224,1102)),(197,(368,1478)),(200,(224,1210)),(202,(368,1790)),(204,(368,1830)),(480,(432,586)),(481,(496,294)),(482,(496,298)),(483,(504,1398)),(484,(496,486)),(488,(496,586)),(492,(504,1830)),(513,(160,2926)),(514,(160,2930)),(515,(224,2930)),(517,(672,2826)),(518,(672,2830)),(519,(736,2830)),(521,(672,2926)),(522,(672,2930)),(523,(736,2930)),(704,(672,586)),(705,(368,978)),(706,(368,1190)),(707,(236,2930)),(708,(736,1102)),(709,(496,1478)),(712,(736,1210)),(714,(496,1790)),(769,(224,2402)),(770,(672,1790)),(771,(368,2910)),(772,(672,1830)),(773,(368,2930)),(774,(432,2930)),(775,(496,2930)),(777,(736,2402)),(897,(736,1778)),(898,(736,1790)),(899,(496,2386)),(900,(736,1830)),(901,(496,2426)),(902,(496,2430)),(903,(504,2930))]
  let cert (m:Nat) (b:Fin (2^4)):Nat×Nat:=((rows.find? (fun r=>r.1==m*2^4+b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩



set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_0 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 160 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 160 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(1184,44790)),(3,(17568,40920)),(5,(17568,43140)),(7,(25760,41850)),(9,(17568,43680)),(11,(25760,42390)),(17,(17568,44790)),(21,(25760,44610)),(25,(25760,44790))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_1 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 224 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 224 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(17568,14980)),(2,(17568,15000)),(3,(13057,44300)),(5,(5792,30170)),(6,(5792,30180)),(7,(14728,44185)),(9,(5792,30710)),(10,(5792,30720)),(11,(14728,44725))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_2 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 236 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 236 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(0,(6816,7465)),(1,(7840,2975)),(2,(7840,3525)),(3,(7904,8530)),(4,(7840,5805)),(5,(7904,11860)),(8,(7840,6355)),(10,(7904,12770)),(16,(7840,7465)),(20,(7904,15050)),(24,(7904,15240))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_3 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 368 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 368 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(5792,12820)),(2,(5792,15000)),(3,(3440,44790)),(4,(25760,6025)),(5,(14728,17680)),(6,(14728,19860)),(7,(20236,43350)),(9,(7840,21855)),(18,(7840,22950))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_4 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 432 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 432 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(13057,15240)),(3,(14728,26310)),(5,(14728,26340)),(7,(15240,26340)),(9,(14728,29670)),(17,(14728,30750)),(25,(15240,30750))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_5 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 496 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 496 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(14728,7425)),(2,(22176,15000)),(3,(20236,30300)),(4,(22176,15060)),(5,(20236,30390)),(6,(15240,19860)),(7,(14164,44400)),(9,(7904,30710))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_6 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 504 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 504 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(15240,7425)),(2,(15240,7435)),(3,(14164,15140)),(4,(15240,7465)),(5,(14164,15230)),(6,(14164,15240)),(7,(7672,44790))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_7 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 672 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 672 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(17568,30710)),(3,(5792,43680)),(5,(5792,44790)),(6,(6816,44790)),(7,(7840,44790)),(9,(25760,36085)),(11,(22176,43680)),(17,(25760,38305)),(21,(22176,44790))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_8 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 736 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 736 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(25760,22935)),(2,(25760,22950)),(3,(14728,38245)),(5,(7840,38125)),(6,(7840,38130)),(7,(7904,44790)),(9,(22176,30710)),(10,(22176,30720)),(11,(15240,44725))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

theorem tcCell5 :
  ∃ cert:Nat→Fin (2^5)→Nat×Nat,
    (tcMasks 5).all (fun m=>
      (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel m (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 m (fun i:Fin 5=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  classical
  have H:∀ m∈tcMasks 5,∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel m (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 m (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
    intro m hm
    change m∈[160, 224, 236, 368, 432, 496, 504, 672, 736] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact tcCell5_0
    · exact tcCell5_1
    · exact tcCell5_2
    · exact tcCell5_3
    · exact tcCell5_4
    · exact tcCell5_5
    · exact tcCell5_6
    · exact tcCell5_7
    · exact tcCell5_8
  let cert (m:Nat) (b:Fin (2^5)):Nat×Nat:=if h:m∈tcMasks 5 then (Classical.choose (H m h)) b else (0,0)
  refine ⟨cert,List.all_eq_true.mpr ?_⟩
  intro m hm
  simpa [cert,hm] using Classical.choose_spec (H m hm)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_0 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 1184 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 1184 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_1 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 3440 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 3440 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(9,(255136,76599)),(18,(255136,82797)),(36,(255136,111735))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_2 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 5792 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 5792 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(104096,800667)),(6,(477448,298389)),(7,(1159504,766851)),(9,(477448,328647)),(11,(1159504,782145))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_3 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 6816 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 6816 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(414209,232029)),(3,(477448,390915)),(5,(477448,399231)),(7,(747616,495621)),(9,(477448,443919)),(11,(747616,525609)),(17,(477448,452277)),(21,(747616,536025)),(33,(477448,467271)),(41,(747616,580419)),(49,(747616,584577))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_4 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 7672 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 7672 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_5 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 7840 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 7840 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(477448,114327)),(3,(1159504,459999)),(5,(1159504,464325)),(6,(747616,193095)),(7,(844964,795291)),(9,(255136,580371)),(11,(382624,577977)),(17,(255136,584571)),(21,(382624,584277))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_6 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 7904 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 7904 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(747616,113985)),(2,(747616,114003)),(3,(844964,75213)),(5,(382624,317187)),(6,(382624,317199)),(7,(244616,670041)),(9,(382624,347469)),(10,(382624,347481)),(11,(244616,699735))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_7 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 13057 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 13057 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_8 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 14164 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 14164 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(244616,94419))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_9 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 14728 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 14728 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(1159504,343431)),(5,(1159504,343599)),(7,(844964,522033))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_10 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 15240 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 15240 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(844964,349539)),(5,(844964,349665)),(7,(244616,800667))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_11 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 17568 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 17568 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(414209,799899)),(7,(477448,799695)),(11,(477448,800577))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_12 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 20236 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 20236 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(5,(382624,75423)),(10,(382624,76623))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_13 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 22176 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 22176 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(1159504,584535)),(6,(747616,435183)),(7,(382624,785961)),(9,(747616,465159)),(11,(382624,800667))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_14 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 25760 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 25760 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(477448,694947)),(5,(477448,697173)),(7,(255136,800667)),(11,(747616,798519)),(21,(747616,800661))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩

theorem tcCell6 :
  ∃ cert:Nat→Fin (2^6)→Nat×Nat,
    (tcMasks 6).all (fun m=>
      (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel m (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 m (fun i:Fin 6=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  classical
  have H:∀ m∈tcMasks 6,∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel m (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 m (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
    intro m hm
    change m∈[1184, 3440, 5792, 6816, 7672, 7840, 7904, 13057, 14164, 14728, 15240, 17568, 20236, 22176, 25760] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact tcCell6_0
    · exact tcCell6_1
    · exact tcCell6_2
    · exact tcCell6_3
    · exact tcCell6_4
    · exact tcCell6_5
    · exact tcCell6_6
    · exact tcCell6_7
    · exact tcCell6_8
    · exact tcCell6_9
    · exact tcCell6_10
    · exact tcCell6_11
    · exact tcCell6_12
    · exact tcCell6_13
    · exact tcCell6_14
  let cert (m:Nat) (b:Fin (2^6)):Nat×Nat:=if h:m∈tcMasks 6 then (Classical.choose (H m h)) b else (0,0)
  refine ⟨cert,List.all_eq_true.mpr ?_⟩
  intro m hm
  simpa [cert,hm] using Classical.choose_spec (H m hm)
theorem tcTransition (n:Nat) (hn:n≤6) (m:Nat) (hm:m∈tcMasks n) (b:Fin (2^n))
    (h:tcBoolGood (tcModel m (fun i:Fin n=>b.val.testBit i.val))):
    ∃ a∈tcMasks (n+1),∃ e:Fin (n+1)≃Fin (n+1),
      ∀ i j,tcModel m (fun z:Fin n=>b.val.testBit z.val) i j=tcMask a (e i) (e j):=by
  have H:∀ n:Fin 7,∃ cert:Nat→Fin (2^n.val)→Nat×Nat,
    (tcMasks n.val).all (fun m=>
      (List.finRange (2^n.val)).all (fun (b:Fin (2^n.val))=>
        !(tcValidB (tcModel m (fun i:Fin n.val=>b.val.testBit i.val))) ||
        tcGoodB n.val m (fun i:Fin n.val=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
    intro n
    fin_cases n
    · exact tcCell0
    · exact tcCell1
    · exact tcCell2
    · exact tcCell3
    · exact tcCell4
    · exact tcCell5
    · exact tcCell6
  obtain ⟨c,hc⟩:=H ⟨n,by omega⟩
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp hc _ hm) b (by simp)
  have hv:=tcValidB_true _ h
  rw [hv] at hh
  simp at hh
  obtain ⟨ha,hi,hiso⟩:=tcGoodB_sound n m _ _ _ hh
  exact ⟨(c m b).1,ha,Equiv.ofBijective (tcPerm (n+1) (c m b).2) (Finite.injective_iff_bijective.mp hi),hiso⟩

theorem tcInducedProps {n m:Nat} (Q:SimpleGraph (Fin n)) (g:Fin m↪Fin n)
    (ht:Q.CliqueFree 3)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→A.card≤3)
    (hd:∀ i,Q.degree i≤3):
    (Q.comap g).CliqueFree 3 ∧
    (∀ A:Finset (Fin m),(Q.comap g).IsIndepSet (A:Set (Fin m))→A.card≤3) ∧
    ∀ i,(Q.comap g).degree i≤3:=by
  classical
  refine ⟨SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=Q) g).isContained ht,?_,?_⟩
  · intro A hA
    have hI:Q.IsIndepSet (A.map g:Set (Fin n)):=by
      intro x hx y hy hne had
      obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
      obtain ⟨j,hj,rfl⟩:=mem_map.mp hy
      exact hA hi hj (fun he=>hne (congrArg g he)) had
    have H:=hα _ hI
    rwa [card_map] at H
  · intro i
    have hsub:((Q.comap g).neighborFinset i).map g⊆Q.neighborFinset (g i):=by
      intro z hz
      obtain ⟨j,hj,rfl⟩:=mem_map.mp hz
      exact (Q.mem_neighborFinset _ _).mpr (((Q.comap g).mem_neighborFinset _ _).mp hj)
    have hle:=card_le_card hsub
    rw [card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at hle
    exact hle.trans (hd _)

theorem tcGood_of_model {n:Nat} (Q:SimpleGraph (Fin n)) (E:Fin n→Fin n→Bool) (g:Fin n↪Fin n)
    (ht:Q.CliqueFree 3)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→A.card≤3)
    (hd:∀ i,Q.degree i≤3)
    (hmodel:∀ i j,E i j=true↔Q.Adj (g i) (g j)):tcBoolGood E:=by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i
    let T:Finset (Fin n):=univ.filter fun j=>E i j=true
    have hsub:T.map g⊆Q.neighborFinset (g i):=by
      intro z hz
      obtain ⟨j,hj,rfl⟩:=mem_map.mp hz
      exact (Q.mem_neighborFinset _ _).mpr ((hmodel _ _).mp (mem_filter.mp hj).2)
    have hh:=card_le_card hsub
    rw [card_map,card_neighborFinset_eq_degree] at hh
    exact hh.trans (hd _)
  · intro i j k hij hjk h
    exact Q.isIndepSet_neighborSet_of_triangleFree ht _ ((hmodel _ _).mp h.1) ((hmodel _ _).mp h.2.1) (g.injective.ne hjk.ne) ((hmodel _ _).mp h.2.2)
  · intro i j k l hij hjk hkl h
    let T:Finset (Fin n):={i,j,k,l}
    have hT:T.card=4:=by simp [T,hij.ne,hjk.ne,hkl.ne,(hij.trans hjk).ne,(hjk.trans hkl).ne,(hij.trans (hjk.trans hkl)).ne]
    have hI:Q.IsIndepSet (T.map g:Set (Fin n)):=by
      intro u hu v hv hne had
      obtain ⟨a,ha,rfl⟩:=mem_map.mp hu
      obtain ⟨b,hb,rfl⟩:=mem_map.mp hv
      have hab:a≠b:=fun he=>hne (congrArg g he)
      have he: E a b=true:=(hmodel _ _).mpr had
      have he': E b a=true:=(hmodel _ _).mpr had.symm
      simp only [T,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl
      all_goals first | exact hab rfl |
        exact Bool.noConfusion (he.symm.trans h.1) | exact Bool.noConfusion (he.symm.trans h.2.1) |
        exact Bool.noConfusion (he.symm.trans h.2.2.1) | exact Bool.noConfusion (he.symm.trans h.2.2.2.1) |
        exact Bool.noConfusion (he.symm.trans h.2.2.2.2.1) | exact Bool.noConfusion (he.symm.trans h.2.2.2.2.2) |
        exact Bool.noConfusion (he'.symm.trans h.1) | exact Bool.noConfusion (he'.symm.trans h.2.1) |
        exact Bool.noConfusion (he'.symm.trans h.2.2.1) | exact Bool.noConfusion (he'.symm.trans h.2.2.2.1) |
        exact Bool.noConfusion (he'.symm.trans h.2.2.2.2.1) | exact Bool.noConfusion (he'.symm.trans h.2.2.2.2.2)
    have H:=hα _ hI
    rw [card_map,hT] at H
    omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem tcTagBound : ∀ (k:Fin 7) (p:Fin 6→Bool),(∀ i:Fin 6,k.val≤ i.val→p i=false)→d6Tag p<2^k.val:=by decide

set_option maxHeartbeats 3000000 in
theorem tcCover (n:Nat) (hn:n≤7) (Q:SimpleGraph (Fin n))
    (ht:Q.CliqueFree 3)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→A.card≤3)
    (hd:∀ i,Q.degree i≤3):
    ∃ m∈tcMasks n,∃ e:Fin n≃Fin n,∀ i j,Q.Adj i j↔tcMask m (e i) (e j)=true:=by
  classical
  induction n with
  | zero =>
    refine ⟨0,by decide,Equiv.refl _,?_⟩
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    let f:Fin n↪Fin (n+1):=Fin.castAddEmb 1
    let Q0:=Q.comap f
    obtain ⟨ht0,hα0,hd0⟩:=tcInducedProps Q f ht hα hd
    obtain ⟨m,hm,e,he⟩:=ih (by omega) Q0 ht0 hα0 hd0
    let a (i:Fin n):Fin (n+1):=f (e.symm i)
    let z (_:Fin 1):Fin (n+1):=Fin.last n
    have hai:Function.Injective a:=f.injective.comp e.symm.injective
    have haz (i:Fin n) (j:Fin 1):a i≠z j:=by
      intro hh
      have H:=congrArg Fin.val hh
      change (e.symm i).val=n at H
      omega
    let g:Fin (n+1)↪Fin (n+1):=⟨Fin.append a z,Fin.append_injective_iff.mpr ⟨hai,fun i j _=>Subsingleton.elim i j,haz⟩⟩
    let p (i:Fin n):Bool:=decide (Q.Adj (a i) (Fin.last n))
    have hga (i:Fin n):g (Fin.castAdd 1 i)=a i:=by simp [g]
    have hgz (i:Fin 1):g (Fin.natAdd n i)=Fin.last n:=by simp [g,z]
    have hmodel (i j:Fin (n+1)):tcModel m p i j=true↔Q.Adj (g i) (g j):=by
      unfold tcModel
      by_cases hi:i.val<n <;> by_cases hj:j.val<n
      · simp only [dif_pos hi,dif_pos hj]
        let u:Fin n:=⟨i.val,hi⟩
        let v:Fin n:=⟨j.val,hj⟩
        have hie:i=Fin.castAdd 1 u:=Fin.ext rfl
        have hje:j=Fin.castAdd 1 v:=Fin.ext rfl
        change tcMask m u v=true↔Q.Adj (g i) (g j)
        have gu:g i=a u:=by rw [hie,hga]
        have gv:g j=a v:=by rw [hje,hga]
        rw [gu,gv]
        have H:=he (e.symm u) (e.symm v)
        rw [e.apply_symm_apply,e.apply_symm_apply] at H
        exact H.symm
      · simp only [dif_pos hi,dif_neg hj]
        let u:Fin n:=⟨i.val,hi⟩
        have hie:i=Fin.castAdd 1 u:=Fin.ext rfl
        have hje:j=Fin.natAdd n (0:Fin 1):=Fin.ext (by change j.val=n;have := j.isLt;omega)
        change p u=true↔Q.Adj (g i) (g j)
        have gu:g i=a u:=by rw [hie,hga]
        have gv:g j=Fin.last n:=by rw [hje,hgz]
        rw [gu,gv]
        change decide (Q.Adj (a u) (Fin.last n))=true↔Q.Adj (a u) (Fin.last n)
        simp only [decide_eq_true_eq]
      · simp only [dif_neg hi,dif_pos hj]
        let v:Fin n:=⟨j.val,hj⟩
        have hie:i=Fin.natAdd n (0:Fin 1):=Fin.ext (by change i.val=n;have := i.isLt;omega)
        have hje:j=Fin.castAdd 1 v:=Fin.ext rfl
        change p v=true↔Q.Adj (g i) (g j)
        have gu:g i=Fin.last n:=by rw [hie,hgz]
        have gv:g j=a v:=by rw [hje,hga]
        rw [gu,gv]
        change decide (Q.Adj (a v) (Fin.last n))=true↔Q.Adj (Fin.last n) (a v)
        simp only [decide_eq_true_eq];exact Q.adj_comm _ _
      · simp only [dif_neg hi,dif_neg hj,Bool.false_eq_true,false_iff]
        have he:i=j:=Fin.ext (by omega)
        rw [he]
        exact Q.irrefl
    have hgood:=tcGood_of_model Q (tcModel m p) g ht hα hd hmodel
    let p6 (j:Fin 6):Bool:=if h:j.val<n then p ⟨j.val,h⟩ else false
    let b0:Fin (2^n):=⟨d6Tag p6,tcTagBound ⟨n,by omega⟩ p6 (fun j hj=>by change n≤j.val at hj; exact dif_neg (not_lt_of_ge hj))⟩
    have hp:(fun i:Fin n=>b0.val.testBit i.val)=p:=by
      funext i
      have H:=d6TagBit p6 ⟨i.val,by omega⟩
      simpa [b0,p6,i.isLt] using H
    have hgood' : tcBoolGood (tcModel m (fun i:Fin n=>b0.val.testBit i.val)):=by rw [hp];exact hgood
    obtain ⟨b,hb,e',he'⟩:=tcTransition n (by omega) m hm b0 hgood'
    rw [hp] at he' 
    let G:Fin (n+1)≃Fin (n+1):=Equiv.ofBijective g (Finite.injective_iff_bijective.mp g.injective)
    refine ⟨b,hb,G.symm.trans e',?_⟩
    intro i j
    have H:=hmodel (G.symm i) (G.symm j)
    have hi:g (G.symm i)=i:=G.apply_symm_apply i
    have hj:g (G.symm j)=j:=G.apply_symm_apply j
    rw [hi,hj,he'] at H
    exact H.symm

def tcSet (s:Fin 128):Finset (Fin 7):=univ.filter fun i=>s.val.testBit i.val=true
def tcSOK (m:Nat) (s:Fin 128):Prop:=
  let A:=tcSet s
  2≤A.card ∧ A.card≤3 ∧
  (∀ i j:Fin 7,i∈A→j∈A→tcMask m i j=false) ∧
  (∀ i j k:Fin 7,i<j→j<k→i∉A→j∉A→k∉A→¬(tcMask m i j=false ∧ tcMask m i k=false ∧ tcMask m j k=false))
def tcSOKDec (m:Nat) (s:Fin 128):Decidable (tcSOK m s):=by unfold tcSOK;infer_instance
def tcSOKB (m:Nat) (s:Fin 128):Bool:=@decide (tcSOK m s) (tcSOKDec m s)
theorem tcSOK_true (m:Nat) (s:Fin 128) (h:tcSOK m s):tcSOKB m s=true:=
  @decide_eq_true (tcSOK m s) (tcSOKDec m s) h
def tcDeg (m:Nat) (v:Fin 7):Nat:=((univ:Finset (Fin 7)).filter fun j=>tcMask m v j=true).card

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem tcMandatoryCell0 :
  (List.finRange 128).any (tcSOKB 104096)=true→
    2≤tcDeg 104096 0 ∧ (List.finRange 128).all (fun s=>!(tcSOKB 104096 s) || s.val.testBit 0)=true:=by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem tcMandatoryCell1 :
  (List.finRange 128).any (tcSOKB 244616)=true→
    2≤tcDeg 244616 0 ∧ (List.finRange 128).all (fun s=>!(tcSOKB 244616 s) || s.val.testBit 0)=true:=by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem tcMandatoryCell2 :
  (List.finRange 128).any (tcSOKB 255136)=true→
    2≤tcDeg 255136 0 ∧ (List.finRange 128).all (fun s=>!(tcSOKB 255136 s) || s.val.testBit 0)=true:=by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem tcMandatoryCell3 :
  (List.finRange 128).any (tcSOKB 382624)=true→
    2≤tcDeg 382624 1 ∧ (List.finRange 128).all (fun s=>!(tcSOKB 382624 s) || s.val.testBit 1)=true:=by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem tcMandatoryCell4 :
  (List.finRange 128).any (tcSOKB 414209)=true→
    2≤tcDeg 414209 0 ∧ (List.finRange 128).all (fun s=>!(tcSOKB 414209 s) || s.val.testBit 0)=true:=by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem tcMandatoryCell5 :
  (List.finRange 128).any (tcSOKB 477448)=true→
    2≤tcDeg 477448 1 ∧ (List.finRange 128).all (fun s=>!(tcSOKB 477448 s) || s.val.testBit 1)=true:=by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem tcMandatoryCell6 :
  (List.finRange 128).any (tcSOKB 747616)=true→
    2≤tcDeg 747616 1 ∧ (List.finRange 128).all (fun s=>!(tcSOKB 747616 s) || s.val.testBit 1)=true:=by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem tcMandatoryCell7 :
  (List.finRange 128).any (tcSOKB 844964)=true→
    2≤tcDeg 844964 0 ∧ (List.finRange 128).all (fun s=>!(tcSOKB 844964 s) || s.val.testBit 0)=true:=by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem tcMandatoryCell8 :
  (List.finRange 128).any (tcSOKB 1159504)=true→
    2≤tcDeg 1159504 0 ∧ (List.finRange 128).all (fun s=>!(tcSOKB 1159504 s) || s.val.testBit 0)=true:=by decide

theorem tcMandatoryMask (m:Nat) (hm:m∈tcMasks 7) (h:∃ s:Fin 128,tcSOK m s):
    ∃ v:Fin 7,2≤tcDeg m v ∧ ∀ s:Fin 128,tcSOK m s→v∈tcSet s:=by
  have H : (List.finRange 128).any (tcSOKB m)=true:=by
    obtain ⟨s,hs⟩:=h
    exact List.any_eq_true.mpr ⟨s,by simp,tcSOK_true _ _ hs⟩
  have lift (v:Fin 7)
      (h:2≤tcDeg m v ∧ (List.finRange 128).all (fun s=>!(tcSOKB m s) || s.val.testBit v.val)=true):
      ∃ v:Fin 7,2≤tcDeg m v ∧ ∀ s:Fin 128,tcSOK m s→v∈tcSet s:=by
    refine ⟨v,h.1,?_⟩
    intro s hs
    have hh:=List.all_eq_true.mp h.2 s (by simp)
    rw [tcSOK_true _ _ hs] at hh
    simp at hh
    exact mem_filter.mpr ⟨mem_univ _,hh⟩
  change m∈[104096, 244616, 255136, 382624, 414209, 477448, 747616, 844964, 1159504] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lift 0 (tcMandatoryCell0 H)
  · exact lift 0 (tcMandatoryCell1 H)
  · exact lift 0 (tcMandatoryCell2 H)
  · exact lift 1 (tcMandatoryCell3 H)
  · exact lift 0 (tcMandatoryCell4 H)
  · exact lift 1 (tcMandatoryCell5 H)
  · exact lift 1 (tcMandatoryCell6 H)
  · exact lift 0 (tcMandatoryCell7 H)
  · exact lift 0 (tcMandatoryCell8 H)

def tcTag7 (p:Fin 7→Bool):Nat:=
  (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+
  (if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem tcTag7Lt : ∀ p:Fin 7→Bool,tcTag7 p<128:=by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem tcTag7Bit : ∀ (p:Fin 7→Bool) (i:Fin 7),(tcTag7 p).testBit i.val=p i:=by decide

theorem tcSetFor (A:Finset (Fin 7)):∃ s:Fin 128,tcSet s=A:=by
  classical
  let p:Fin 7→Bool:=fun i=>decide (i∈A)
  let s:Fin 128:=⟨tcTag7 p,tcTag7Lt p⟩
  refine ⟨s,?_⟩
  ext i
  simp only [tcSet,mem_filter,mem_univ,true_and]
  rw [show s.val.testBit i.val=p i from tcTag7Bit p i]
  simp [p]

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H3
open OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H3
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1.H3:=by
  classical
  intro Q ht hα hd hgood
  obtain ⟨m,hm,e,he⟩:=tcCover 7 (by decide) Q ht hα hd
  let Good (A:Finset (Fin 7)) :=
    2≤A.card ∧ A.card≤3 ∧ Q.IsIndepSet (A:Set (Fin 7)) ∧
    (∀ B⊆univ\A,Q.IsIndepSet (B:Set (Fin 7))→B.card≤2)
  have hmodel (i j:Fin 7):tcMask m i j=true↔Q.Adj (e.symm i) (e.symm j):=by
    have H:=he (e.symm i) (e.symm j)
    rw [e.apply_symm_apply,e.apply_symm_apply] at H
    exact H.symm
  have hsupport (A:Finset (Fin 7)) (hA:Good A):
      ∃ s:Fin 128,tcSet s=A.map e.toEmbedding ∧ tcSOK m s:=by
    obtain ⟨s,hs⟩:=tcSetFor (A.map e.toEmbedding)
    refine ⟨s,hs,?_⟩
    unfold tcSOK
    rw [hs]
    dsimp only
    rw [card_map]
    refine ⟨hA.1,hA.2.1,?_,?_⟩
    · intro i j hi hj
      obtain ⟨u,hu,rfl⟩:=mem_map.mp hi
      obtain ⟨v,hv,rfl⟩:=mem_map.mp hj
      apply Bool.eq_false_iff.mpr
      intro h
      have had:Q.Adj u v:=(he _ _).mpr h
      exact hA.2.2.1 hu hv had.ne had
    · intro i j k hij hjk hi hj hk h
      let x:=e.symm i
      let y:=e.symm j
      let z:=e.symm k
      have hx:x∉A:=fun h=>hi (mem_map.mpr ⟨x,h,by simp [x]⟩)
      have hy:y∉A:=fun h=>hj (mem_map.mpr ⟨y,h,by simp [y]⟩)
      have hz:z∉A:=fun h=>hk (mem_map.mpr ⟨z,h,by simp [z]⟩)
      have hxy:x≠y:=e.symm.injective.ne hij.ne
      have hyz:y≠z:=e.symm.injective.ne hjk.ne
      have hxz:x≠z:=e.symm.injective.ne (hij.trans hjk).ne
      have h1:¬Q.Adj x y:=fun had=>Bool.noConfusion (((hmodel i j).mpr had).symm.trans h.1)
      have h2:¬Q.Adj x z:=fun had=>Bool.noConfusion (((hmodel i k).mpr had).symm.trans h.2.1)
      have h3:¬Q.Adj y z:=fun had=>Bool.noConfusion (((hmodel j k).mpr had).symm.trans h.2.2)
      let T:Finset (Fin 7):={x,y,z}
      have hT:T.card=3:=by simp [T,hxy,hyz,hxz]
      have hsub:T⊆univ\A:=by
        intro a ha
        simp only [T,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl|rfl
        · exact mem_sdiff.mpr ⟨mem_univ _,hx⟩
        · exact mem_sdiff.mpr ⟨mem_univ _,hy⟩
        · exact mem_sdiff.mpr ⟨mem_univ _,hz⟩
      have hI:Q.IsIndepSet (T:Set (Fin 7)):=by
        intro u hu v hv hne had
        simp only [T,mem_coe,mem_insert,mem_singleton] at hu hv
        rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
        all_goals first
          | exact hne rfl
          | exact h1 had
          | exact h1 had.symm
          | exact h2 had
          | exact h2 had.symm
          | exact h3 had
          | exact h3 had.symm
      have H:=hA.2.2.2 T hsub hI
      omega
  obtain ⟨A,hA⟩:=hgood
  obtain ⟨s,hs,hst⟩:=hsupport A hA
  obtain ⟨v,hv,hall⟩:=tcMandatoryMask m hm ⟨s,hst⟩
  refine ⟨e.symm v,?_,?_⟩
  · let T:Finset (Fin 7):=univ.filter fun j=>tcMask m v j=true
    have hcard:T.card=tcDeg m v:=rfl
    have heT:T.map e.symm.toEmbedding=Q.neighborFinset (e.symm v):=by
      ext z
      simp only [T,mem_map,mem_filter,mem_univ,true_and,mem_neighborFinset]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact (hmodel v i).mp hi
      · intro hz
        refine ⟨e z,?_,e.symm_apply_apply z⟩
        have H:Q.Adj (e.symm v) (e.symm (e z)):=by simpa using hz
        exact (hmodel _ _).mpr H
    have H:=congrArg Finset.card heT
    rw [card_map,hcard,card_neighborFinset_eq_degree] at H
    exact H ▸ hv
  · intro B hB
    obtain ⟨s,hs,hst⟩:=hsupport B hB
    have H:=hall s hst
    rw [hs] at H
    obtain ⟨x,hx,hxe⟩:=mem_map.mp H
    have heq:x=e.symm v:=by
      apply e.injective
      rw [e.apply_symm_apply]
      exact hxe
    exact heq ▸ hx
