import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Independent six-set with five singleton attachments. The private
leaves are distinct by Hall exchange and triangle-freeness. The only
remaining triangle-free five-vertex exterior models are the four-star,
complete bipartite two-three graph, and five-cycle. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check0:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (0*64+k.val)) → good (Fin.ofNat 1024 (0*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (0*64+k.val)) := by
  let row0:Fin 64→Nat := ![11632976746000, 11632976746000, 11632975632160, 11632976749825, 11632690419760, 11632692651265, 11632407442690, 11631718458625, 11559675976000, 11559679321345, 11559394112770, 11558989227265, 11486379672835, 11485975897345, 11412961457410, 0, 11632974522145, 11632976746000, 11632975632160, 0, 11632685504560, 11631717328645, 11631718438405, 0, 11559671060800, 11558988097285, 11558989207045, 0, 11485968762115, 11485121381635, 11412392150275, 0, 11632689309745, 11632692647440, 11632970716960, 11631432120325, 11632690419760, 0, 11631434339845, 0, 11486941829440, 11485973657605, 11558983202050, 11558135821570, 11485975877125, 0, 11412677358850, 0, 11632122230290, 11631718454800, 11631718434325, 0, 11631434335765, 0, 11631718438405, 0, 11631711319570, 11630863939090, 11412386125060, 0, 11412670223620, 0, 11630861695015, 0]
  exact ⟨row0,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check1:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (1*64+k.val)) → good (Fin.ofNat 1024 (1*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (1*64+k.val)) := by
  let row1:Fin 64→Nat := ![11559674865985, 11559679317520, 11560241485600, 11558417680645, 11487227041840, 11485688449285, 11631712433410, 11631149151490, 11559675976000, 0, 11558421009925, 0, 11485691778565, 0, 11412961457410, 0, 11559108900370, 11558989223440, 11558989202965, 0, 11558982088210, 11557850609170, 11412387235075, 0, 11558421005845, 0, 11558989207045, 0, 11412955432195, 0, 11557847255335, 0, 11486094460435, 11485975893520, 11485967648275, 11484836169235, 11485975873045, 0, 11412672443650, 0, 11485691774485, 0, 11412956542210, 0, 11485975877125, 0, 11484832811320, 0, 11339947013650, 0, 11339377706515, 0, 11339662915090, 0, 11631145793575, 0, 11339947013650, 0, 11558131353895, 0, 11485116909880, 0, 0, 0]
  exact ⟨row1,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check2:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (2*64+k.val)) → good (Fin.ofNat 1024 (2*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (2*64+k.val)) := by
  let row2:Fin 64→Nat := ![11632404101170, 11632971830800, 11632407435040, 11631148021765, 11632406321200, 11631149131525, 0, 0, 11413928499520, 11558984312065, 11412960327685, 11558421030145, 11412961437445, 11485691798785, 0, 0, 11632122226465, 11630862809110, 11631717340960, 0, 11631149123365, 11631717328645, 0, 0, 11631711315745, 11485115356420, 11630863935265, 0, 11485683553540, 11630862809110, 0, 0, 11632121112625, 11630863918870, 11630863914790, 11631432120325, 11631432128560, 0, 0, 0, 11631426103345, 11558128686340, 11558412784900, 11630863918870, 11630862821425, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  exact ⟨row2,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check3:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (3*64+k.val)) → good (Fin.ofNat 1024 (3*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (3*64+k.val)) := by
  let row3:Fin 64→Nat := ![11340914059585, 11558984308240, 11631712425760, 11558417680645, 11631427213360, 11485688449285, 0, 0, 11558417684800, 0, 11412960327685, 0, 11412961437445, 0, 0, 0, 11339945883670, 11558421026320, 11631149143840, 0, 11558411671060, 11631149131525, 0, 0, 11339945883670, 0, 11558421009925, 0, 0, 0, 0, 0, 11339946993430, 11485691794960, 11485682439700, 11631148021765, 11631148030000, 0, 0, 0, 11339946993430, 0, 0, 0, 11485691778565, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  exact ⟨row3,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check4:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (4*64+k.val)) → good (Fin.ofNat 1024 (4*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (4*64+k.val)) := by
  let row4:Fin 64→Nat := ![11559389657410, 11560242599440, 11559394105120, 11558133582085, 11414213711920, 11631713543425, 11412675119365, 11631434360065, 11559391877440, 11558135801605, 0, 0, 11412677338885, 11485975897345, 0, 0, 11559108896545, 11557848369430, 11558988109600, 0, 11558982084385, 11485116466435, 11557850605345, 0, 11558135793445, 11558988097285, 0, 0, 11485968762115, 11557848369430, 0, 0, 11341199271985, 11631713539600, 11558983194400, 11631432120325, 11631432128560, 0, 11412675119365, 0, 11558412769600, 11485973657605, 0, 0, 11485975877125, 0, 0, 0, 11339660675350, 11631434356240, 11558135813920, 0, 11339660675350, 0, 11631434339845, 0, 11631426110995, 11558135801605, 0, 0, 0, 0, 0, 0]
  exact ⟨row4,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check5:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (5*64+k.val)) → good (Fin.ofNat 1024 (5*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (5*64+k.val)) := by
  let row5:Fin 64→Nat := ![11559106668865, 11557850588950, 11557850584870, 11558417680645, 11558411659585, 11631143126275, 11631427224835, 11557850588950, 11558417684800, 0, 0, 0, 11557848377665, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11339662894870, 11485975893520, 11485967648275, 11558133582085, 11485975873045, 0, 0, 0, 11558133586240, 0, 0, 0, 11485975877125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  exact ⟨row5,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check6:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (6*64+k.val)) → good (Fin.ofNat 1024 (6*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (6*64+k.val)) := by
  let row6:Fin 64→Nat := ![11413080016675, 11412953204515, 11412961449760, 11411821725475, 11412961429285, 11485686883585, 0, 0, 11412677330725, 11485970982145, 0, 0, 11412961437445, 11411819481400, 0, 0, 11339947009825, 11339092494115, 0, 0, 11339662911265, 11631431006230, 0, 0, 11339947009825, 11558416566550, 0, 0, 11412387678520, 0, 0, 0, 11339946989350, 11485686879760, 11412677351200, 11631432120325, 11631432128560, 0, 0, 0, 11339946989350, 0, 0, 0, 11412677338885, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  exact ⟨row6,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check7:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (7*64+k.val)) → good (Fin.ofNat 1024 (7*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (7*64+k.val)) := by
  let row7:Fin 64→Nat := ![11339662890790, 11485970978320, 11412961449760, 11558417680645, 11412961429285, 0, 0, 0, 11558417684800, 0, 0, 0, 11412961437445, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11339946993430, 11339090250040, 11339374348600, 0, 11339662894870, 0, 0, 0, 11339946993430, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  exact ⟨row7,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check8:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (8*64+k.val)) → good (Fin.ofNat 1024 (8*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (8*64+k.val)) := by
  let row8:Fin 64→Nat := ![11486375217475, 11487229269520, 11414214825760, 11631718458625, 11486379661360, 11485120252165, 11412391020805, 11631718458625, 11486378547520, 11485121361925, 11412392130565, 11558989227265, 0, 0, 0, 0, 11341200385825, 11631718454800, 11631717340960, 0, 11485968750640, 11631717328645, 11631718438405, 0, 11485683538240, 11558988097285, 11558989207045, 0, 0, 0, 0, 0, 11486094452785, 11484835039510, 11485967640625, 11558130906370, 11485973665840, 0, 11484836161585, 0, 11485121349685, 11485973657605, 11558983202050, 11484835039510, 0, 0, 0, 0, 11339376576790, 11631718454800, 11631718434325, 0, 11485121370160, 0, 11631718438405, 0, 11631711319570, 11485121361925, 0, 0, 0, 0, 0, 0]
  exact ⟨row8,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check9:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (9*64+k.val)) → good (Fin.ofNat 1024 (9*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (9*64+k.val)) := by
  let row9:Fin 64→Nat := ![11486093338945, 11484836149270, 11485682428225, 11631144236290, 11484836141110, 11485688449285, 11631712433410, 11484836149270, 11485688453440, 0, 11484835047745, 0, 0, 0, 0, 0, 11339377686550, 11558989223440, 11558989202965, 0, 11558982088210, 11485120252165, 0, 0, 11485120256320, 0, 11558989207045, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  exact ⟨row9,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check10:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (10*64+k.val)) → good (Fin.ofNat 1024 (10*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (10*64+k.val)) := by
  let row10:Fin 64→Nat := ![11413080012850, 11412953200690, 11411820595495, 11558416114945, 11412960335920, 11411821721650, 0, 0, 11412392118325, 11558984312065, 11412960327685, 11411820595495, 0, 0, 0, 0, 11339091364135, 11558416111120, 11631717340960, 0, 11412392138800, 11631717328645, 0, 0, 11631711315745, 0, 11412392130565, 0, 0, 0, 0, 0, 11339945895985, 11339092490290, 11339377698865, 11631716214550, 0, 0, 0, 0, 11339945895985, 11485687335190, 11412672891175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  exact ⟨row10,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check11:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (11*64+k.val)) → good (Fin.ofNat 1024 (11*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (11*64+k.val)) := by
  let row11:Fin 64→Nat := ![11339377678390, 11558984308240, 11631712425760, 0, 11412960335920, 11485688449285, 0, 0, 11485688453440, 0, 11412960327685, 0, 0, 0, 0, 0, 11339945883670, 11339091364135, 11339377686550, 0, 11339659561255, 0, 0, 0, 11339945883670, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  exact ⟨row11,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check12:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (12*64+k.val)) → good (Fin.ofNat 1024 (12*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (12*64+k.val)) := by
  let row12:Fin 64→Nat := ![11413078899010, 11412667988290, 11411821705255, 11631429444865, 11411821701175, 11631713543425, 11412675119365, 11411821705255, 11412675123520, 11411820607810, 0, 0, 0, 0, 0, 0, 11339092473895, 11631429441040, 11558988109600, 0, 11558982084385, 0, 11412391020805, 0, 11412391024960, 11558988097285, 0, 0, 0, 0, 0, 0, 11339092469815, 11631713539600, 11558983194400, 0, 11485973665840, 0, 11412675119365, 0, 11412675123520, 11485973657605, 0, 0, 0, 0, 0, 0, 11339660675350, 11339092473895, 11339376576790, 0, 11339660675350, 0, 0, 0, 11339944769575, 0, 0, 0, 0, 0, 0, 0]
  exact ⟨row12,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check13:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (13*64+k.val)) → good (Fin.ofNat 1024 (13*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (13*64+k.val)) := by
  let row13:Fin 64→Nat := ![11339660683585, 11339091376450, 11339376585025, 11558986983190, 11339660683585, 11485972543510, 11412958099495, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  exact ⟨row13,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check14:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (14*64+k.val)) → good (Fin.ofNat 1024 (14*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (14*64+k.val)) := by
  let row14:Fin 64→Nat := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  exact ⟨row14,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_check15:
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∃ row:Fin 64→Nat,∀ k:Fin 64,triFree (Fin.ofNat 1024 (15*64+k.val)) → good (Fin.ofNat 1024 (15*64+k.val)) (row k) ∨ bad (Fin.ofNat 1024 (15*64+k.val)) := by
  let row15:Fin 64→Nat := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  exact ⟨row15,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_completePair :
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∀ (g:Fin 16) (k:Fin 64) (h:triFree (Fin.ofNat 1024 (g.val*64+k.val))), (∃ n,good (Fin.ofNat 1024 (g.val*64+k.val)) n) ∨ bad (Fin.ofNat 1024 (g.val*64+k.val)) := by
  intro pairBit core triFree deg bad edge decode mask good
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  intro g k h
  fin_cases g
  · obtain ⟨r,hr⟩:=packed_check0
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check1
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check2
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check3
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check4
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check5
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check6
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check7
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check8
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check9
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check10
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check11
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check12
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check13
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check14
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh
  · obtain ⟨r,hr⟩:=packed_check15
    rcases hr k h with hh|hh
    · exact Or.inl ⟨_,hh⟩
    · exact Or.inr hh

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_complete :
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∀ (e:Fin 1024) (h:triFree e), (∃ n,good e n)∨bad e := by
  intro pairBit core triFree deg bad edge decode mask good
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  have completePair : ∀ (g:Fin 16) (k:Fin 64) (h:triFree (Fin.ofNat 1024 (g.val*64+k.val))), (∃ n,good (Fin.ofNat 1024 (g.val*64+k.val)) n) ∨ bad (Fin.ofNat 1024 (g.val*64+k.val)) := packed_completePair
  have complete (e:Fin 1024) (h:triFree e):(∃ n,good e n)∨bad e:=by
    let g:Fin 16:=⟨e.val/64,by omega⟩
    let k:Fin 64:=⟨e.val%64,by omega⟩
    have he:Fin.ofNat 1024 (g.val*64+k.val)=e:=by
      apply Fin.ext
      change (e.val/64*64+e.val%64)%1024=e.val
      omega
    exact he ▸ completePair g k (he.symm ▸ h)
  exact @complete

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_hall_exchange :
  ∀ (C : SimpleGraph (Fin 21))
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤6)
    (S : Finset (Fin 21)) (hS : S.card=6) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (U R : Finset (Fin 21)) (hU : C.IsIndepSet (U : Set (Fin 21)))
    (hUS : Disjoint U S) (hR : R⊆S)
    (hN : ∀ u∈U,∀ s∈S,C.Adj u s → s∈R), U.card≤R.card := by
  have hall_exchange (C : SimpleGraph (Fin 21))
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤6)
      (S : Finset (Fin 21)) (hS : S.card=6) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (U R : Finset (Fin 21)) (hU : C.IsIndepSet (U : Set (Fin 21)))
      (hUS : Disjoint U S) (hR : R⊆S)
      (hN : ∀ u∈U,∀ s∈S,C.Adj u s → s∈R) : U.card≤R.card := by
    classical
    let W := (S\R)∪U
    have hdis : Disjoint (S\R) U := hUS.symm.mono_left sdiff_subset
    have hWI : C.IsIndepSet (W : Set (Fin 21)) := by
      intro a ha b hb hne hab
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
      · exact hI (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hne hab
      · exact (mem_sdiff.mp ha).2 (hN b hb a (mem_sdiff.mp ha).1 hab.symm)
      · exact (mem_sdiff.mp hb).2 (hN a ha b (mem_sdiff.mp hb).1 hab)
      · exact hU ha hb hne hab
    have hWc := hα W hWI
    rw [card_union_of_disjoint hdis,card_sdiff_of_subset hR,hS] at hWc
    have hr := card_le_card hR
    omega
  exact @hall_exchange

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_singleton_distinct :
  ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤6)
    (S : Finset (Fin 21)) (hS : S.card=6) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (u v p q : Fin 21) (hu : u∉S) (hv : v∉S) (huv : u≠v)
    (hp : S.filter (C.Adj u)={p}) (hq : S.filter (C.Adj v)={q}), p≠q := by
  have hall_exchange : ∀ (C : SimpleGraph (Fin 21))
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤6)
      (S : Finset (Fin 21)) (hS : S.card=6) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (U R : Finset (Fin 21)) (hU : C.IsIndepSet (U : Set (Fin 21)))
      (hUS : Disjoint U S) (hR : R⊆S)
      (hN : ∀ u∈U,∀ s∈S,C.Adj u s → s∈R), U.card≤R.card := @packed_hall_exchange
  have singleton_distinct (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤6)
      (S : Finset (Fin 21)) (hS : S.card=6) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (u v p q : Fin 21) (hu : u∉S) (hv : v∉S) (huv : u≠v)
      (hp : S.filter (C.Adj u)={p}) (hq : S.filter (C.Adj v)={q}) : p≠q := by
    classical
    intro h
    subst q
    have hp' : p∈S.filter (C.Adj u) := by rw [hp]; simp
    have hq' : p∈S.filter (C.Adj v) := by rw [hq]; simp
    have hup := (mem_filter.mp hp').2
    have hvp := (mem_filter.mp hq').2
    have hnp : ¬C.Adj u v := (C.isIndepSet_neighborSet_of_triangleFree ht p) hup.symm hvp.symm huv
    let U : Finset (Fin 21) := {u,v}
    let R : Finset (Fin 21) := {p}
    have hUI : C.IsIndepSet (U : Set (Fin 21)) := by
      intro a ha b hb hne hab
      simp only [U,Finset.mem_coe,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact hne rfl
      · exact hnp hab
      · exact hnp hab.symm
      · exact hne rfl
    have hUS : Disjoint U S := by simp [U,hu,hv]
    have hRS : R⊆S := by simpa [R] using (mem_filter.mp hp').1
    have hN : ∀ a∈U, ∀ s∈S, C.Adj a s → s∈R := by
      intro a ha s hs had
      simp only [U,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · change s∈({p}:Finset (Fin 21)); exact hp ▸ mem_filter.mpr ⟨hs,had⟩
      · change s∈({p}:Finset (Fin 21)); exact hq ▸ mem_filter.mpr ⟨hs,had⟩
    have hh:=hall_exchange C hα S hS hI U R hUI hUS hRS hN
    simp [U,R,huv] at hh
  exact @singleton_distinct

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_raw_bit :
  let rawEncode (p:Fin 10→Bool):Fin 1024:=
    ⟨(BitVec.ofBoolListLE (List.ofFn p)).toNat,
      by simpa using (BitVec.toNat_lt_twoPow_of_le (x:=BitVec.ofBoolListLE (List.ofFn p)) (n:=10) (by simp))⟩
  ∀ (p:Fin 10→Bool) (i:Fin 10), (rawEncode p).val.testBit i.val=p i := by
  intro rawEncode
  have raw_bit (p:Fin 10→Bool) (i:Fin 10):(rawEncode p).val.testBit i.val=p i:=by
    unfold rawEncode
    rw [BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE]
    rw [List.getD_eq_getElem (List.ofFn p) false (by simpa using i.isLt),List.getElem_ofFn]
  exact @raw_bit

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_raw_exists :
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  ∀ (C:SimpleGraph (Fin 21)) (x:Fin 5 ↪ Fin 21), ∃ e:Fin 1024,∀ i j:Fin 5,core e i j=true↔C.Adj (x i) (x j) := by
  intro pairBit core
  let rawEncode (p:Fin 10→Bool):Fin 1024:=
    ⟨(BitVec.ofBoolListLE (List.ofFn p)).toNat,
      by simpa using (BitVec.toNat_lt_twoPow_of_le (x:=BitVec.ofBoolListLE (List.ofFn p)) (n:=10) (by simp))⟩
  have raw_bit : ∀ (p:Fin 10→Bool) (i:Fin 10), (rawEncode p).val.testBit i.val=p i := @packed_raw_bit
  have raw_exists (C:SimpleGraph (Fin 21)) (x:Fin 5 ↪ Fin 21):
      ∃ e:Fin 1024,∀ i j:Fin 5,core e i j=true↔C.Adj (x i) (x j):=by
    classical
    let p:Fin 10→Bool:=![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))]
    refine ⟨rawEncode p,?_⟩
    intro i j
    have he:core (rawEncode p) i j=if i=j then false else p (pairBit i j):=by unfold core;rw [raw_bit]
    rw [he]
    fin_cases i <;> fin_cases j <;> simp [p,pairBit] <;> exact adj_comm C _ _
  exact @raw_exists

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_bad_actual :
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let exteriorBad (C:SimpleGraph (Fin 21)) (x:Fin 5 ↪ Fin 21):Prop :=
    (∃ i:Fin 5,((univ : Finset (Fin 5)).filter (fun j=>C.Adj (x i) (x j))).card=4) ∨
      (∀ i:Fin 5,2 ≤ ((univ : Finset (Fin 5)).filter (fun j=>C.Adj (x i) (x j))).card)
  ∀ (C:SimpleGraph (Fin 21)) (x:Fin 5 ↪ Fin 21) (e:Fin 1024)
    (he:∀ i j,core e i j=true↔C.Adj (x i) (x j)) (hb:bad e), exteriorBad C x := by
  intro pairBit core deg bad exteriorBad
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  have bad_actual (C:SimpleGraph (Fin 21)) (x:Fin 5 ↪ Fin 21) (e:Fin 1024)
      (he:∀ i j,core e i j=true↔C.Adj (x i) (x j)) (hb:bad e):exteriorBad C x:=by
    classical
    have hd (i:Fin 5):deg e i=((univ : Finset (Fin 5)).filter (fun j=>C.Adj (x i) (x j))).card:=by
      unfold deg
      congr 1
      ext j
      simp only [mem_filter,mem_univ,true_and,he]
    rcases hb with ⟨i,hi⟩|h
    · exact Or.inl ⟨i,(hd i).symm.trans hi⟩
    · exact Or.inr (fun i=>hd i ▸ h i)
  exact @bad_actual

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_lift :
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let target : SimpleGraph (Fin 11) :=
    {Adj:=fun i j=>i≠j∧mask i j=false, symm:=⟨fun i j h=>⟨h.1.symm,by simpa [mask,min_comm,max_comm] using h.2⟩⟩,loopless:=⟨by simp⟩}
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  ∀ (C:SimpleGraph (Fin 21)) (e:Fin 1024) (n:Nat) (hn:good e n)
    (g:Fin 11 ↪ Fin 21) (he:∀ i j,C.Adj (g i) (g j)→edge e i j=true), target ⊑ Cᶜ := by
  intro pairBit core edge decode mask target good
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  have lift (C:SimpleGraph (Fin 21)) (e:Fin 1024) (n:Nat) (hn:good e n)
      (g:Fin 11 ↪ Fin 21) (he:∀ i j,C.Adj (g i) (g j)→edge e i j=true):target ⊑ Cᶜ:=by
    let f:Fin 11 ↪ Fin 21:=⟨g ∘ decode n,g.injective.comp hn.1⟩
    refine ⟨⟨⟨f,?_⟩,f.injective⟩⟩
    intro i j h
    obtain ⟨hne,hbit⟩:=h
    exact ⟨f.injective.ne hne,fun hc=>Bool.noConfusion (hbit.symm.trans (hn.2 i j (he _ _ hc)))⟩
  exact @lift

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_five_singleton :
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let target : SimpleGraph (Fin 11) :=
    {Adj:=fun i j=>i≠j∧mask i j=false, symm:=⟨fun i j h=>⟨h.1.symm,by simpa [mask,min_comm,max_comm] using h.2⟩⟩,loopless:=⟨by simp⟩}
  let exteriorBad (C:SimpleGraph (Fin 21)) (x:Fin 5 ↪ Fin 21):Prop :=
    (∃ i:Fin 5,((univ : Finset (Fin 5)).filter (fun j=>C.Adj (x i) (x j))).card=4) ∨
      (∀ i:Fin 5,2 ≤ ((univ : Finset (Fin 5)).filter (fun j=>C.Adj (x i) (x j))).card)
  ∀ (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (ha:∀ S:Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21))→S.card≤6)
    (S:Finset (Fin 21)) (hS:S.card=6) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (x:Fin 5 ↪ Fin 21) (hx:∀ i,x i∉S) (hs:∀ i,(S.filter (C.Adj (x i))).card=1), target ⊑ Cᶜ∨exteriorBad C x := by
  intro mask target exteriorBad
  let pairBit (i j:Fin 5):Fin 10 :=
    (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] : Fin 5→Fin 5→Fin 10) i j
  let core (e:Fin 1024) (i j:Fin 5):Bool := if i=j then false else e.val.testBit (pairBit i j).val
  let triFree (e:Fin 1024):Prop := ∀ i j k:Fin 5, ¬(core e i j=true ∧ core e i k=true ∧ core e j k=true)
  letI inst_triFree (e:Fin 1024):Decidable (triFree e):=by unfold triFree;infer_instance
  let deg (e:Fin 1024) (i:Fin 5):Nat:=((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card
  let bad (e:Fin 1024):Prop := (∃ i:Fin 5,deg e i=4)∨(∀ i:Fin 5,2 ≤ deg e i)
  letI inst_bad (e:Fin 1024):Decidable (bad e):=by unfold bad;infer_instance
  let edge (e:Fin 1024) (i j:Fin 11):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u<5 then decide (v=u+5) else false
  let decode (n:Nat) (i:Fin 11):Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let good (e:Fin 1024) (n:Nat):Prop :=
    Function.Injective (decode n) ∧ ∀ i j:Fin 11, edge e (decode n i) (decode n j)=true → mask i j=true
  letI inst_good (e:Fin 1024) (n:Nat):Decidable (good e n):=by unfold good;infer_instance
  have complete : ∀ (e:Fin 1024) (h:triFree e), (∃ n,good e n)∨bad e := @packed_complete
  have singleton_distinct : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤6)
      (S : Finset (Fin 21)) (hS : S.card=6) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (u v p q : Fin 21) (hu : u∉S) (hv : v∉S) (huv : u≠v)
      (hp : S.filter (C.Adj u)={p}) (hq : S.filter (C.Adj v)={q}), p≠q := @packed_singleton_distinct
  have raw_exists : ∀ (C:SimpleGraph (Fin 21)) (x:Fin 5 ↪ Fin 21), ∃ e:Fin 1024,∀ i j:Fin 5,core e i j=true↔C.Adj (x i) (x j) := @packed_raw_exists
  have bad_actual : ∀ (C:SimpleGraph (Fin 21)) (x:Fin 5 ↪ Fin 21) (e:Fin 1024)
      (he:∀ i j,core e i j=true↔C.Adj (x i) (x j)) (hb:bad e), exteriorBad C x := @packed_bad_actual
  have lift : ∀ (C:SimpleGraph (Fin 21)) (e:Fin 1024) (n:Nat) (hn:good e n)
      (g:Fin 11 ↪ Fin 21) (he:∀ i j,C.Adj (g i) (g j)→edge e i j=true), target ⊑ Cᶜ := @packed_lift
  have five_singleton (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
      (ha:∀ S:Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21))→S.card≤6)
      (S:Finset (Fin 21)) (hS:S.card=6) (hI:C.IsIndepSet (S : Set (Fin 21)))
      (x:Fin 5 ↪ Fin 21) (hx:∀ i,x i∉S) (hs:∀ i,(S.filter (C.Adj (x i))).card=1):
      target ⊑ Cᶜ∨exteriorBad C x:=by
    classical
    obtain ⟨e,he⟩:=raw_exists C x
    have ht':triFree e:=by
      intro i j k h
      have h1: C.Adj (x i) (x j):=(he i j).mp h.1
      have h2: C.Adj (x i) (x k):=(he i k).mp h.2.1
      have h3: C.Adj (x j) (x k):=(he j k).mp h.2.2
      exact (C.isIndepSet_neighborSet_of_triangleFree ht (x i)) h1 h2 h3.ne h3
    rcases complete e ht' with ⟨n,hn⟩|hb
    · left
      have hex (i:Fin 5):∃ y,S.filter (C.Adj (x i))={y}:=card_eq_one.mp (hs i)
      choose y hy using hex
      have hyS (i:Fin 5):y i∈S:=by
        have hh:y i∈S.filter (C.Adj (x i)):=by rw [hy i];simp
        exact (mem_filter.mp hh).1
      have hyi:Function.Injective y:=by
        intro i j h
        by_contra hne
        exact singleton_distinct C ht ha S hS hI (x i) (x j) (y i) (y j) (hx _) (hx _) (x.injective.ne hne) (hy i) (hy j) h
      let T:=univ.image y
      have hTS:T⊆S:=by
        intro v hv
        obtain ⟨i,_,rfl⟩:=mem_image.mp hv
        exact hyS i
      have hT:T.card=5:=by simp [T,card_image_of_injective _ hyi]
      obtain ⟨z,hz⟩:=card_pos.mp (show 0<(S\T).card by rw [card_sdiff_of_subset hTS,hT,hS] <;> decide)
      have hzS:z∈S:=(mem_sdiff.mp hz).1
      have hzY (i:Fin 5):z≠y i:=by
        intro h
        exact (mem_sdiff.mp hz).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
      let f (i:Fin 11):Fin 21:=
        if hi:i.val<5 then x ⟨i.val,hi⟩ else if hj:i.val<10 then y ⟨i.val-5,by omega⟩ else z
      have fOut (i:Fin 11) (h:i.val<5):f i∉S:=by
        unfold f
        rw [dif_pos h];exact hx _
      have fIn (i:Fin 11) (h:¬i.val<5):f i∈S:=by
        unfold f
        rw [dif_neg h]
        by_cases h':i.val<10
        · rw [dif_pos h'];exact hyS _
        · rw [dif_neg h'];exact hzS
      have fi:Function.Injective f:=by
        intro i j h
        by_cases hi:i.val<5 <;> by_cases hj:j.val<5
        · have hh:x ⟨i.val,hi⟩=x ⟨j.val,hj⟩:=by simpa [f,hi,hj] using h
          exact Fin.ext (congrArg (fun z:Fin 5=>z.val) (x.injective hh))
        · exact (fOut i hi (h.symm ▸ fIn j hj)).elim
        · exact (fOut j hj (h ▸ fIn i hi)).elim
        · by_cases hi':i.val<10 <;> by_cases hj':j.val<10
          · have hh:y ⟨i.val-5,by omega⟩=y ⟨j.val-5,by omega⟩:=by simpa [f,hi,hj,hi',hj'] using h
            have hh:=congrArg Fin.val (hyi hh)
            change i.val-5=j.val-5 at hh
            exact Fin.ext (by omega)
          · exact (hzY ⟨i.val-5,by omega⟩ (by simpa [f,hi,hj,hi',hj'] using h.symm)).elim
          · exact (hzY ⟨j.val-5,by omega⟩ (by simpa [f,hi,hj,hi',hj'] using h)).elim
          · exact Fin.ext (by omega)
      let g:Fin 11 ↪ Fin 21:=⟨f,fi⟩
      have hsym (i j:Fin 11):edge e i j=edge e j i:=by
        by_cases h:i=j
        · subst j;rfl
        · simp only [edge,if_neg h,if_neg (Ne.symm h)];rw [min_comm,max_comm]
      have ordered (i j:Fin 11) (hij:i<j) (had:C.Adj (f i) (f j)):edge e i j=true:=by
        have hlt:i.val<j.val:=hij
        simp only [edge,if_neg hij.ne,min_eq_left hij.le,max_eq_right hij.le]
        by_cases hj:j.val<5
        · have hi:i.val<5:=by omega
          rw [if_pos hj]
          have hh:C.Adj (x ⟨i.val,hi⟩) (x ⟨j.val,hj⟩):=by simpa [f,hi,hj] using had
          have hi':Fin.ofNat 5 i.val=⟨i.val,hi⟩:=by apply Fin.ext;exact Nat.mod_eq_of_lt hi
          have hj':Fin.ofNat 5 j.val=⟨j.val,hj⟩:=by apply Fin.ext;exact Nat.mod_eq_of_lt hj
          rw [hi',hj'];exact (he _ _).mpr hh
        rw [if_neg hj]
        by_cases hi:i.val<5
        · rw [if_pos hi]
          have hmem:f j∈S.filter (C.Adj (x ⟨i.val,hi⟩)):=mem_filter.mpr ⟨fIn j hj,by simpa [f,hi] using had⟩
          have hY:f j=y ⟨i.val,hi⟩:=by rw [hy ⟨i.val,hi⟩] at hmem;exact mem_singleton.mp hmem
          by_cases hj':j.val<10
          · have hh:=congrArg Fin.val (hyi (by simpa [f,hj,hj'] using hY))
            change j.val-5=i.val at hh
            exact decide_eq_true (by omega)
          · exact (hzY ⟨i.val,hi⟩ (by simpa [f,hj,hj'] using hY)).elim
        · exact (hI (fIn i hi) (fIn j hj) had.ne had).elim
      apply lift C e n hn g
      intro i j had
      by_cases hij:i<j
      · exact ordered i j hij had
      · have hne:i≠j:=fun h=>had.ne (congrArg g h)
        rw [hsym]
        exact ordered j i (lt_of_le_of_ne (le_of_not_gt hij) hne.symm) had.symm
    · exact Or.inr (bad_actual C x e he hb)
  exact @five_singleton
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤6) →
    (∀ S:Finset (Fin 21),S.card=6→C.IsIndepSet (S : Set (Fin 21))→(((univ : Finset (Fin 21))\S).filter (fun u=>(S.filter (C.Adj u)).card=1)).card≤4) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤6) →
    (∃ S:Finset (Fin 21),S.card=6∧C.IsIndepSet (S : Set (Fin 21))∧5≤(((univ : Finset (Fin 21))\S).filter (fun u=>(S.filter (C.Adj u)).card=1)).card) →
    (∀ (S:Finset (Fin 21)) (x:Fin 5 ↪ Fin 21),S.card=6→C.IsIndepSet (S : Set (Fin 21))→
      (∀ i,x i∉S)→(∀ i,(S.filter (C.Adj (x i))).card=1)→
      ((∃ i:Fin 5,((univ : Finset (Fin 5)).filter (fun j=>C.Adj (x i) (x j))).card=4) ∨
    (∀ i:Fin 5,2 ≤ ((univ : Finset (Fin 5)).filter (fun j=>C.Adj (x i) (x j))).card))) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  let mask (i j:Fin 11):Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  let target : SimpleGraph (Fin 11) :=
    {Adj:=fun i j=>i≠j∧mask i j=false, symm:=⟨fun i j h=>⟨h.1.symm,by simpa [mask,min_comm,max_comm] using h.2⟩⟩,loopless:=⟨by simp⟩}
  classical
  intro h1 h2 C ht hd ha
  by_cases h5:∃ S:Finset (Fin 21),S.card=6∧C.IsIndepSet (S : Set (Fin 21))∧5≤(((univ : Finset (Fin 21))\S).filter (fun u=>(S.filter (C.Adj u)).card=1)).card
  · by_contra hn
    change ¬target ⊑ Cᶜ at hn
    apply hn
    apply h2 C ht hd ha h5
    intro S x hS hI hx hs
    exact (packed_five_singleton C ht ha S hS hI x hx hs).resolve_left hn
  · apply h1 C ht hd ha
    intro S hS hI
    by_contra hh
    exact h5 ⟨S,hS,hI,by omega⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
