import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! For the first two masks, extend the three-vertex C5 obstruction
by allowing attachment three. Five exterior vertices with at least two
low vertices cannot all have attachment at most three in the residual. -/
open Finset SimpleGraph
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1
open scoped Classical

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf0_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 0) || decide (bad l 0) || valid 0 l 0 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 6, 0, 8, 1, 5, 2, 3, 4, 7]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 11, 8, 0, 7, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 8, 11, 6, 0, 7, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 7] => [9, 8, 10, 7, 11, 0, 1, 5, 2, 3, 6, 4]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 10, 11, 7, 0, 8, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 0, 4, 5, 6] => [9, 7, 10, 8, 11, 0, 1, 5, 2, 3, 6, 4]
    | [0, 0, 0, 0, 0, 0, 4, 5, 7] => [9, 7, 10, 8, 11, 0, 1, 5, 2, 3, 6, 4]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 7, 11, 8, 0, 6, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 7] => [9, 7, 10, 8, 11, 0, 1, 5, 2, 3, 6, 4]
    | [0, 0, 0, 0, 0, 0, 4, 7, 7] => [9, 7, 10, 8, 11, 0, 1, 5, 2, 3, 6, 4]
    | [0, 0, 0, 0, 0, 0, 5, 5, 6] => [9, 6, 10, 7, 11, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 5, 6, 6] => [9, 6, 10, 7, 11, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 5, 6, 7] => [9, 6, 10, 7, 11, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 6, 11, 7, 5, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 10, 0, 5, 3, 8, 4, 11, 6, 7, 1, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 8, 11, 6, 5, 7, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 7] => [9, 5, 10, 8, 11, 7, 0, 4, 1, 2, 6, 3]
    | [0, 0, 0, 0, 0, 1, 4, 5, 6] => [9, 5, 10, 7, 11, 8, 0, 4, 1, 2, 6, 3]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 7, 11, 8, 5, 6, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 6, 7] => [9, 5, 10, 7, 11, 8, 0, 4, 1, 2, 6, 3]
    | [0, 0, 0, 0, 0, 1, 5, 6, 6] => [5, 9, 6, 10, 7, 11, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 6, 5, 8, 0, 4, 1, 2, 3, 7]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 11, 8, 5, 7, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 5, 11, 8, 0, 6, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 7] => [9, 8, 10, 5, 11, 7, 0, 4, 1, 2, 6, 3]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 10, 11, 7, 5, 8, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 0, 2, 4, 5, 6] => [9, 7, 10, 8, 11, 0, 3, 4, 1, 2, 6, 5]
    | [0, 0, 0, 0, 0, 2, 4, 5, 7] => [9, 7, 10, 8, 11, 0, 3, 4, 1, 2, 6, 5]
    | [0, 0, 0, 0, 0, 2, 5, 5, 6] => [9, 6, 10, 7, 11, 8, 0, 4, 1, 2, 3, 5]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 5] => [9, 5, 10, 8, 11, 7, 0, 4, 1, 2, 6, 3]
    | [0, 0, 0, 0, 0, 3, 4, 4, 6] => [9, 5, 10, 8, 11, 7, 0, 4, 1, 2, 6, 3]
    | [0, 0, 0, 0, 0, 3, 4, 4, 7] => [9, 5, 10, 8, 11, 7, 0, 4, 1, 2, 6, 3]
    | [0, 0, 0, 0, 0, 3, 4, 5, 6] => [9, 5, 10, 7, 11, 8, 0, 4, 1, 2, 6, 3]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [9, 4, 10, 8, 2, 5, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [10, 9, 4, 7, 5, 8, 3, 11, 6, 0, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 5, 11, 6, 4, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 10, 5, 4, 2, 8, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 10, 5, 11, 8, 4, 6, 7, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 7] => [9, 4, 10, 8, 11, 7, 2, 3, 0, 1, 6, 5]
    | [0, 0, 0, 0, 1, 2, 4, 5, 6] => [9, 4, 10, 7, 11, 8, 2, 3, 0, 1, 6, 5]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 3, 4, 4, 6] => [9, 4, 10, 8, 2, 5, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 4, 8, 5, 2, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 10, 4, 8, 5, 2, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 10, 4, 7, 5, 8, 3, 11, 6, 0, 1, 2]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 3, 7, 8, 0, 1, 2, 4]
    | [0, 0, 0, 0, 2, 3, 4, 4, 5] => [9, 5, 10, 8, 11, 7, 2, 3, 0, 1, 6, 4]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 4, 7, 8, 0, 1, 2, 5]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [9, 3, 10, 8, 1, 4, 2, 11, 6, 7, 0, 5]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 10, 4, 3, 5, 8, 2, 11, 6, 7, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 10, 4, 3, 5, 8, 2, 11, 6, 7, 0, 1]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [9, 3, 10, 11, 6, 5, 7, 8, 0, 1, 2, 4]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 2, 6, 11, 7, 3, 8, 10, 4, 5, 0, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf0_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 0) || decide (bad l 0) || valid 1 l 0 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 8, 0, 1, 4, 5, 2, 6, 7, 3]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 11, 8, 0, 1, 4, 5, 2, 6, 7, 3]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 8, 11, 6, 0, 7, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 7] => [9, 8, 10, 0, 11, 1, 4, 5, 2, 6, 7, 3]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 7, 10, 8, 11, 0, 1, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 5, 6] => [9, 7, 10, 0, 11, 1, 4, 5, 2, 6, 8, 3]
    | [0, 0, 0, 0, 0, 0, 4, 5, 7] => [9, 7, 10, 8, 11, 0, 1, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 7, 11, 8, 0, 6, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 7] => [9, 8, 10, 0, 11, 1, 4, 5, 2, 6, 7, 3]
    | [0, 0, 0, 0, 0, 0, 4, 7, 7] => [9, 7, 10, 8, 11, 0, 1, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 5, 5, 6] => [9, 6, 10, 7, 11, 0, 1, 5, 2, 8, 3, 4]
    | [0, 0, 0, 0, 0, 0, 5, 6, 6] => [9, 6, 10, 0, 11, 1, 4, 5, 2, 7, 8, 3]
    | [0, 0, 0, 0, 0, 0, 5, 6, 7] => [9, 6, 10, 8, 11, 0, 1, 5, 2, 7, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 11, 5, 0, 8, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 5, 10, 8, 11, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 8, 5, 6, 11, 7, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 7] => [9, 5, 10, 8, 11, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 5, 6] => [9, 5, 10, 7, 11, 0, 3, 4, 1, 6, 8, 2]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 7, 5, 8, 11, 6, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 6, 7] => [9, 5, 10, 8, 11, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 1, 5, 6, 6] => [9, 5, 10, 6, 11, 0, 3, 4, 1, 7, 8, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 8, 5, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 11, 8, 5, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 5, 11, 8, 0, 6, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 7] => [9, 8, 10, 7, 11, 0, 3, 4, 1, 5, 6, 2]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 7, 10, 8, 11, 0, 3, 4, 1, 5, 6, 2]
    | [0, 0, 0, 0, 0, 2, 4, 5, 6] => [9, 7, 10, 8, 11, 0, 3, 4, 1, 5, 6, 2]
    | [0, 0, 0, 0, 0, 2, 4, 5, 7] => [9, 7, 10, 8, 11, 0, 3, 4, 1, 5, 6, 2]
    | [0, 0, 0, 0, 0, 2, 5, 5, 6] => [9, 6, 10, 7, 11, 0, 3, 4, 1, 5, 8, 2]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 5] => [9, 5, 10, 8, 11, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 3, 4, 4, 6] => [9, 5, 10, 8, 11, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 3, 4, 4, 7] => [9, 5, 10, 8, 11, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 3, 4, 5, 6] => [9, 5, 10, 7, 11, 0, 3, 4, 1, 6, 8, 2]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 4, 10, 5, 11, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [9, 4, 10, 5, 11, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [9, 4, 10, 5, 11, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 11, 4, 5, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 4, 10, 8, 11, 7, 2, 3, 0, 5, 6, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 10, 5, 4, 8, 11, 6, 7, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 7] => [9, 4, 10, 8, 11, 7, 2, 3, 0, 5, 6, 1]
    | [0, 0, 0, 0, 1, 2, 4, 5, 6] => [9, 4, 10, 7, 11, 8, 2, 3, 0, 5, 6, 1]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 4, 10, 5, 11, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 3, 4, 4, 6] => [9, 4, 10, 5, 11, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 4, 7, 5, 8, 3, 11, 6, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 10, 4, 8, 5, 7, 3, 11, 6, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 7, 10, 8, 11, 6, 2, 3, 0, 4, 5, 1]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 3, 7, 8, 0, 4, 1, 2]
    | [0, 0, 0, 0, 2, 3, 4, 4, 5] => [9, 5, 10, 8, 11, 7, 2, 3, 0, 4, 6, 1]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [9, 4, 10, 5, 11, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 3, 10, 4, 6, 11, 7, 8, 0, 5, 1, 2]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [9, 3, 11, 4, 1, 8, 2, 10, 5, 6, 7, 0]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 2, 7, 8, 0, 4, 5, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 3, 10, 8, 1, 7, 2, 11, 6, 4, 5, 0]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [9, 3, 10, 5, 6, 11, 7, 8, 0, 4, 1, 2]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 2, 10, 3, 6, 11, 7, 8, 0, 4, 5, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf1_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 1) || decide (bad l 1) || valid 0 l 1 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 6, 0, 8, 1, 5, 2, 3, 4, 7]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 11, 8, 0, 7, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 8, 11, 6, 0, 7, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 10, 11, 7, 0, 8, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 7, 11, 8, 0, 6, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 6, 11, 7, 5, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 10, 0, 5, 3, 8, 4, 11, 6, 7, 1, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 8, 11, 6, 5, 7, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 7, 11, 8, 5, 6, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 6, 5, 8, 0, 4, 1, 2, 3, 7]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 11, 8, 5, 7, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 5, 11, 8, 0, 6, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 10, 11, 7, 5, 8, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [10, 9, 4, 8, 5, 2, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [10, 9, 4, 8, 5, 2, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [10, 9, 4, 7, 5, 8, 3, 11, 6, 0, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 5, 11, 6, 4, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 10, 5, 4, 2, 8, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 10, 5, 11, 8, 4, 6, 7, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 4, 8, 5, 2, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 10, 4, 8, 5, 2, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 10, 4, 7, 5, 8, 3, 11, 6, 0, 1, 2]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [10, 9, 3, 5, 4, 8, 2, 11, 6, 7, 0, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [10, 9, 3, 5, 4, 8, 2, 11, 6, 7, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 10, 4, 3, 5, 8, 2, 11, 6, 7, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 10, 4, 3, 5, 8, 2, 11, 6, 7, 0, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [2, 9, 10, 4, 3, 8, 1, 11, 6, 7, 0, 5]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf1_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 1) || decide (bad l 1) || valid 1 l 1 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 8, 0, 1, 4, 5, 2, 6, 7, 3]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 11, 8, 0, 1, 4, 5, 2, 6, 7, 3]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 8, 11, 6, 0, 7, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [10, 9, 7, 11, 8, 0, 6, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 7, 11, 8, 0, 6, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 11, 5, 0, 8, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [10, 9, 5, 11, 8, 0, 6, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 8, 5, 6, 11, 7, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 7, 5, 8, 11, 6, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 8, 5, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 11, 8, 5, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 5, 11, 8, 0, 6, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [10, 9, 7, 5, 8, 11, 6, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [10, 9, 4, 7, 5, 8, 3, 11, 6, 0, 1, 2]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [10, 9, 4, 8, 5, 7, 3, 11, 6, 0, 1, 2]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [4, 9, 10, 7, 5, 8, 3, 11, 6, 0, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 11, 4, 5, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [10, 9, 4, 5, 8, 11, 6, 7, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 10, 5, 4, 8, 11, 6, 7, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 4, 7, 5, 8, 3, 11, 6, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 10, 4, 8, 5, 7, 3, 11, 6, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [7, 9, 10, 11, 8, 2, 6, 3, 0, 4, 5, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [3, 9, 10, 7, 4, 8, 2, 11, 6, 5, 0, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [3, 9, 10, 8, 4, 7, 2, 11, 6, 5, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 3, 11, 10, 4, 8, 5, 2, 0, 6, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [3, 9, 10, 11, 8, 2, 6, 7, 0, 4, 5, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [2, 9, 10, 7, 3, 8, 1, 11, 6, 4, 5, 0]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf2_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 2) || decide (bad l 2) || valid 0 l 2 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 6, 11, 7, 0, 8, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 8, 11, 6, 0, 7, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 7, 11, 8, 0, 6, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 6, 11, 7, 5, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 8, 11, 6, 5, 7, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 7, 11, 8, 5, 6, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 5, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 5, 11, 8, 0, 6, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [9, 4, 6, 11, 7, 5, 3, 8, 10, 0, 1, 2]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [4, 9, 11, 7, 5, 8, 10, 3, 0, 1, 2, 6]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 5, 11, 6, 4, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 10, 5, 11, 8, 4, 6, 7, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 4, 10, 11, 6, 3, 7, 8, 0, 1, 2, 5]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 3, 7, 8, 0, 1, 2, 4]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 4, 7, 8, 0, 1, 2, 5]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [3, 9, 11, 8, 4, 7, 2, 10, 5, 0, 1, 6]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 5, 7, 8, 0, 1, 2, 4]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [9, 3, 10, 11, 6, 5, 7, 8, 0, 1, 2, 4]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 2, 6, 11, 7, 3, 8, 10, 4, 5, 0, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf2_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 2) || decide (bad l 2) || valid 1 l 2 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 6, 11, 7, 0, 8, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 8, 11, 6, 0, 7, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 7, 11, 8, 0, 6, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 5, 6, 11, 7, 10, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 5, 6, 11, 7, 10, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 5, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 5, 11, 8, 0, 6, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [4, 9, 11, 10, 5, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [4, 9, 11, 8, 5, 2, 10, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [4, 9, 11, 7, 5, 8, 10, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 4, 10, 11, 6, 3, 7, 8, 0, 5, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 4, 5, 11, 6, 10, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [4, 9, 11, 10, 5, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 4, 10, 11, 6, 3, 7, 8, 0, 5, 1, 2]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 3, 7, 8, 0, 4, 1, 2]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [4, 9, 11, 10, 5, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [3, 9, 11, 10, 4, 8, 5, 2, 0, 6, 7, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [3, 9, 11, 5, 4, 8, 10, 2, 0, 6, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 2, 7, 8, 0, 4, 5, 1]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [3, 9, 11, 10, 5, 8, 4, 2, 0, 6, 7, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [2, 9, 11, 10, 3, 8, 4, 5, 0, 6, 7, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf3_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 3) || decide (bad l 3) || valid 0 l 3 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 6, 11, 7, 0, 8, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 8, 11, 6, 0, 7, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 7, 11, 8, 0, 6, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 6, 11, 7, 5, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 8, 11, 6, 5, 7, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 7, 11, 8, 5, 6, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 5, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 5, 11, 8, 0, 6, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [6, 10, 9, 11, 7, 5, 8, 3, 0, 1, 2, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [8, 10, 9, 11, 6, 5, 7, 3, 0, 1, 2, 4]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [7, 10, 9, 11, 8, 5, 6, 3, 0, 1, 2, 4]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 5, 11, 6, 4, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 10, 5, 11, 8, 4, 6, 7, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [0, 4, 10, 9, 2, 8, 3, 11, 6, 7, 1, 5]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [5, 10, 9, 11, 6, 4, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [5, 10, 9, 11, 8, 4, 6, 7, 0, 1, 2, 3]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [3, 4, 10, 9, 1, 8, 2, 11, 6, 7, 0, 5]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [2, 4, 10, 9, 3, 8, 1, 11, 6, 7, 0, 5]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf3_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 3) || decide (bad l 3) || valid 1 l 3 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 6, 11, 7, 0, 8, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 8, 11, 6, 0, 7, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 7, 11, 8, 0, 6, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [10, 9, 11, 8, 5, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [10, 9, 11, 8, 5, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [5, 9, 10, 8, 11, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 5, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 5, 11, 8, 0, 6, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [6, 10, 9, 11, 7, 2, 8, 3, 0, 4, 5, 1]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [8, 10, 9, 11, 6, 2, 7, 3, 0, 4, 5, 1]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [7, 10, 9, 11, 8, 2, 6, 3, 0, 4, 5, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [10, 9, 11, 5, 4, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [4, 9, 10, 7, 11, 8, 2, 3, 0, 5, 6, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [0, 6, 11, 9, 2, 5, 3, 10, 4, 7, 8, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [5, 10, 9, 11, 6, 2, 7, 8, 0, 3, 4, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [5, 10, 9, 11, 8, 2, 6, 7, 0, 3, 4, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [3, 6, 11, 9, 1, 5, 2, 10, 4, 7, 8, 0]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [2, 6, 11, 9, 3, 5, 1, 10, 4, 7, 8, 0]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf4_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 4) || decide (bad l 4) || valid 0 l 4 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 6, 0, 8, 1, 5, 2, 3, 4, 7]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 11, 8, 0, 7, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 10, 11, 7, 0, 8, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 5, 0, 10, 3, 8, 4, 11, 6, 7, 1, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 6, 5, 8, 0, 4, 1, 2, 3, 7]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 11, 8, 5, 7, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 10, 11, 7, 5, 8, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 4, 10, 11, 6, 3, 7, 8, 0, 1, 2, 5]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 4, 5, 10, 2, 8, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 4, 10, 11, 6, 3, 7, 8, 0, 1, 2, 5]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 8, 11, 10, 4, 7, 5, 3, 0, 1, 2, 6]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 7, 11, 10, 4, 8, 5, 3, 0, 1, 2, 6]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 3, 7, 8, 0, 1, 2, 4]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 4, 7, 8, 0, 1, 2, 5]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 5, 7, 8, 0, 1, 2, 4]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 3, 4, 10, 5, 8, 2, 11, 6, 7, 0, 1]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [9, 3, 10, 11, 6, 5, 7, 8, 0, 1, 2, 4]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 2, 6, 11, 7, 3, 8, 10, 4, 5, 0, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf4_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 4) || decide (bad l 4) || valid 1 l 4 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 8, 0, 1, 4, 5, 2, 6, 7, 3]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 11, 8, 0, 1, 4, 5, 2, 6, 7, 3]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 7, 11, 8, 0, 10, 1, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 11, 5, 0, 8, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 5, 11, 8, 0, 10, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 8, 5, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 11, 8, 5, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 7, 11, 8, 5, 10, 0, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 4, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 11, 4, 5, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 4, 11, 8, 5, 10, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 4, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 4, 10, 11, 6, 3, 7, 8, 0, 5, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 8, 11, 10, 4, 2, 5, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 7, 11, 8, 4, 10, 5, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 3, 7, 8, 0, 4, 1, 2]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [9, 4, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 3, 10, 4, 6, 11, 7, 8, 0, 5, 1, 2]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 2, 7, 8, 0, 4, 5, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 3, 11, 8, 4, 10, 5, 2, 0, 6, 7, 1]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [9, 3, 10, 5, 6, 11, 7, 8, 0, 4, 1, 2]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 2, 10, 3, 6, 11, 7, 8, 0, 4, 5, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf5_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 5) || decide (bad l 5) || valid 0 l 5 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 6, 0, 8, 1, 5, 2, 3, 4, 7]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 11, 8, 0, 7, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 10, 11, 7, 0, 8, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 5, 0, 10, 3, 8, 4, 11, 6, 7, 1, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 5, 0, 10, 3, 8, 4, 11, 6, 7, 1, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 6, 5, 8, 0, 4, 1, 2, 3, 7]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 11, 8, 5, 7, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 10, 11, 7, 5, 8, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [0, 4, 9, 10, 2, 8, 3, 11, 6, 7, 1, 5]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 4, 5, 10, 2, 8, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 4, 5, 10, 2, 8, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 6, 11, 10, 4, 8, 5, 3, 0, 1, 2, 7]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 8, 11, 10, 4, 7, 5, 3, 0, 1, 2, 6]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 7, 11, 10, 4, 8, 5, 3, 0, 1, 2, 6]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [5, 3, 9, 10, 1, 8, 2, 11, 6, 7, 0, 4]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 3, 4, 10, 5, 8, 2, 11, 6, 7, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 3, 4, 10, 5, 8, 2, 11, 6, 7, 0, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [4, 2, 9, 10, 5, 8, 1, 11, 6, 7, 0, 3]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf5_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 5) || decide (bad l 5) || valid 1 l 5 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 8, 0, 1, 4, 5, 2, 6, 7, 3]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 11, 8, 0, 1, 4, 5, 2, 6, 7, 3]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [10, 9, 7, 11, 8, 0, 6, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 11, 5, 0, 8, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [10, 9, 5, 11, 8, 0, 6, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 8, 5, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 11, 8, 5, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [7, 9, 10, 11, 8, 0, 6, 4, 1, 5, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [0, 6, 11, 10, 2, 5, 3, 9, 4, 7, 8, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 11, 4, 5, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [4, 9, 10, 11, 8, 3, 6, 7, 0, 5, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 6, 11, 10, 4, 2, 5, 3, 0, 7, 8, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 8, 11, 10, 4, 2, 5, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [7, 9, 10, 11, 8, 2, 6, 3, 0, 4, 5, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [5, 6, 11, 10, 1, 4, 2, 9, 3, 7, 8, 0]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 3, 11, 10, 4, 8, 5, 2, 0, 6, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [3, 9, 10, 11, 8, 2, 6, 7, 0, 4, 5, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [4, 6, 11, 10, 5, 3, 1, 9, 2, 7, 8, 0]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf6_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 6) || decide (bad l 6) || valid 0 l 6 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 0, 10, 11, 6, 1, 7, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 4, 10, 11, 6, 3, 7, 8, 0, 1, 2, 5]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 4, 10, 11, 6, 3, 7, 8, 0, 1, 2, 5]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 3, 7, 8, 0, 1, 2, 4]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 4, 7, 8, 0, 1, 2, 5]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 5, 7, 8, 0, 1, 2, 4]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [9, 3, 10, 11, 6, 5, 7, 8, 0, 1, 2, 4]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 2, 6, 11, 7, 3, 8, 10, 4, 5, 0, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certf6_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen false 9 0).all (fun l=> !(admissible false l 6) || decide (bad l 6) || valid 1 l 6 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 0, 10, 11, 6, 1, 7, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 0, 7, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [4, 9, 11, 10, 5, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 4, 10, 11, 6, 3, 7, 8, 0, 5, 1, 2]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [4, 9, 11, 10, 5, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 4, 10, 11, 6, 3, 7, 8, 0, 5, 1, 2]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 3, 7, 8, 0, 4, 1, 2]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [4, 9, 11, 10, 5, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [3, 9, 11, 10, 4, 8, 5, 2, 0, 6, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 2, 7, 8, 0, 4, 5, 1]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [3, 9, 11, 10, 5, 8, 4, 2, 0, 6, 7, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [2, 9, 11, 10, 3, 8, 4, 5, 0, 6, 7, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certt0_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen true 9 0).all (fun l=> !(admissible true l 0) || decide (bad l 0) || valid 0 l 0 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 6, 6, 6] => [9, 6, 10, 7, 11, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 6, 6, 7] => [9, 6, 10, 7, 11, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 6, 7, 7] => [9, 6, 10, 7, 11, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 6, 6, 6] => [9, 5, 6, 10, 7, 11, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 6, 6, 7] => [5, 9, 8, 10, 6, 11, 7, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 6, 6] => [9, 7, 10, 8, 11, 0, 3, 4, 1, 2, 6, 5]
    | [0, 0, 0, 0, 0, 2, 4, 6, 7] => [9, 7, 10, 8, 11, 0, 3, 4, 1, 2, 6, 5]
    | [0, 0, 0, 0, 0, 2, 4, 7, 7] => [9, 7, 10, 8, 11, 0, 3, 4, 1, 2, 6, 5]
    | [0, 0, 0, 0, 0, 2, 5, 6, 6] => [9, 6, 10, 7, 11, 8, 0, 4, 1, 2, 3, 5]
    | [0, 0, 0, 0, 0, 2, 5, 6, 7] => [9, 6, 10, 7, 11, 8, 0, 4, 1, 2, 3, 5]
    | [0, 0, 0, 0, 0, 3, 4, 6, 6] => [9, 5, 10, 7, 11, 8, 0, 4, 1, 2, 6, 3]
    | [0, 0, 0, 0, 0, 3, 4, 6, 7] => [9, 5, 10, 7, 11, 8, 0, 4, 1, 2, 6, 3]
    | [0, 0, 0, 0, 0, 3, 5, 6, 6] => [5, 9, 6, 10, 7, 11, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 6, 6, 6] => [4, 9, 5, 10, 6, 11, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 6, 6] => [9, 4, 10, 7, 11, 8, 2, 3, 0, 1, 6, 5]
    | [0, 0, 0, 0, 1, 2, 4, 6, 7] => [9, 4, 10, 7, 11, 8, 2, 3, 0, 1, 6, 5]
    | [0, 0, 0, 0, 1, 2, 5, 6, 6] => [4, 9, 6, 10, 5, 11, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 3, 4, 6, 6] => [4, 9, 5, 10, 6, 11, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 6] => [9, 8, 10, 4, 11, 7, 2, 3, 0, 1, 6, 5]
    | [0, 0, 0, 0, 2, 2, 4, 4, 7] => [9, 8, 10, 4, 11, 7, 2, 3, 0, 1, 6, 5]
    | [0, 0, 0, 0, 2, 2, 4, 5, 6] => [9, 7, 10, 8, 11, 5, 2, 3, 0, 1, 6, 4]
    | [0, 0, 0, 0, 2, 2, 4, 5, 7] => [9, 7, 10, 8, 11, 5, 2, 3, 0, 1, 6, 4]
    | [0, 0, 0, 0, 2, 2, 5, 5, 6] => [9, 6, 11, 8, 2, 7, 3, 10, 4, 5, 0, 1]
    | [0, 0, 0, 0, 2, 3, 4, 4, 6] => [9, 5, 10, 8, 11, 7, 2, 3, 0, 1, 6, 4]
    | [0, 0, 0, 0, 2, 3, 4, 4, 7] => [9, 5, 10, 8, 11, 7, 2, 3, 0, 1, 6, 4]
    | [0, 0, 0, 0, 2, 3, 4, 5, 6] => [9, 5, 10, 7, 11, 8, 2, 3, 0, 1, 6, 4]
    | [0, 0, 0, 0, 3, 3, 4, 4, 6] => [9, 4, 10, 8, 2, 5, 3, 11, 6, 7, 0, 1]
    | [0, 0, 0, 1, 1, 2, 4, 6, 6] => [3, 9, 10, 7, 4, 8, 2, 11, 6, 0, 1, 5]
    | [0, 0, 0, 1, 2, 2, 4, 4, 6] => [9, 3, 10, 8, 1, 5, 2, 11, 6, 7, 0, 4]
    | [0, 0, 0, 1, 2, 2, 4, 4, 7] => [9, 3, 10, 8, 1, 5, 2, 11, 6, 7, 0, 4]
    | [0, 0, 0, 1, 2, 2, 4, 5, 6] => [9, 3, 11, 8, 1, 7, 2, 10, 4, 5, 0, 6]
    | [0, 0, 0, 1, 2, 3, 4, 4, 6] => [9, 3, 10, 8, 1, 5, 2, 11, 6, 7, 0, 4]
    | [0, 0, 0, 2, 2, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 5, 7, 8, 0, 1, 2, 4]
    | [0, 0, 0, 2, 2, 2, 4, 4, 5] => [9, 3, 10, 8, 1, 5, 2, 11, 6, 7, 0, 4]
    | [0, 0, 0, 2, 2, 2, 4, 5, 5] => [9, 7, 11, 10, 3, 8, 4, 5, 0, 1, 2, 6]
    | [0, 0, 0, 2, 2, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 4, 7, 8, 0, 1, 2, 3]
    | [0, 0, 0, 2, 2, 3, 4, 4, 5] => [9, 5, 10, 8, 1, 4, 2, 11, 6, 7, 0, 3]
    | [0, 0, 0, 2, 3, 3, 4, 4, 4] => [9, 4, 10, 11, 6, 5, 7, 8, 0, 1, 2, 3]
    | [0, 0, 1, 1, 2, 2, 4, 4, 6] => [2, 9, 10, 8, 3, 5, 1, 11, 6, 7, 0, 4]
    | [0, 0, 1, 2, 2, 2, 4, 4, 4] => [9, 2, 3, 10, 4, 8, 5, 11, 6, 7, 0, 1]
    | [0, 0, 1, 2, 2, 2, 4, 4, 5] => [9, 2, 3, 10, 4, 8, 5, 11, 6, 7, 0, 1]
    | [0, 0, 1, 2, 2, 3, 4, 4, 4] => [9, 2, 6, 11, 7, 5, 8, 10, 3, 4, 0, 1]
    | [0, 1, 1, 2, 2, 2, 4, 4, 4] => [3, 1, 9, 10, 4, 8, 5, 11, 6, 7, 0, 2]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem certt0_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∃ f:List Nat→List Nat, (gen true 9 0).all (fun l=> !(admissible true l 0) || decide (bad l 0) || valid 1 l 0 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 6, 6, 6] => [9, 6, 10, 0, 11, 1, 4, 5, 2, 7, 8, 3]
    | [0, 0, 0, 0, 0, 0, 6, 6, 7] => [9, 8, 10, 0, 11, 1, 4, 5, 2, 6, 7, 3]
    | [0, 0, 0, 0, 0, 0, 6, 7, 7] => [9, 7, 10, 8, 11, 0, 1, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 1, 6, 6, 6] => [9, 5, 10, 8, 11, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 1, 6, 6, 7] => [9, 5, 10, 8, 11, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 6, 6] => [9, 5, 10, 8, 11, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 6, 7] => [9, 8, 10, 7, 11, 0, 3, 4, 1, 5, 6, 2]
    | [0, 0, 0, 0, 0, 2, 4, 7, 7] => [9, 7, 10, 8, 11, 0, 3, 4, 1, 5, 6, 2]
    | [0, 0, 0, 0, 0, 2, 5, 6, 6] => [9, 6, 10, 8, 11, 0, 3, 4, 1, 5, 7, 2]
    | [0, 0, 0, 0, 0, 2, 5, 6, 7] => [9, 6, 10, 8, 11, 0, 3, 4, 1, 5, 7, 2]
    | [0, 0, 0, 0, 0, 3, 4, 6, 6] => [9, 5, 10, 8, 11, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 3, 4, 6, 7] => [9, 5, 10, 8, 11, 0, 3, 4, 1, 6, 7, 2]
    | [0, 0, 0, 0, 0, 3, 5, 6, 6] => [9, 5, 10, 6, 11, 0, 3, 4, 1, 7, 8, 2]
    | [0, 0, 0, 0, 1, 1, 6, 6, 6] => [9, 4, 10, 5, 11, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 6, 6] => [9, 4, 10, 7, 11, 8, 2, 3, 0, 5, 6, 1]
    | [0, 0, 0, 0, 1, 2, 4, 6, 7] => [9, 4, 10, 8, 11, 7, 2, 3, 0, 5, 6, 1]
    | [0, 0, 0, 0, 1, 2, 5, 6, 6] => [9, 4, 10, 6, 11, 8, 2, 3, 0, 5, 7, 1]
    | [0, 0, 0, 0, 1, 3, 4, 6, 6] => [9, 4, 10, 5, 11, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 6] => [9, 4, 10, 7, 11, 8, 2, 3, 0, 5, 6, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 7] => [9, 8, 10, 6, 11, 7, 2, 3, 0, 4, 5, 1]
    | [0, 0, 0, 0, 2, 2, 4, 5, 6] => [9, 7, 10, 6, 11, 8, 2, 3, 0, 4, 5, 1]
    | [0, 0, 0, 0, 2, 2, 4, 5, 7] => [9, 7, 10, 8, 11, 6, 2, 3, 0, 4, 5, 1]
    | [0, 0, 0, 0, 2, 2, 5, 5, 6] => [9, 6, 10, 7, 11, 8, 2, 3, 0, 4, 5, 1]
    | [0, 0, 0, 0, 2, 3, 4, 4, 6] => [9, 5, 10, 7, 11, 8, 2, 3, 0, 4, 6, 1]
    | [0, 0, 0, 0, 2, 3, 4, 4, 7] => [9, 5, 10, 8, 11, 7, 2, 3, 0, 4, 6, 1]
    | [0, 0, 0, 0, 2, 3, 4, 5, 6] => [9, 5, 10, 7, 11, 8, 2, 3, 0, 4, 6, 1]
    | [0, 0, 0, 0, 3, 3, 4, 4, 6] => [9, 4, 10, 5, 11, 8, 2, 3, 0, 6, 7, 1]
    | [0, 0, 0, 1, 1, 2, 4, 6, 6] => [3, 9, 10, 7, 4, 8, 2, 11, 6, 5, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 6] => [9, 3, 10, 8, 1, 7, 2, 11, 6, 4, 5, 0]
    | [0, 0, 0, 1, 2, 2, 4, 4, 7] => [9, 3, 10, 8, 1, 7, 2, 11, 6, 4, 5, 0]
    | [0, 0, 0, 1, 2, 2, 4, 5, 6] => [9, 3, 10, 7, 1, 8, 2, 11, 6, 4, 5, 0]
    | [0, 0, 0, 1, 2, 3, 4, 4, 6] => [9, 3, 11, 5, 1, 8, 2, 10, 4, 6, 7, 0]
    | [0, 0, 0, 2, 2, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 2, 7, 8, 0, 4, 5, 1]
    | [0, 0, 0, 2, 2, 2, 4, 4, 5] => [9, 3, 10, 8, 1, 7, 2, 11, 6, 4, 5, 0]
    | [0, 0, 0, 2, 2, 2, 4, 5, 5] => [9, 7, 11, 8, 3, 10, 4, 5, 0, 6, 1, 2]
    | [0, 0, 0, 2, 2, 3, 4, 4, 4] => [9, 5, 10, 11, 6, 2, 7, 8, 0, 3, 4, 1]
    | [0, 0, 0, 2, 2, 3, 4, 4, 5] => [9, 5, 10, 8, 1, 7, 2, 11, 6, 3, 4, 0]
    | [0, 0, 0, 2, 3, 3, 4, 4, 4] => [9, 4, 10, 5, 6, 11, 7, 8, 0, 3, 1, 2]
    | [0, 0, 1, 1, 2, 2, 4, 4, 6] => [2, 9, 10, 8, 3, 7, 1, 11, 6, 4, 5, 0]
    | [0, 0, 1, 2, 2, 2, 4, 4, 4] => [9, 2, 10, 11, 6, 5, 7, 8, 0, 3, 4, 1]
    | [0, 0, 1, 2, 2, 2, 4, 4, 5] => [9, 2, 11, 8, 3, 10, 4, 5, 0, 6, 7, 1]
    | [0, 0, 1, 2, 2, 3, 4, 4, 4] => [9, 2, 10, 5, 6, 11, 7, 8, 0, 3, 4, 1]
    | [0, 1, 1, 2, 2, 2, 4, 4, 4] => [6, 3, 10, 11, 7, 2, 8, 9, 1, 4, 5, 0]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert_cover :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  ∀ (b:Bool) (m:Fin 4) (hm:m.val<2) (l:List Nat) (e:Fin 7), l∈gen b 9 0 → admissible b l e.val=true → (∃ f:List Nat,valid m l e.val f=true)∨bad l e.val := by
  intro targetMask pairBit adjB valid weight low gen feasible bad admissible
  have lift (b:Bool) (m:Fin 4) (l:List Nat) (e:Fin 7) (hl:l∈gen b 9 0) (ha:admissible b l e.val=true)
      (f:List Nat→List Nat)
      (h:(gen b 9 0).all (fun l=> !(admissible b l e.val) || decide (bad l e.val) || valid m l e.val (f l))=true):
      (∃ f:List Nat,valid m l e.val f=true)∨bad l e.val:=by
    have hh:=List.all_eq_true.mp h l hl
    by_cases hb:bad l e.val
    · exact Or.inr hb
    · exact Or.inl ⟨_,by simpa [ha,hb] using hh⟩
  intro b m hm l e hl ha
  cases b
  · fin_cases e <;> fin_cases m
    all_goals try (exact False.elim ((by decide : ¬ (2:Fin 4).val<2) hm))
    all_goals try (exact False.elim ((by decide : ¬ (3:Fin 4).val<2) hm))
    · obtain ⟨f,h⟩:=certf0_0
      exact lift false 0 l 0 hl ha f h
    · obtain ⟨f,h⟩:=certf0_1
      exact lift false 1 l 0 hl ha f h
    · obtain ⟨f,h⟩:=certf1_0
      exact lift false 0 l 1 hl ha f h
    · obtain ⟨f,h⟩:=certf1_1
      exact lift false 1 l 1 hl ha f h
    · obtain ⟨f,h⟩:=certf2_0
      exact lift false 0 l 2 hl ha f h
    · obtain ⟨f,h⟩:=certf2_1
      exact lift false 1 l 2 hl ha f h
    · obtain ⟨f,h⟩:=certf3_0
      exact lift false 0 l 3 hl ha f h
    · obtain ⟨f,h⟩:=certf3_1
      exact lift false 1 l 3 hl ha f h
    · obtain ⟨f,h⟩:=certf4_0
      exact lift false 0 l 4 hl ha f h
    · obtain ⟨f,h⟩:=certf4_1
      exact lift false 1 l 4 hl ha f h
    · obtain ⟨f,h⟩:=certf5_0
      exact lift false 0 l 5 hl ha f h
    · obtain ⟨f,h⟩:=certf5_1
      exact lift false 1 l 5 hl ha f h
    · obtain ⟨f,h⟩:=certf6_0
      exact lift false 0 l 6 hl ha f h
    · obtain ⟨f,h⟩:=certf6_1
      exact lift false 1 l 6 hl ha f h
  · have he:e.val=0 := by
      simp only [admissible,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at ha
      exact ha.2.2
    have hz:e=0:=Fin.ext he
    subst e
    fin_cases m
    all_goals try (exact False.elim ((by decide : ¬ (2:Fin 4).val<2) hm))
    all_goals try (exact False.elim ((by decide : ¬ (3:Fin 4).val<2) hm))
    · obtain ⟨f,h⟩:=certt0_0
      exact lift true 0 l 0 hl ha f h
    · obtain ⟨f,h⟩:=certt0_1
      exact lift true 1 l 0 hl ha f h

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem gen_complete :
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  ∀ (b:Bool) (l:List Nat) (lo:Nat), l.Pairwise (·≤·) → (∀ a∈l,lo≤a ∧ a<8) → low b l=true → l∈gen b l.length lo := by
  intro weight low gen b l lo hs hr hw
  induction l generalizing lo with
  | nil => simp [gen]
  | cons a l ih =>
    have ha := hr a (by simp)
    have hs' := List.pairwise_cons.mp hs
    have hw' : low b l=true := by
      have hmono (i:Nat): weight l i≤weight (a::l) i := by
        simp only [weight,List.filter_cons]
        split <;> simp <;> omega
      have h : weight (a::l) 0≤2 ∧ weight (a::l) 1≤(if b then 3 else 2) ∧ weight (a::l) 2≤3 := of_decide_eq_true hw
      exact decide_eq_true ⟨by have:=hmono 0;omega,by have:=hmono 1;omega,by have:=hmono 2;omega⟩
    have hL : l∈gen b l.length a := ih a hs'.2
      (fun b hb=>⟨hs'.1 b hb,(hr b (by simp [hb])).2⟩) hw'
    simp only [List.length_cons,gen,List.mem_flatMap,List.mem_filter,List.mem_map]
    exact ⟨a,⟨List.mem_range.mpr ha.2,decide_eq_true ha.1⟩,⟨l,hL,rfl⟩,hw⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem mixed :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let badActual (k:Fin 4) (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 3 ↪ Fin 23):Prop :=
    k.val<2 ∧ (
    (C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 1) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 2) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
    (C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 1) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
    (C.Adj (x 1) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 0) v ∧ C.Adj (x 2) v)))
  ∀ (b:Bool) (k:Fin 4) (hk:k.val<2) (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 23)) (hS : S.card=9) (hi : C.IsIndepSet (S : Set (Fin 23)))
    (x : Fin 3 ↪ Fin 23) (hx : ∀ i,x i∉S)
    (hd0 : (S.filter (C.Adj (x 0))).card≤2)
    (hd1 : (S.filter (C.Adj (x 1))).card≤(if b then 3 else 2))
    (hd2 : (S.filter (C.Adj (x 2))).card=3)
    (hb : b=true → (S.filter (C.Adj (x 1))).card=3 ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 1) (x 2)), targetGraph k ⊑ Cᶜ ∨ badActual k C S x := by
  intro targetMask targetGraph badActual
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 9 then
      if j < 9 then false else (l[i]!).testBit (j-9)
    else if j < 9 then (l[j]!).testBit (i-9)
    else decide (i≠j) && e.testBit (pairBit (i-9) (j-9))
  let valid (m:Fin 4) (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) ||
      !adjB l e f[i]! f[j]!))
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (b:Bool) (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤(if b then 3 else 2) ∧ weight l 2≤3)
  let gen (b:Bool) : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter (low b))
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  let bad (l:List Nat) (e:Nat):Prop :=
    (e=1 ∧ 5∈l ∧ 6∈l) ∨ (e=2 ∧ 3∈l ∧ 6∈l) ∨ (e=4 ∧ 3∈l ∧ 5∈l)
  let admissible (b:Bool) (l:List Nat) (e:Nat):Bool :=
    decide (weight l 2=3) && feasible l e && (!b || (decide (weight l 1=3) && decide (e=0)))
  let tag (p : Fin 3 → Bool) : Nat :=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)
  let code (C : SimpleGraph (Fin 23)) (x : Fin 3 ↪ Fin 23) (u : Fin 23) : Nat :=
    tag fun i=>decide (C.Adj (x i) u)
  let edge (C : SimpleGraph (Fin 23)) (x : Fin 3 ↪ Fin 23) : Nat :=
    tag ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 1) (x 2))]
  have tag_bound : ∀ (p : Fin 3 → Bool), tag p < 8 := @OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1.packed_tag_bound
  have tag_bit : ∀ (p : Fin 3 → Bool) (i : Fin 3), (tag p).testBit i.val=p i := @OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1.packed_tag_bit
  have edge_bound : ∀ (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3) (x : Fin 3 ↪ Fin 23), edge C x < 7 := @OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1.packed_edge_bound
  have edge_bit : ∀ (C : SimpleGraph (Fin 23)) (x : Fin 3 ↪ Fin 23) (i j : Fin 3) (hne : i≠j), (edge C x).testBit (pairBit i.val j.val)=decide (C.Adj (x i) (x j)) := @OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1.packed_edge_bit
  have valid_graph : ∀ (k:Fin 4) (C : SimpleGraph (Fin 23)) (S : Finset (Fin 23))
      (hi : C.IsIndepSet (S : Set (Fin 23)))
      (x : Fin 3 ↪ Fin 23) (hx : ∀ i,x i∉S)
      (l : List (Fin 23)) (hl : l.length=9) (hn : l.Nodup) (hs : ∀ u∈l,u∈S)
      (m : List Nat) (hm : m=l.map (code C x))
      (f : List Nat) (hf : valid k m (edge C x) f=true), targetGraph k ⊑ Cᶜ := @OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1.packed_valid_graph
  have gen_complete : ∀ (b:Bool) (l:List Nat) (lo:Nat), l.Pairwise (·≤·) → (∀ a∈l,lo≤a ∧ a<8) → low b l=true → l∈gen b l.length lo := gen_complete
  have cert_cover : ∀ (b:Bool) (m:Fin 4) (hm:m.val<2) (l:List Nat) (e:Fin 7), l∈gen b 9 0 → admissible b l e.val=true → (∃ f:List Nat,valid m l e.val f=true)∨bad l e.val := cert_cover
  intro b k hk C ht S hS hi x hx hd0 hd1 hd2 hb
  classical
  let l := S.toList.mergeSort (fun a b=>decide (code C x a≤code C x b))
  let m := l.map (code C x)
  have hp : l.Perm S.toList := List.mergeSort_perm _ _
  have hl : l.length=9 := hp.length_eq.trans (by simp [hS])
  have hn : l.Nodup := hp.nodup_iff.mpr S.nodup_toList
  have hs (u : Fin 23) : u∈l ↔ u∈S := hp.mem_iff.trans Finset.mem_toList
  have hml : m.length=9 := by simp [m,hl]
  have hms : m.Pairwise (·≤·) := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_mergeSort
      (le := fun a b : Fin 23=>decide (code C x a≤code C x b))
      (fun a b c hab hbc=>decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b=>by rcases le_total (code C x a) (code C x b) with h|h <;> simp [h]) _).imp
    exact fun h=>of_decide_eq_true h
  have hmr : ∀ a∈m, 0≤a ∧ a<8 := by
    intro a ha
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
    exact ⟨Nat.zero_le _,tag_bound (fun i=>decide (C.Adj (x i) v))⟩
  have hweight (j:Fin 3): weight m j.val=(S.filter (C.Adj (x j))).card := by
    change (m.filter (fun a=>a.testBit j.val)).length=_
    rw [show m=l.map (code C x) from rfl,List.filter_map,List.length_map]
    have he : (fun a=> (code C x a).testBit j.val) = (fun a=>decide (C.Adj (x j) a)) := by
      funext a; exact tag_bit (fun i=>decide (C.Adj (x i) a)) j
    change (l.filter (fun a=> (code C x a).testBit j.val)).length=_
    rw [he,(hp.filter _).length_eq,OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1.list_card]
  have h0 : weight m 0≤2 := (hweight 0).trans_le hd0
  have h1 : weight m 1≤(if b then 3 else 2) := (hweight 1).trans_le hd1
  have h2 : weight m 2=3 := (hweight 2).trans hd2
  have hlow : low b m=true := decide_eq_true ⟨h0,h1,by omega⟩
  have hgen := gen_complete b m 0 hms hmr hlow
  rw [hml] at hgen
  let e : Fin 7 := ⟨edge C x,edge_bound C ht x⟩
  have heq : e.val=edge C x := rfl
  have hfeas : feasible m e.val=true := by
    unfold feasible
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    by_cases hij : i<j
    · by_cases hb : e.val.testBit (pairBit i j)=true
      · simp only [hij,decide_true,Bool.true_and,hb,Bool.not_true,Bool.false_or]
        apply List.all_eq_true.mpr
        intro a ha
        obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ha
        let a : Fin 3 := ⟨i,List.mem_range.mp hi⟩
        let b : Fin 3 := ⟨j,List.mem_range.mp hj⟩
        have hne : a≠b := fun h=>Nat.ne_of_lt hij (congrArg Fin.val h)
        have hbit := edge_bit C x a b hne
        change e.val.testBit (pairBit i j)=decide (C.Adj (x a) (x b)) at hbit
        have hab : C.Adj (x a) (x b) := of_decide_eq_true (hbit.symm.trans hb)
        have haBit : (code C x u).testBit i=decide (C.Adj (x a) u) := tag_bit (fun i=>decide (C.Adj (x i) u)) a
        have hbBit : (code C x u).testBit j=decide (C.Adj (x b) u) := tag_bit (fun i=>decide (C.Adj (x i) u)) b
        rw [haBit,hbBit]
        by_cases hA : C.Adj (x a) u
        · have hB : ¬ C.Adj (x b) u := fun hB=>(C.isIndepSet_neighborSet_of_triangleFree ht u)
            hA.symm hB.symm (x.injective.ne hne) hab
          simp [hB]
        · simp [hA]
      · have hbf : e.val.testBit (pairBit i j)=false := Bool.eq_false_iff.mpr hb
        simp [hbf]
    · simp [hij]
  have ha:admissible b m e.val=true := by
    cases b
    · simp [admissible,h2,hfeas]
    · obtain ⟨h3,h01,h02,h12⟩:=hb rfl
      have hw:weight m 1=3 := (hweight 1).trans h3
      have hz:e.val=0:=by simp [e,edge,tag,h01,h02,h12]
      have hfeas0:feasible m 0=true:=by simpa only [hz] using hfeas
      simp [admissible,h2,hfeas0,hw,hz]
  rcases cert_cover b k hk m e hgen ha with ⟨f,hf⟩|hb
  · exact Or.inl (valid_graph k C S hi x hx l hl hn (fun u hu=>(hs u).mp hu) m rfl f hf)
  · right
    have adjT (i j:Fin 3) (hne:i≠j) (h:e.val.testBit (pairBit i.val j.val)=true):C.Adj (x i) (x j):=
      of_decide_eq_true ((edge_bit C x i j hne).symm.trans h)
    have adjF (i j:Fin 3) (hne:i≠j) (h:e.val.testBit (pairBit i.val j.val)=false):¬C.Adj (x i) (x j):=
      of_decide_eq_false ((edge_bit C x i j hne).symm.trans h)
    have shared (b:Nat) (hb:b∈m) (i j:Fin 3) (hi:b.testBit i.val=true) (hj:b.testBit j.val=true):
        ∃ u∈S,C.Adj (x i) u ∧ C.Adj (x j) u := by
      obtain ⟨u,hu,hb⟩:=List.mem_map.mp hb
      refine ⟨u,(hs u).mp hu,?_,?_⟩
      · have hbit:(code C x u).testBit i.val=true:=by rw [hb];exact hi
        exact of_decide_eq_true ((tag_bit (fun i=>decide (C.Adj (x i) u)) i).symm.trans hbit)
      · have hbit:(code C x u).testBit j.val=true:=by rw [hb];exact hj
        exact of_decide_eq_true ((tag_bit (fun i=>decide (C.Adj (x i) u)) j).symm.trans hbit)
    refine ⟨hk,?_⟩
    rcases hb with ⟨he,h5,h6⟩|⟨he,h3,h6⟩|⟨he,h3,h5⟩
    · exact Or.inl ⟨adjT 0 1 (by decide) (by rw [he];decide),
        adjF 0 2 (by decide) (by rw [he];decide),adjF 1 2 (by decide) (by rw [he];decide),
        shared 5 h5 0 2 (by decide) (by decide),shared 6 h6 1 2 (by decide) (by decide)⟩
    · exact Or.inr (Or.inl ⟨adjT 0 2 (by decide) (by rw [he];decide),
        adjF 0 1 (by decide) (by rw [he];decide),adjF 1 2 (by decide) (by rw [he];decide),
        shared 3 h3 0 1 (by decide) (by decide),shared 6 h6 1 2 (by decide) (by decide)⟩)
    · exact Or.inr (Or.inr ⟨adjT 1 2 (by decide) (by rw [he];decide),
        adjF 0 1 (by decide) (by rw [he];decide),adjF 0 2 (by decide) (by rw [he];decide),
        shared 3 h3 0 1 (by decide) (by decide),shared 5 h5 0 2 (by decide) (by decide)⟩)
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1

open Finset SimpleGraph
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem impossible2 : ∀ (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool),
  ¬ (b01=true ∧ b02=true ∧ b12=true) →
  ¬ (b01=true ∧ b03=true ∧ b13=true) →
  ¬ (b01=true ∧ b04=true ∧ b14=true) →
  ¬ (b02=true ∧ b03=true ∧ b23=true) →
  ¬ (b02=true ∧ b04=true ∧ b24=true) →
  ¬ (b03=true ∧ b04=true ∧ b34=true) →
  ¬ (b12=true ∧ b13=true ∧ b23=true) →
  ¬ (b12=true ∧ b14=true ∧ b24=true) →
  ¬ (b13=true ∧ b14=true ∧ b34=true) →
  ¬ (b23=true ∧ b24=true ∧ b34=true) →
  (if b01 then (1:Nat) else 0)+(if b02 then (1:Nat) else 0)+(if b12 then (1:Nat) else 0)=1 →
  (if b01 then (1:Nat) else 0)+(if b03 then (1:Nat) else 0)+(if b13 then (1:Nat) else 0)=1 →
  (if b01 then (1:Nat) else 0)+(if b04 then (1:Nat) else 0)+(if b14 then (1:Nat) else 0)=1 →
  (b02=true ∨ b03=true ∨ b23=true) →
  (b02=true ∨ b04=true ∨ b24=true) →
  (b03=true ∨ b04=true ∨ b34=true) →
  (b12=true ∨ b13=true ∨ b23=true) →
  (b12=true ∨ b14=true ∨ b24=true) →
  (b13=true ∨ b14=true ∨ b34=true) →
  False := by
  intro b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18
  have h0 : ([false,true].all fun b01 => [false,true].all fun b02 => [false,true].all fun b03 => [false,true].all fun b04 => [false,true].all fun b12 => [false,true].all fun b13 => [false,true].all fun b14 => [false,true].all fun b23 => [false,true].all fun b24 => [false,true].all fun b34 => !(decide (¬ (b01=true ∧ b02=true ∧ b12=true)) && decide (¬ (b01=true ∧ b03=true ∧ b13=true)) && decide (¬ (b01=true ∧ b04=true ∧ b14=true)) && decide (¬ (b02=true ∧ b03=true ∧ b23=true)) && decide (¬ (b02=true ∧ b04=true ∧ b24=true)) && decide (¬ (b03=true ∧ b04=true ∧ b34=true)) && decide (¬ (b12=true ∧ b13=true ∧ b23=true)) && decide (¬ (b12=true ∧ b14=true ∧ b24=true)) && decide (¬ (b13=true ∧ b14=true ∧ b34=true)) && decide (¬ (b23=true ∧ b24=true ∧ b34=true)) && decide ((if b01 then (1:Nat) else 0)+(if b02 then (1:Nat) else 0)+(if b12 then (1:Nat) else 0)=1) && decide ((if b01 then (1:Nat) else 0)+(if b03 then (1:Nat) else 0)+(if b13 then (1:Nat) else 0)=1) && decide ((if b01 then (1:Nat) else 0)+(if b04 then (1:Nat) else 0)+(if b14 then (1:Nat) else 0)=1) && decide ((b02=true ∨ b03=true ∨ b23=true)) && decide ((b02=true ∨ b04=true ∨ b24=true)) && decide ((b03=true ∨ b04=true ∨ b34=true)) && decide ((b12=true ∨ b13=true ∨ b23=true)) && decide ((b12=true ∨ b14=true ∨ b24=true)) && decide ((b13=true ∨ b14=true ∨ b34=true))))=true:=by decide
  have h1:=List.all_eq_true.mp h0 b01 (by cases b01 <;> decide)
  have h2:=List.all_eq_true.mp h1 b02 (by cases b02 <;> decide)
  have h3:=List.all_eq_true.mp h2 b03 (by cases b03 <;> decide)
  have h4:=List.all_eq_true.mp h3 b04 (by cases b04 <;> decide)
  have h5:=List.all_eq_true.mp h4 b12 (by cases b12 <;> decide)
  have h6:=List.all_eq_true.mp h5 b13 (by cases b13 <;> decide)
  have h7:=List.all_eq_true.mp h6 b14 (by cases b14 <;> decide)
  have h8:=List.all_eq_true.mp h7 b23 (by cases b23 <;> decide)
  have h9:=List.all_eq_true.mp h8 b24 (by cases b24 <;> decide)
  have h10:=List.all_eq_true.mp h9 b34 (by cases b34 <;> decide)
  simp [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18] at h10

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem impossible3 : ∀ (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool),
  ¬ (b01=true ∧ b02=true ∧ b12=true) →
  ¬ (b01=true ∧ b03=true ∧ b13=true) →
  ¬ (b01=true ∧ b04=true ∧ b14=true) →
  ¬ (b02=true ∧ b03=true ∧ b23=true) →
  ¬ (b02=true ∧ b04=true ∧ b24=true) →
  ¬ (b03=true ∧ b04=true ∧ b34=true) →
  ¬ (b12=true ∧ b13=true ∧ b23=true) →
  ¬ (b12=true ∧ b14=true ∧ b24=true) →
  ¬ (b13=true ∧ b14=true ∧ b34=true) →
  ¬ (b23=true ∧ b24=true ∧ b34=true) →
  (if b01 then (1:Nat) else 0)+(if b02 then (1:Nat) else 0)+(if b12 then (1:Nat) else 0)=1 →
  (if b01 then (1:Nat) else 0)+(if b03 then (1:Nat) else 0)+(if b13 then (1:Nat) else 0)=1 →
  (if b01 then (1:Nat) else 0)+(if b04 then (1:Nat) else 0)+(if b14 then (1:Nat) else 0)=1 →
  (if b02 then (1:Nat) else 0)+(if b03 then (1:Nat) else 0)+(if b23 then (1:Nat) else 0)=1 →
  (if b02 then (1:Nat) else 0)+(if b04 then (1:Nat) else 0)+(if b24 then (1:Nat) else 0)=1 →
  (b03=true ∨ b04=true ∨ b34=true) →
  (if b12 then (1:Nat) else 0)+(if b13 then (1:Nat) else 0)+(if b23 then (1:Nat) else 0)=1 →
  (if b12 then (1:Nat) else 0)+(if b14 then (1:Nat) else 0)+(if b24 then (1:Nat) else 0)=1 →
  (b13=true ∨ b14=true ∨ b34=true) →
  (b23=true ∨ b24=true ∨ b34=true) →
  False := by
  intro b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19
  have h0 : ([false,true].all fun b01 => [false,true].all fun b02 => [false,true].all fun b03 => [false,true].all fun b04 => [false,true].all fun b12 => [false,true].all fun b13 => [false,true].all fun b14 => [false,true].all fun b23 => [false,true].all fun b24 => [false,true].all fun b34 => !(decide (¬ (b01=true ∧ b02=true ∧ b12=true)) && decide (¬ (b01=true ∧ b03=true ∧ b13=true)) && decide (¬ (b01=true ∧ b04=true ∧ b14=true)) && decide (¬ (b02=true ∧ b03=true ∧ b23=true)) && decide (¬ (b02=true ∧ b04=true ∧ b24=true)) && decide (¬ (b03=true ∧ b04=true ∧ b34=true)) && decide (¬ (b12=true ∧ b13=true ∧ b23=true)) && decide (¬ (b12=true ∧ b14=true ∧ b24=true)) && decide (¬ (b13=true ∧ b14=true ∧ b34=true)) && decide (¬ (b23=true ∧ b24=true ∧ b34=true)) && decide ((if b01 then (1:Nat) else 0)+(if b02 then (1:Nat) else 0)+(if b12 then (1:Nat) else 0)=1) && decide ((if b01 then (1:Nat) else 0)+(if b03 then (1:Nat) else 0)+(if b13 then (1:Nat) else 0)=1) && decide ((if b01 then (1:Nat) else 0)+(if b04 then (1:Nat) else 0)+(if b14 then (1:Nat) else 0)=1) && decide ((if b02 then (1:Nat) else 0)+(if b03 then (1:Nat) else 0)+(if b23 then (1:Nat) else 0)=1) && decide ((if b02 then (1:Nat) else 0)+(if b04 then (1:Nat) else 0)+(if b24 then (1:Nat) else 0)=1) && decide ((b03=true ∨ b04=true ∨ b34=true)) && decide ((if b12 then (1:Nat) else 0)+(if b13 then (1:Nat) else 0)+(if b23 then (1:Nat) else 0)=1) && decide ((if b12 then (1:Nat) else 0)+(if b14 then (1:Nat) else 0)+(if b24 then (1:Nat) else 0)=1) && decide ((b13=true ∨ b14=true ∨ b34=true)) && decide ((b23=true ∨ b24=true ∨ b34=true))))=true:=by decide
  have h1:=List.all_eq_true.mp h0 b01 (by cases b01 <;> decide)
  have h2:=List.all_eq_true.mp h1 b02 (by cases b02 <;> decide)
  have h3:=List.all_eq_true.mp h2 b03 (by cases b03 <;> decide)
  have h4:=List.all_eq_true.mp h3 b04 (by cases b04 <;> decide)
  have h5:=List.all_eq_true.mp h4 b12 (by cases b12 <;> decide)
  have h6:=List.all_eq_true.mp h5 b13 (by cases b13 <;> decide)
  have h7:=List.all_eq_true.mp h6 b14 (by cases b14 <;> decide)
  have h8:=List.all_eq_true.mp h7 b23 (by cases b23 <;> decide)
  have h9:=List.all_eq_true.mp h8 b24 (by cases b24 <;> decide)
  have h10:=List.all_eq_true.mp h9 b34 (by cases b34 <;> decide)
  simp [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19] at h10

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem impossible4 : ∀ (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool),
  ¬ (b01=true ∧ b02=true ∧ b12=true) →
  ¬ (b01=true ∧ b03=true ∧ b13=true) →
  ¬ (b01=true ∧ b04=true ∧ b14=true) →
  ¬ (b02=true ∧ b03=true ∧ b23=true) →
  ¬ (b02=true ∧ b04=true ∧ b24=true) →
  ¬ (b03=true ∧ b04=true ∧ b34=true) →
  ¬ (b12=true ∧ b13=true ∧ b23=true) →
  ¬ (b12=true ∧ b14=true ∧ b24=true) →
  ¬ (b13=true ∧ b14=true ∧ b34=true) →
  ¬ (b23=true ∧ b24=true ∧ b34=true) →
  (if b01 then (1:Nat) else 0)+(if b02 then (1:Nat) else 0)+(if b12 then (1:Nat) else 0)=1 →
  (if b01 then (1:Nat) else 0)+(if b03 then (1:Nat) else 0)+(if b13 then (1:Nat) else 0)=1 →
  (if b01 then (1:Nat) else 0)+(if b04 then (1:Nat) else 0)+(if b14 then (1:Nat) else 0)=1 →
  (if b02 then (1:Nat) else 0)+(if b03 then (1:Nat) else 0)+(if b23 then (1:Nat) else 0)=1 →
  (if b02 then (1:Nat) else 0)+(if b04 then (1:Nat) else 0)+(if b24 then (1:Nat) else 0)=1 →
  (if b03 then (1:Nat) else 0)+(if b04 then (1:Nat) else 0)+(if b34 then (1:Nat) else 0)=1 →
  (if b12 then (1:Nat) else 0)+(if b13 then (1:Nat) else 0)+(if b23 then (1:Nat) else 0)=1 →
  (if b12 then (1:Nat) else 0)+(if b14 then (1:Nat) else 0)+(if b24 then (1:Nat) else 0)=1 →
  (if b13 then (1:Nat) else 0)+(if b14 then (1:Nat) else 0)+(if b34 then (1:Nat) else 0)=1 →
  (if b23 then (1:Nat) else 0)+(if b24 then (1:Nat) else 0)+(if b34 then (1:Nat) else 0)=1 →
  False := by
  intro b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19
  have h0 : ([false,true].all fun b01 => [false,true].all fun b02 => [false,true].all fun b03 => [false,true].all fun b04 => [false,true].all fun b12 => [false,true].all fun b13 => [false,true].all fun b14 => [false,true].all fun b23 => [false,true].all fun b24 => [false,true].all fun b34 => !(decide (¬ (b01=true ∧ b02=true ∧ b12=true)) && decide (¬ (b01=true ∧ b03=true ∧ b13=true)) && decide (¬ (b01=true ∧ b04=true ∧ b14=true)) && decide (¬ (b02=true ∧ b03=true ∧ b23=true)) && decide (¬ (b02=true ∧ b04=true ∧ b24=true)) && decide (¬ (b03=true ∧ b04=true ∧ b34=true)) && decide (¬ (b12=true ∧ b13=true ∧ b23=true)) && decide (¬ (b12=true ∧ b14=true ∧ b24=true)) && decide (¬ (b13=true ∧ b14=true ∧ b34=true)) && decide (¬ (b23=true ∧ b24=true ∧ b34=true)) && decide ((if b01 then (1:Nat) else 0)+(if b02 then (1:Nat) else 0)+(if b12 then (1:Nat) else 0)=1) && decide ((if b01 then (1:Nat) else 0)+(if b03 then (1:Nat) else 0)+(if b13 then (1:Nat) else 0)=1) && decide ((if b01 then (1:Nat) else 0)+(if b04 then (1:Nat) else 0)+(if b14 then (1:Nat) else 0)=1) && decide ((if b02 then (1:Nat) else 0)+(if b03 then (1:Nat) else 0)+(if b23 then (1:Nat) else 0)=1) && decide ((if b02 then (1:Nat) else 0)+(if b04 then (1:Nat) else 0)+(if b24 then (1:Nat) else 0)=1) && decide ((if b03 then (1:Nat) else 0)+(if b04 then (1:Nat) else 0)+(if b34 then (1:Nat) else 0)=1) && decide ((if b12 then (1:Nat) else 0)+(if b13 then (1:Nat) else 0)+(if b23 then (1:Nat) else 0)=1) && decide ((if b12 then (1:Nat) else 0)+(if b14 then (1:Nat) else 0)+(if b24 then (1:Nat) else 0)=1) && decide ((if b13 then (1:Nat) else 0)+(if b14 then (1:Nat) else 0)+(if b34 then (1:Nat) else 0)=1) && decide ((if b23 then (1:Nat) else 0)+(if b24 then (1:Nat) else 0)+(if b34 then (1:Nat) else 0)=1)))=true:=by decide
  have h1:=List.all_eq_true.mp h0 b01 (by cases b01 <;> decide)
  have h2:=List.all_eq_true.mp h1 b02 (by cases b02 <;> decide)
  have h3:=List.all_eq_true.mp h2 b03 (by cases b03 <;> decide)
  have h4:=List.all_eq_true.mp h3 b04 (by cases b04 <;> decide)
  have h5:=List.all_eq_true.mp h4 b12 (by cases b12 <;> decide)
  have h6:=List.all_eq_true.mp h5 b13 (by cases b13 <;> decide)
  have h7:=List.all_eq_true.mp h6 b14 (by cases b14 <;> decide)
  have h8:=List.all_eq_true.mp h7 b23 (by cases b23 <;> decide)
  have h9:=List.all_eq_true.mp h8 b24 (by cases b24 <;> decide)
  have h10:=List.all_eq_true.mp h9 b34 (by cases b34 <;> decide)
  simp [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19] at h10

open scoped Classical
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem five_profile :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let badActual (k:Fin 4) (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 3 ↪ Fin 23):Prop :=
    k.val<2 ∧ (
    (C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 1) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 2) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
    (C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 1) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
    (C.Adj (x 1) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 0) v ∧ C.Adj (x 2) v)))
  ∀ (m:Fin 4) (hm:m.val<2) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
    (q:Nat) (hq0:2≤q) (hq1:q≤4) (x:Fin 5 ↪ Fin 23) (hx:∀ i,x i∉S)
    (hl:∀ i:Fin 5,i.val<q → (S.filter (C.Adj (x i))).card≤2)
    (hd:∀ i:Fin 5,q ≤ i.val → (S.filter (C.Adj (x i))).card=3), targetGraph m ⊑ Cᶜ := by
  intro targetMask targetGraph badActual m hm C ht S hS hi q hq0 hq1 x hx hl hd
  classical
  by_contra hNo
  let d (i j:Fin 5):Bool := decide (C.Adj (x i) (x j))
  let make (i j k:Fin 5) (hij:i<j) (hjk:j<k):Fin 3 ↪ Fin 23 :=
    ⟨![x i,x j,x k],by
      have hnij:x i≠x j := x.injective.ne (ne_of_lt hij)
      have hnjk:x j≠x k := x.injective.ne (ne_of_lt hjk)
      have hnik:x i≠x k := x.injective.ne (ne_of_lt (lt_trans hij hjk))
      intro a b h
      fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega⟩
  have th (i j k:Fin 5) (hij:i<j) (hjk:j<k):¬(d i j=true∧d i k=true∧d j k=true) := by
    rintro ⟨a,b,c⟩
    exact (C.isIndepSet_neighborSet_of_triangleFree ht (x i))
      (of_decide_eq_true a) (of_decide_eq_true b) (x.injective.ne (ne_of_lt hjk)) (of_decide_eq_true c)
  have cnt (i j k:Fin 5) (hij:i<j) (hjk:j<k) (hj:j.val<q):
      (if d i j then (1:Nat) else 0)+(if d i k then 1 else 0)+(if d j k then 1 else 0)=1 := by
    let y:=make i j k hij hjk
    have hy (a:Fin 3):y a∉S:=by fin_cases a;exact hx i;exact hx j;exact hx k
    have hiq:i.val<q:=lt_trans hij hj
    have hy0:(S.filter (C.Adj (y 0))).card≤2:=hl i hiq
    have hy1:(S.filter (C.Adj (y 1))).card≤2:=hl j hj
    have hb:badActual m C S y:=by
      by_cases h:k.val<q
      · have hL (a:Fin 3):(S.filter (C.Adj (y a))).card≤2:=by
          fin_cases a
          · exact hy0
          · exact hy1
          · exact hl k h
        exact (OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1.packed_three_low m C ht S hS hi y hy hL).resolve_left hNo
      · have hy2:(S.filter (C.Adj (y 2))).card=3:=hd k (by omega)
        exact (mixed false m hm C ht S hS hi y hy hy0 hy1 hy2 (by simp)).resolve_left hNo
    have h:= OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1.packed_bad_count m C S y hb
    change (if C.Adj (x i) (x j) then (1:Nat) else 0)+(if C.Adj (x i) (x k) then 1 else 0)+(if C.Adj (x j) (x k) then 1 else 0)=1 at h
    simpa [d] using h
  have nind (i j k:Fin 5) (hij:i<j) (hjk:j<k) (hL:i.val<q) (hD:q ≤ j.val):
      d i j=true∨d i k=true∨d j k=true := by
    by_contra h
    push_neg at h
    obtain ⟨hij',hik',hjk'⟩:=h
    let y:=make i j k hij hjk
    have hy (a:Fin 3):y a∉S:=by fin_cases a;exact hx i;exact hx j;exact hx k
    have h0:(S.filter (C.Adj (y 0))).card≤2:=hl i hL
    have h1:(S.filter (C.Adj (y 1))).card=3:=hd j hD
    have h2:(S.filter (C.Adj (y 2))).card=3:=hd k (by omega)
    have h01:¬C.Adj (y 0) (y 1):=by exact of_decide_eq_false (Bool.eq_false_iff.mpr hij')
    have h02:¬C.Adj (y 0) (y 2):=by exact of_decide_eq_false (Bool.eq_false_iff.mpr hik')
    have h12:¬C.Adj (y 1) (y 2):=by exact of_decide_eq_false (Bool.eq_false_iff.mpr hjk')
    have hb:badActual m C S y:=(mixed true m hm C ht S hS hi y hy h0 (by simpa [h1]) h2 (fun _=>⟨h1,h01,h02,h12⟩)).resolve_left hNo
    have h:= OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1.packed_bad_count m C S y hb
    simp [h01,h02,h12] at h
  have hq:q=2∨q=3∨q=4:=by omega
  rcases hq with rfl|rfl|rfl
  · exact impossible2 (d 0 1) (d 0 2) (d 0 3) (d 0 4) (d 1 2) (d 1 3) (d 1 4) (d 2 3) (d 2 4) (d 3 4)
      (th 0 1 2 (by decide) (by decide))
      (th 0 1 3 (by decide) (by decide))
      (th 0 1 4 (by decide) (by decide))
      (th 0 2 3 (by decide) (by decide))
      (th 0 2 4 (by decide) (by decide))
      (th 0 3 4 (by decide) (by decide))
      (th 1 2 3 (by decide) (by decide))
      (th 1 2 4 (by decide) (by decide))
      (th 1 3 4 (by decide) (by decide))
      (th 2 3 4 (by decide) (by decide))
      (cnt 0 1 2 (by decide) (by decide) (by decide))
      (cnt 0 1 3 (by decide) (by decide) (by decide))
      (cnt 0 1 4 (by decide) (by decide) (by decide))
      (nind 0 2 3 (by decide) (by decide) (by decide) (by decide))
      (nind 0 2 4 (by decide) (by decide) (by decide) (by decide))
      (nind 0 3 4 (by decide) (by decide) (by decide) (by decide))
      (nind 1 2 3 (by decide) (by decide) (by decide) (by decide))
      (nind 1 2 4 (by decide) (by decide) (by decide) (by decide))
      (nind 1 3 4 (by decide) (by decide) (by decide) (by decide))
  · exact impossible3 (d 0 1) (d 0 2) (d 0 3) (d 0 4) (d 1 2) (d 1 3) (d 1 4) (d 2 3) (d 2 4) (d 3 4)
      (th 0 1 2 (by decide) (by decide))
      (th 0 1 3 (by decide) (by decide))
      (th 0 1 4 (by decide) (by decide))
      (th 0 2 3 (by decide) (by decide))
      (th 0 2 4 (by decide) (by decide))
      (th 0 3 4 (by decide) (by decide))
      (th 1 2 3 (by decide) (by decide))
      (th 1 2 4 (by decide) (by decide))
      (th 1 3 4 (by decide) (by decide))
      (th 2 3 4 (by decide) (by decide))
      (cnt 0 1 2 (by decide) (by decide) (by decide))
      (cnt 0 1 3 (by decide) (by decide) (by decide))
      (cnt 0 1 4 (by decide) (by decide) (by decide))
      (cnt 0 2 3 (by decide) (by decide) (by decide))
      (cnt 0 2 4 (by decide) (by decide) (by decide))
      (nind 0 3 4 (by decide) (by decide) (by decide) (by decide))
      (cnt 1 2 3 (by decide) (by decide) (by decide))
      (cnt 1 2 4 (by decide) (by decide) (by decide))
      (nind 1 3 4 (by decide) (by decide) (by decide) (by decide))
      (nind 2 3 4 (by decide) (by decide) (by decide) (by decide))
  · exact impossible4 (d 0 1) (d 0 2) (d 0 3) (d 0 4) (d 1 2) (d 1 3) (d 1 4) (d 2 3) (d 2 4) (d 3 4)
      (th 0 1 2 (by decide) (by decide))
      (th 0 1 3 (by decide) (by decide))
      (th 0 1 4 (by decide) (by decide))
      (th 0 2 3 (by decide) (by decide))
      (th 0 2 4 (by decide) (by decide))
      (th 0 3 4 (by decide) (by decide))
      (th 1 2 3 (by decide) (by decide))
      (th 1 2 4 (by decide) (by decide))
      (th 1 3 4 (by decide) (by decide))
      (th 2 3 4 (by decide) (by decide))
      (cnt 0 1 2 (by decide) (by decide) (by decide))
      (cnt 0 1 3 (by decide) (by decide) (by decide))
      (cnt 0 1 4 (by decide) (by decide) (by decide))
      (cnt 0 2 3 (by decide) (by decide) (by decide))
      (cnt 0 2 4 (by decide) (by decide) (by decide))
      (cnt 0 3 4 (by decide) (by decide) (by decide))
      (cnt 1 2 3 (by decide) (by decide) (by decide))
      (cnt 1 2 4 (by decide) (by decide) (by decide))
      (cnt 1 3 4 (by decide) (by decide) (by decide))
      (cnt 2 3 4 (by decide) (by decide) (by decide))

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1

open Finset SimpleGraph
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1
open scoped Classical
set_option maxHeartbeats 2000000 in
theorem choose_profile (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (q:Nat) (hq:q≤5)
    (hl:q≤(((univ:Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card)
    (hd:5-q≤(((univ:Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=3)).card):
    ∃ x:Fin 5 ↪ Fin 23,(∀ i,x i∉S)∧
      (∀ i:Fin 5,i.val<q → (S.filter (C.Adj (x i))).card≤2)∧
      (∀ i:Fin 5,q ≤ i.val → (S.filter (C.Adj (x i))).card=3) := by
  classical
  obtain ⟨A,hA,hAc⟩:=exists_subset_card_eq hl
  obtain ⟨B,hB,hBc⟩:=exists_subset_card_eq hd
  let a:Fin q ≃ A:=Fintype.equivOfCardEq (by simp [hAc])
  let b:Fin (5-q) ≃ B:=Fintype.equivOfCardEq (by simp [hBc])
  let e:Fin q ⊕ Fin (5-q) ≃ Fin 5:=finSumFinEquiv.trans (finCongr (by omega))
  have ha (i:Fin q): (a i).val∉S ∧ (S.filter (C.Adj (a i).val)).card≤2 := by
    have h:=mem_filter.mp (hA (a i).property)
    exact ⟨(mem_sdiff.mp h.1).2,h.2⟩
  have hb (i:Fin (5-q)): (b i).val∉S ∧ (S.filter (C.Adj (b i).val)).card=3 := by
    have h:=mem_filter.mp (hB (b i).property)
    exact ⟨(mem_sdiff.mp h.1).2,h.2⟩
  let g:Fin q ⊕ Fin (5-q) → Fin 23:=Sum.elim (fun i=>(a i).val) (fun i=>(b i).val)
  have hg:Function.Injective g:=by
    intro u v h
    cases u with
    | inl i => cases v with
      | inl j => exact congrArg Sum.inl (a.injective (Subtype.ext h))
      | inr j =>
        have h1: (a i).val=(b j).val:=h
        have h2:=(ha i).2
        rw [h1,(hb j).2] at h2
        omega
    | inr i => cases v with
      | inl j =>
        have h1:(b i).val=(a j).val:=h
        have h2:=(ha j).2
        rw [←h1,(hb i).2] at h2
        omega
      | inr j => exact congrArg Sum.inr (b.injective (Subtype.ext h))
  let x:Fin 5 ↪ Fin 23:=⟨g∘e.symm,hg.comp e.symm.injective⟩
  have evL (i:Fin q):(e (Sum.inl i)).val=i.val:=by simp [e,finSumFinEquiv_apply_left]
  have evR (i:Fin (5-q)):(e (Sum.inr i)).val=q+i.val:=by simp [e,finSumFinEquiv_apply_right]
  have part (i:Fin 5):x i∉S ∧ (i.val<q→(S.filter (C.Adj (x i))).card≤2)∧(q ≤ i.val→(S.filter (C.Adj (x i))).card=3):=by
    have he:=e.apply_symm_apply i
    cases h:e.symm i with
    | inl j =>
      rw [h] at he
      have hv:i.val=j.val:=(congrArg Fin.val he).symm.trans (evL j)
      have hx:x i=(a j).val:=by change g (e.symm i)=_;rw [h];rfl
      rw [hx]
      exact ⟨(ha j).1,fun _=>(ha j).2,fun hq=>by omega⟩
    | inr j =>
      rw [h] at he
      have hv:i.val=q+j.val:=(congrArg Fin.val he).symm.trans (evR j)
      have hx:x i=(b j).val:=by change g (e.symm i)=_;rw [h];rfl
      rw [hx]
      exact ⟨(hb j).1,fun hq=>by omega,fun _=>(hb j).2⟩
  exact ⟨x,fun i=>(part i).1,fun i=>(part i).2.1,fun i=>(part i).2.2⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1

open Finset SimpleGraph
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1
open scoped Classical
/-- At most one low exterior vertex on every maximum independent nine-set. -/
def H1 : Prop :=
  ∀ m : Fin 4, m.val<2 → ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤9) →
    (∃ S : Finset (Fin 23), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 23))) →
    (∀ S : Finset (Fin 23), S.card=9 → C.IsIndepSet (S : Set (Fin 23)) → (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2 )).card≤1) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

/-- At least one maximum independent nine-set has two or more low vertices. On each such set at most four exterior vertices have attachment at most three. -/
def H2 : Prop :=
  ∀ m : Fin 4, m.val<2 → ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤9) →
    (∃ S : Finset (Fin 23), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 23))) →
    (∀ S : Finset (Fin 23), S.card=9 → C.IsIndepSet (S : Set (Fin 23)) → (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card≤4) →
    (∀ S : Finset (Fin 23), S.card=9 → C.IsIndepSet (S : Set (Fin 23)) →
      ∀ x : Fin 3 ↪ Fin 23, (∀ i,x i∉S) → (∀ i,(S.filter (C.Adj (x i))).card≤2) →
      ((C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 1) (x 2) ∧
    (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 2) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
  (C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 1) (x 2) ∧
    (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
  (C.Adj (x 1) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧
    (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 0) v ∧ C.Adj (x 2) v)))) →
    (∃ S : Finset (Fin 23), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧ 2≤(((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card) →
    (∀ S : Finset (Fin 23), S.card=9 → C.IsIndepSet (S : Set (Fin 23)) → 2≤(((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card → (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card+(((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=3)).card≤4) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1.H2 := by
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  classical
  intro h1 h2 m hm C ht hmax hsome hlow hc5
  change targetGraph m ⊑ Cᶜ
  by_cases hyes:targetGraph m ⊑ Cᶜ
  · exact hyes
  have hsum (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23))) (hl:2≤(((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card) : (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card+(((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=3)).card≤4 := by
    by_contra! hbad
    let q:Nat:=(((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card
    have hq0:2≤q:=hl
    have hq1:q≤4:=hlow S hS hi
    have hq2:5-q≤(((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=3)).card:=by change 4<q+(((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=3)).card at hbad; omega
    obtain ⟨x,hx,hL,hD⟩:=choose_profile C S q (by omega) (by rfl) hq2
    exact hyes (five_profile m hm C ht S hS hi q hq0 hq1 x hx hL hD)
  by_cases hall:∀ S : Finset (Fin 23), S.card=9 → C.IsIndepSet (S : Set (Fin 23)) → (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card≤1
  · exact h1 m hm C ht hmax hsome hall
  · push_neg at hall
    obtain ⟨S,hS,hi,hc⟩:=hall
    exact h2 m hm C ht hmax hsome hlow hc5 ⟨S,hS,hi,by omega⟩ hsum
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1
