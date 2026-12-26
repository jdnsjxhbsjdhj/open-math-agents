import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! For the last two masks, a nine-set plus two exterior vertices of
attachment at most two and a third of attachment three always contains
the required embedding in the complement. All low-attachment pairs are
therefore separated from third vertices of attachment three in the residual. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H3_R1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert0_2 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 0) || valid 2 l 0 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 7, 0, 1, 8, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 6, 11, 7, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 11, 8, 0, 1, 7, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 4, 7] => [9, 10, 8, 11, 6, 7, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 10, 6, 11, 7, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 5, 6] => [9, 10, 8, 11, 6, 7, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 5, 7] => [9, 10, 8, 11, 6, 7, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 0, 8, 6, 11, 1, 5, 7, 2, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 6, 7] => [9, 0, 6, 10, 1, 7, 11, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 7, 7] => [9, 0, 6, 10, 1, 7, 11, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 5, 5, 6] => [9, 10, 8, 11, 6, 7, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 5, 6, 6] => [9, 10, 0, 8, 6, 11, 1, 5, 7, 2, 3, 4]
    | [0, 0, 0, 0, 0, 0, 5, 6, 7] => [9, 0, 6, 10, 1, 7, 11, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 11, 7, 5, 0, 8, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 10, 5, 11, 6, 7, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 11, 8, 5, 0, 7, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 4, 7] => [9, 10, 8, 11, 5, 6, 0, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 5, 6] => [9, 10, 8, 11, 5, 6, 0, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 5, 8, 6, 11, 0, 4, 7, 1, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 6, 7] => [9, 5, 6, 10, 0, 7, 11, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 5, 6, 6] => [9, 10, 5, 8, 6, 11, 0, 4, 7, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 7, 0, 3, 8, 4, 5, 6, 1, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 6, 11, 7, 8, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 11, 8, 0, 3, 7, 4, 5, 6, 1, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 7] => [9, 10, 8, 11, 6, 7, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 10, 6, 11, 7, 8, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 5, 6] => [9, 10, 8, 11, 6, 7, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 5, 7] => [9, 10, 8, 11, 6, 7, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 5, 5, 6] => [9, 10, 8, 11, 6, 7, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 10, 5, 11, 6, 7, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 5] => [9, 10, 5, 11, 6, 7, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 6] => [9, 10, 5, 6, 7, 11, 0, 4, 8, 1, 2, 3]
    | [0, 0, 0, 0, 0, 3, 4, 4, 7] => [9, 8, 11, 10, 5, 0, 7, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 3, 4, 5, 6] => [9, 10, 5, 6, 7, 11, 0, 4, 8, 1, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 10, 11, 7, 4, 5, 8, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [9, 10, 11, 8, 4, 5, 7, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [9, 10, 4, 8, 5, 11, 6, 3, 7, 0, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 4, 2, 8, 3, 5, 6, 0, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 10, 4, 11, 6, 7, 3, 8, 5, 0, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 10, 11, 8, 4, 2, 7, 3, 5, 6, 0, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 7] => [9, 10, 8, 11, 4, 6, 3, 7, 5, 0, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 5, 6] => [9, 10, 8, 11, 4, 6, 3, 7, 5, 0, 1, 2]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 10, 5, 7, 4, 11, 8, 3, 6, 0, 1, 2]
    | [0, 0, 0, 0, 1, 3, 4, 4, 6] => [9, 10, 5, 6, 4, 11, 7, 3, 8, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 3, 4, 4, 5] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [9, 6, 11, 10, 4, 5, 8, 3, 0, 7, 1, 2]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 3, 4, 8, 2, 5, 6, 0, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [9, 10, 11, 8, 3, 4, 7, 2, 5, 6, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 10, 5, 6, 7, 11, 8, 3, 4, 0, 1, 2]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 10, 5, 6, 8, 11, 7, 3, 4, 0, 1, 2]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [9, 10, 5, 6, 7, 11, 8, 3, 4, 0, 1, 2]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 2, 10, 5, 7, 11, 8, 3, 6, 4, 0, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert0_3 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 0) || valid 3 l 0 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 6, 7, 0, 1, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 11, 6, 8, 0, 1, 7, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 11, 8, 6, 0, 1, 7, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 7] => [9, 10, 8, 11, 7, 0, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 10, 7, 11, 8, 0, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 0, 4, 5, 6] => [9, 10, 11, 8, 7, 0, 1, 6, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 5, 7] => [9, 10, 8, 11, 7, 0, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 6, 7, 11, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 7] => [9, 10, 8, 6, 11, 7, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 7, 7] => [9, 7, 10, 11, 8, 0, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 0, 5, 5, 6] => [9, 6, 10, 0, 7, 1, 11, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 5, 6, 6] => [9, 10, 6, 7, 11, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 5, 6, 7] => [9, 6, 10, 0, 8, 1, 11, 7, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 10, 5, 0, 8, 3, 11, 4, 6, 1, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 7] => [9, 5, 10, 0, 8, 3, 11, 4, 6, 1, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 5, 6] => [9, 5, 10, 0, 7, 4, 11, 8, 6, 1, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 6, 7] => [9, 5, 10, 0, 8, 4, 11, 7, 6, 1, 2, 3]
    | [0, 0, 0, 0, 0, 1, 5, 6, 6] => [7, 9, 10, 8, 11, 5, 6, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 5, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 11, 6, 8, 5, 0, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 11, 8, 6, 5, 0, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 7] => [9, 10, 8, 11, 7, 5, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 10, 7, 11, 8, 5, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 0, 2, 4, 5, 6] => [9, 10, 11, 8, 7, 5, 0, 6, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 5, 7] => [9, 10, 8, 11, 7, 5, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 0, 2, 5, 5, 6] => [9, 6, 10, 5, 7, 0, 11, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 5] => [9, 10, 5, 0, 8, 3, 11, 4, 6, 1, 7, 2]
    | [0, 0, 0, 0, 0, 3, 4, 4, 6] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 7] => [9, 5, 10, 0, 8, 3, 11, 4, 6, 1, 7, 2]
    | [0, 0, 0, 0, 0, 3, 4, 5, 6] => [9, 5, 10, 0, 7, 4, 11, 8, 6, 1, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 10, 4, 2, 5, 3, 11, 8, 6, 1, 7, 0]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [9, 4, 10, 2, 5, 3, 11, 8, 6, 1, 7, 0]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [10, 9, 7, 11, 8, 4, 5, 3, 0, 1, 2, 6]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 4, 5, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 10, 4, 5, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 11, 10, 8, 4, 6, 7, 5, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 7] => [9, 4, 10, 5, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 5, 6] => [9, 4, 10, 5, 7, 3, 11, 8, 6, 0, 1, 2]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 10, 5, 2, 4, 3, 11, 8, 6, 1, 7, 0]
    | [0, 0, 0, 0, 1, 3, 4, 4, 6] => [9, 4, 10, 2, 5, 3, 11, 8, 6, 1, 7, 0]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 4, 5, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 10, 11, 6, 8, 4, 5, 7, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 10, 7, 11, 8, 4, 5, 3, 0, 1, 2, 6]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 10, 5, 4, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 2, 3, 4, 4, 5] => [9, 10, 5, 4, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [9, 4, 10, 2, 5, 3, 11, 8, 6, 1, 7, 0]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 3, 5, 4, 2, 11, 8, 6, 0, 7, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [9, 3, 10, 5, 4, 2, 11, 8, 6, 0, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 10, 3, 4, 8, 5, 11, 2, 6, 0, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 10, 3, 4, 8, 5, 11, 2, 6, 0, 7, 1]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [9, 10, 5, 4, 3, 2, 11, 8, 6, 0, 7, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 10, 2, 4, 3, 5, 11, 8, 6, 0, 7, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert1_2 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 1) || valid 2 l 1 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 7, 0, 1, 8, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 6, 11, 7, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 11, 8, 0, 1, 7, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 10, 6, 11, 7, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 5, 6] => [9, 10, 8, 11, 6, 7, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 0, 8, 6, 11, 1, 5, 7, 2, 3, 4]
    | [0, 0, 0, 0, 0, 0, 5, 5, 6] => [9, 10, 8, 11, 6, 7, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 5, 6, 6] => [9, 10, 0, 8, 6, 11, 1, 5, 7, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 11, 7, 5, 0, 8, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 10, 5, 11, 6, 7, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 11, 8, 5, 0, 7, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 5, 6] => [9, 10, 8, 11, 5, 6, 0, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 5, 8, 6, 11, 0, 4, 7, 1, 2, 3]
    | [0, 0, 0, 0, 0, 1, 5, 6, 6] => [9, 10, 5, 8, 6, 11, 0, 4, 7, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 7, 0, 3, 8, 4, 5, 6, 1, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 6, 11, 7, 8, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 11, 8, 0, 3, 7, 4, 5, 6, 1, 2]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 10, 6, 11, 7, 8, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 5, 6] => [9, 10, 8, 11, 6, 7, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 5, 5, 6] => [9, 10, 8, 11, 6, 7, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 10, 11, 7, 4, 5, 8, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [9, 10, 11, 8, 4, 5, 7, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [9, 10, 4, 8, 5, 11, 6, 3, 7, 0, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 4, 2, 8, 3, 5, 6, 0, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 10, 4, 11, 6, 7, 3, 8, 5, 0, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 10, 11, 8, 4, 2, 7, 3, 5, 6, 0, 1]
    | [0, 0, 0, 0, 1, 2, 4, 5, 6] => [9, 10, 8, 11, 4, 6, 3, 7, 5, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 3, 4, 8, 2, 5, 6, 0, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [9, 10, 11, 8, 3, 4, 7, 2, 5, 6, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 10, 5, 6, 7, 11, 8, 3, 4, 0, 1, 2]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 10, 5, 6, 8, 11, 7, 3, 4, 0, 1, 2]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 2, 10, 5, 7, 11, 8, 3, 6, 4, 0, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert1_3 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 1) || valid 3 l 1 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 6, 7, 0, 1, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 11, 6, 8, 0, 1, 7, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 11, 8, 6, 0, 1, 7, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 10, 7, 11, 8, 0, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 0, 4, 5, 6] => [9, 10, 11, 8, 7, 0, 1, 6, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 6, 7, 11, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 5, 5, 6] => [9, 6, 10, 0, 7, 1, 11, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 5, 6, 6] => [9, 10, 6, 7, 11, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 10, 5, 0, 8, 3, 11, 4, 6, 1, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 5, 6] => [9, 5, 10, 0, 7, 4, 11, 8, 6, 1, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 5, 6, 6] => [7, 9, 10, 8, 11, 5, 6, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 5, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 11, 6, 8, 5, 0, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 11, 8, 6, 5, 0, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 10, 7, 11, 8, 5, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 0, 2, 4, 5, 6] => [9, 10, 11, 8, 7, 5, 0, 6, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 5, 5, 6] => [9, 6, 10, 5, 7, 0, 11, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 10, 4, 2, 5, 3, 11, 8, 6, 1, 7, 0]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [9, 4, 10, 2, 5, 3, 11, 8, 6, 1, 7, 0]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [10, 9, 7, 11, 8, 4, 5, 3, 0, 1, 2, 6]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 4, 5, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 10, 4, 5, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 11, 10, 8, 4, 6, 7, 5, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 5, 6] => [9, 4, 10, 5, 7, 3, 11, 8, 6, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 4, 5, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 10, 11, 6, 8, 4, 5, 7, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 10, 7, 11, 8, 4, 5, 3, 0, 1, 2, 6]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 3, 5, 4, 2, 11, 8, 6, 0, 7, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [9, 3, 10, 5, 4, 2, 11, 8, 6, 0, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 10, 3, 4, 8, 5, 11, 2, 6, 0, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 10, 3, 4, 8, 5, 11, 2, 6, 0, 7, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 10, 2, 4, 3, 5, 11, 8, 6, 0, 7, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert2_2 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 2) || valid 2 l 2 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 7, 0, 1, 8, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 11, 8, 0, 1, 7, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 0, 8, 6, 11, 1, 5, 7, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 11, 7, 5, 0, 8, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 11, 8, 5, 0, 7, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 5, 8, 6, 11, 0, 4, 7, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 7, 0, 3, 8, 4, 5, 6, 1, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 11, 8, 0, 3, 7, 4, 5, 6, 1, 2]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 10, 5, 7, 8, 11, 0, 4, 6, 1, 2, 3]
    | [0, 0, 0, 0, 0, 3, 4, 4, 6] => [9, 10, 5, 6, 7, 11, 0, 4, 8, 1, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 10, 11, 7, 4, 5, 8, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [9, 10, 11, 8, 4, 5, 7, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [9, 10, 4, 8, 5, 11, 6, 3, 7, 0, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 4, 2, 8, 3, 5, 6, 0, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 10, 11, 8, 4, 2, 7, 3, 5, 6, 0, 1]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 10, 5, 7, 4, 11, 8, 3, 6, 0, 1, 2]
    | [0, 0, 0, 0, 1, 3, 4, 4, 6] => [9, 10, 5, 6, 4, 11, 7, 3, 8, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 5, 6, 7, 11, 8, 3, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 10, 5, 6, 7, 11, 8, 3, 4, 0, 1, 2]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [9, 6, 11, 10, 4, 5, 8, 3, 0, 7, 1, 2]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 3, 4, 8, 2, 5, 6, 0, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [9, 10, 11, 8, 3, 4, 7, 2, 5, 6, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 10, 5, 6, 7, 11, 8, 3, 4, 0, 1, 2]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [9, 10, 5, 6, 7, 11, 8, 3, 4, 0, 1, 2]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 2, 10, 5, 7, 11, 8, 3, 6, 4, 0, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert2_3 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 2) || valid 3 l 2 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 6, 7, 0, 1, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 11, 8, 6, 0, 1, 7, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 6, 7, 11, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 5, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 11, 8, 6, 5, 0, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 6] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 11, 4, 6, 5, 7, 8, 10, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [9, 11, 4, 6, 5, 7, 8, 10, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [10, 9, 7, 11, 8, 4, 5, 3, 0, 1, 2, 6]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 11, 10, 6, 4, 7, 8, 5, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 11, 10, 8, 4, 6, 7, 5, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 11, 5, 6, 4, 7, 8, 10, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 3, 4, 4, 6] => [9, 11, 5, 6, 4, 7, 8, 10, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 4, 5, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 11, 10, 6, 5, 7, 8, 4, 0, 1, 2, 3]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [4, 9, 10, 5, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 11, 3, 6, 4, 7, 8, 2, 10, 5, 0, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [9, 11, 3, 6, 4, 7, 8, 2, 10, 5, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 11, 6, 7, 3, 8, 10, 2, 4, 0, 5, 1]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [10, 9, 5, 3, 4, 2, 11, 8, 6, 0, 7, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [10, 9, 4, 2, 5, 3, 11, 8, 6, 0, 7, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert3_2 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 3) || valid 2 l 3 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 7, 0, 1, 8, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 11, 8, 0, 1, 7, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 0, 8, 6, 11, 1, 5, 7, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 11, 7, 5, 0, 8, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 11, 8, 5, 0, 7, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 5, 8, 6, 11, 0, 4, 7, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 7, 0, 3, 8, 4, 5, 6, 1, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 11, 8, 0, 3, 7, 4, 5, 6, 1, 2]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 10, 11, 7, 4, 5, 8, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [9, 10, 11, 8, 4, 5, 7, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [9, 10, 4, 8, 5, 11, 6, 3, 7, 0, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 4, 2, 8, 3, 5, 6, 0, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 10, 11, 8, 4, 2, 7, 3, 5, 6, 0, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 5, 6, 7, 11, 8, 3, 4, 0, 1, 2]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 3, 4, 8, 2, 5, 6, 0, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [9, 10, 11, 8, 3, 4, 7, 2, 5, 6, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 10, 5, 6, 7, 11, 8, 3, 4, 0, 1, 2]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 2, 10, 5, 7, 11, 8, 3, 6, 4, 0, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert3_3 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 3) || valid 3 l 3 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 6, 7, 0, 1, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 6] => [9, 10, 11, 8, 6, 0, 1, 7, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 6, 6] => [9, 10, 6, 7, 11, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 6] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 6, 6] => [9, 10, 5, 6, 11, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 5, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 6] => [9, 10, 11, 8, 6, 5, 0, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [10, 9, 11, 6, 7, 4, 5, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 4, 6] => [10, 9, 11, 6, 8, 4, 5, 7, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 6, 6] => [10, 9, 7, 11, 8, 4, 5, 3, 0, 1, 2, 6]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 11, 10, 6, 4, 7, 8, 5, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 6] => [9, 11, 10, 8, 4, 6, 7, 5, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 4, 5, 8, 0, 1, 2, 3]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [10, 9, 5, 3, 8, 4, 11, 2, 6, 0, 7, 1]
    | [0, 0, 0, 1, 1, 2, 4, 4, 6] => [10, 9, 5, 3, 8, 4, 11, 2, 6, 0, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [10, 9, 4, 3, 5, 2, 11, 8, 6, 0, 7, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [10, 9, 4, 2, 5, 3, 11, 8, 6, 0, 7, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert4_2 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 4) || valid 2 l 4 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 7, 0, 1, 8, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 6, 11, 7, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 10, 6, 11, 7, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 11, 7, 5, 0, 8, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 10, 5, 11, 6, 7, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 7, 0, 3, 8, 4, 5, 6, 1, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 6, 11, 7, 8, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 10, 6, 11, 7, 8, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 10, 5, 11, 6, 7, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 5] => [9, 10, 5, 11, 6, 7, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 10, 11, 7, 4, 5, 8, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 4, 2, 8, 3, 5, 6, 0, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 10, 4, 11, 6, 7, 3, 8, 5, 0, 1, 2]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 6, 11, 10, 4, 5, 8, 3, 0, 7, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 3, 4, 4, 5] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [9, 6, 11, 10, 4, 5, 8, 3, 0, 7, 1, 2]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 3, 4, 8, 2, 5, 6, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 7, 4, 8, 0, 5, 1, 2]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 3, 10, 11, 6, 7, 4, 8, 0, 5, 1, 2]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [9, 6, 11, 10, 3, 4, 8, 5, 0, 7, 1, 2]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [11, 9, 10, 3, 6, 7, 5, 8, 2, 4, 0, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert4_3 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 4) || valid 3 l 4 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 6, 7, 0, 1, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 11, 6, 8, 0, 1, 7, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 10, 7, 11, 8, 0, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 5, 0, 8, 3, 11, 4, 6, 1, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 10, 5, 0, 8, 3, 11, 4, 6, 1, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 5, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 11, 6, 8, 5, 0, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 10, 7, 11, 8, 5, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 10, 5, 0, 8, 3, 11, 4, 6, 1, 7, 2]
    | [0, 0, 0, 0, 0, 3, 4, 4, 5] => [9, 10, 5, 0, 8, 3, 11, 4, 6, 1, 7, 2]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 10, 4, 2, 5, 3, 11, 8, 6, 1, 7, 0]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 4, 5, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 10, 4, 5, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 10, 5, 2, 4, 3, 11, 8, 6, 1, 7, 0]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 4, 5, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 10, 11, 6, 8, 4, 5, 7, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 10, 7, 11, 8, 4, 5, 3, 0, 1, 2, 6]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 10, 5, 4, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 2, 3, 4, 4, 5] => [9, 10, 5, 4, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [6, 9, 11, 7, 10, 4, 5, 8, 0, 1, 2, 3]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 3, 5, 4, 2, 11, 8, 6, 0, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 10, 3, 4, 8, 5, 11, 2, 6, 0, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 10, 3, 4, 8, 5, 11, 2, 6, 0, 7, 1]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [9, 10, 5, 4, 3, 2, 11, 8, 6, 0, 7, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 10, 2, 4, 3, 5, 11, 8, 6, 0, 7, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert5_2 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 5) || valid 2 l 5 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 7, 0, 1, 8, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 6, 11, 7, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 10, 6, 11, 7, 8, 0, 1, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 11, 7, 5, 0, 8, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 10, 5, 11, 6, 7, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 7, 0, 3, 8, 4, 5, 6, 1, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 6, 11, 7, 8, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 10, 6, 11, 7, 8, 0, 4, 5, 1, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 10, 11, 7, 4, 5, 8, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 4, 2, 8, 3, 5, 6, 0, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 10, 4, 11, 6, 7, 3, 8, 5, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 10, 5, 11, 6, 7, 3, 8, 4, 0, 1, 2]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 3, 4, 8, 2, 5, 6, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 3, 10, 11, 6, 7, 4, 8, 0, 5, 1, 2]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 3, 10, 11, 6, 7, 4, 8, 0, 5, 1, 2]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [11, 9, 10, 3, 6, 7, 5, 8, 2, 4, 0, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert5_3 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 5) || valid 3 l 5 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 6, 7, 0, 1, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 4, 5] => [9, 10, 11, 6, 8, 0, 1, 7, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 0, 4, 5, 5] => [9, 10, 7, 11, 8, 0, 1, 5, 2, 3, 4, 6]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 5, 0, 8, 3, 11, 4, 6, 1, 7, 2]
    | [0, 0, 0, 0, 0, 1, 4, 4, 5] => [9, 10, 5, 0, 8, 3, 11, 4, 6, 1, 7, 2]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 5, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 5] => [9, 10, 11, 6, 8, 5, 0, 7, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 5, 5] => [9, 10, 7, 11, 8, 5, 0, 4, 1, 2, 3, 6]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 10, 4, 2, 5, 3, 11, 8, 6, 1, 7, 0]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 4, 5, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 1, 2, 4, 4, 5] => [9, 10, 4, 5, 8, 2, 11, 3, 6, 0, 7, 1]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 4, 5, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 5] => [9, 10, 11, 6, 8, 4, 5, 7, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 5, 5] => [9, 10, 7, 11, 8, 4, 5, 3, 0, 1, 2, 6]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 3, 5, 4, 2, 11, 8, 6, 0, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 10, 3, 4, 8, 5, 11, 2, 6, 0, 7, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 5] => [9, 10, 3, 4, 8, 5, 11, 2, 6, 0, 7, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [9, 10, 2, 4, 3, 5, 11, 8, 6, 0, 7, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert6_2 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 6) || valid 2 l 6 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 7, 0, 1, 8, 5, 2, 6, 3, 4]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 10, 11, 7, 5, 0, 8, 4, 1, 6, 2, 3]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 7, 0, 3, 8, 4, 5, 6, 1, 2]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 6, 11, 10, 5, 0, 8, 4, 1, 7, 2, 3]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [9, 10, 11, 7, 4, 5, 8, 3, 0, 6, 1, 2]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 4, 2, 8, 3, 5, 6, 0, 1]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [9, 6, 11, 10, 4, 5, 8, 3, 0, 7, 1, 2]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 6, 11, 10, 4, 5, 8, 3, 0, 7, 1, 2]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 6, 11, 10, 4, 5, 8, 3, 0, 7, 1, 2]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [9, 6, 11, 10, 4, 5, 8, 3, 0, 7, 1, 2]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 11, 7, 3, 4, 8, 2, 5, 6, 0, 1]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 6, 11, 10, 3, 4, 8, 5, 0, 7, 1, 2]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [9, 6, 11, 10, 3, 4, 8, 5, 0, 7, 1, 2]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [11, 9, 10, 3, 6, 7, 5, 8, 2, 4, 0, 1]
    | _ => []
  exact ⟨f,by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem cert6_3 :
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∃ f:List Nat→List Nat, (gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l 6) || valid 3 l 6 (f l))=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 0, 4, 4, 4] => [9, 10, 11, 6, 7, 0, 1, 8, 2, 3, 4, 5]
    | [0, 0, 0, 0, 0, 1, 4, 4, 4] => [9, 11, 10, 6, 5, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 5, 0, 8, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 3, 4, 4, 4] => [9, 11, 10, 6, 5, 7, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 1, 4, 4, 4] => [10, 9, 11, 6, 7, 4, 5, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 2, 4, 4, 4] => [9, 11, 10, 6, 4, 7, 8, 5, 0, 1, 2, 3]
    | [0, 0, 0, 0, 1, 3, 4, 4, 4] => [6, 9, 11, 7, 10, 4, 5, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 2, 4, 4, 4] => [9, 10, 11, 6, 7, 4, 5, 8, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 3, 4, 4, 4] => [9, 11, 10, 6, 5, 7, 8, 4, 0, 1, 2, 3]
    | [0, 0, 0, 0, 3, 3, 4, 4, 4] => [6, 9, 11, 7, 10, 4, 5, 8, 0, 1, 2, 3]
    | [0, 0, 0, 1, 1, 2, 4, 4, 4] => [6, 9, 11, 10, 7, 3, 4, 8, 0, 1, 2, 5]
    | [0, 0, 0, 1, 2, 2, 4, 4, 4] => [9, 11, 6, 7, 3, 8, 10, 2, 4, 0, 5, 1]
    | [0, 0, 0, 1, 2, 3, 4, 4, 4] => [3, 9, 4, 5, 10, 2, 11, 8, 6, 0, 7, 1]
    | [0, 0, 1, 1, 2, 2, 4, 4, 4] => [2, 9, 3, 4, 10, 5, 11, 8, 6, 0, 7, 1]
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  ∀ (m:Fin 4) (hm:(2:Nat) ≤ m.val) (l:List Nat) (e:Fin 7), l∈gen 9 0 → weight l 2=3 → feasible l e.val=true → ∃ f:List Nat,valid m l e.val f=true := by
  intro targetMask pairBit adjB valid weight low gen feasible
  have lift (m:Fin 4) (l:List Nat) (e:Fin 7) (hl:l∈gen 9 0) (hw:weight l 2=3) (hf:feasible l e.val=true)
      (f:List Nat→List Nat)
      (h:(gen 9 0).all (fun l=> !(decide (weight l 2=3) && feasible l e.val) || valid m l e.val (f l))=true):
      ∃ f:List Nat,valid m l e.val f=true:=by
    have hh:=List.all_eq_true.mp h l hl
    exact ⟨_,by simpa [hw,hf] using hh⟩
  intro m hm l e hl hw hf
  fin_cases e <;> fin_cases m
  all_goals try (exact False.elim ((by decide : ¬ (2:Nat) ≤ (0:Fin 4).val) hm))
  all_goals try (exact False.elim ((by decide : ¬ (2:Nat) ≤ (1:Fin 4).val) hm))
  · obtain ⟨f,h⟩:=cert0_2
    exact lift 2 l 0 hl hw hf f h
  · obtain ⟨f,h⟩:=cert0_3
    exact lift 3 l 0 hl hw hf f h
  · obtain ⟨f,h⟩:=cert1_2
    exact lift 2 l 1 hl hw hf f h
  · obtain ⟨f,h⟩:=cert1_3
    exact lift 3 l 1 hl hw hf f h
  · obtain ⟨f,h⟩:=cert2_2
    exact lift 2 l 2 hl hw hf f h
  · obtain ⟨f,h⟩:=cert2_3
    exact lift 3 l 2 hl hw hf f h
  · obtain ⟨f,h⟩:=cert3_2
    exact lift 2 l 3 hl hw hf f h
  · obtain ⟨f,h⟩:=cert3_3
    exact lift 3 l 3 hl hw hf f h
  · obtain ⟨f,h⟩:=cert4_2
    exact lift 2 l 4 hl hw hf f h
  · obtain ⟨f,h⟩:=cert4_3
    exact lift 3 l 4 hl hw hf f h
  · obtain ⟨f,h⟩:=cert5_2
    exact lift 2 l 5 hl hw hf f h
  · obtain ⟨f,h⟩:=cert5_3
    exact lift 3 l 5 hl hw hf f h
  · obtain ⟨f,h⟩:=cert6_2
    exact lift 2 l 6 hl hw hf f h
  · obtain ⟨f,h⟩:=cert6_3
    exact lift 3 l 6 hl hw hf f h

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem gen_complete :
  let weight (l:List Nat) (i:Nat) := (l.filter fun a=>a.testBit i).length
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  ∀ (l:List Nat) (lo:Nat), l.Pairwise (·≤·) → (∀ a∈l,lo≤a ∧ a<8) → low l=true → l∈gen l.length lo := by
  intro weight low gen l lo hs hr hw
  induction l generalizing lo with
  | nil => simp [gen]
  | cons a l ih =>
    have ha := hr a (by simp)
    have hs' := List.pairwise_cons.mp hs
    have hw' : low l=true := by
      have hmono (i:Nat): weight l i≤weight (a::l) i := by
        simp only [weight,List.filter_cons]
        split <;> simp <;> omega
      have h : weight (a::l) 0≤2 ∧ weight (a::l) 1≤2 ∧ weight (a::l) 2≤3 := of_decide_eq_true hw
      exact decide_eq_true ⟨by have:=hmono 0;omega,by have:=hmono 1;omega,by have:=hmono 2;omega⟩
    have hL : l∈gen l.length a := ih a hs'.2
      (fun b hb=>⟨hs'.1 b hb,(hr b (by simp [hb])).2⟩) hw'
    simp only [List.length_cons,gen,List.mem_flatMap,List.mem_filter,List.mem_map]
    exact ⟨a,⟨List.mem_range.mpr ha.2,decide_eq_true ha.1⟩,⟨l,hL,rfl⟩,hw⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem two_low_three :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  ∀ (k:Fin 4) (hk:(2:Nat) ≤ k.val) (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 23)) (hS : S.card=9) (hi : C.IsIndepSet (S : Set (Fin 23)))
    (x : Fin 3 ↪ Fin 23) (hx : ∀ i,x i∉S)
    (hd0 : (S.filter (C.Adj (x 0))).card≤2)
    (hd1 : (S.filter (C.Adj (x 1))).card≤2)
    (hd2 : (S.filter (C.Adj (x 2))).card=3), targetGraph k ⊑ Cᶜ := by
  intro targetMask targetGraph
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
  let low (l:List Nat) : Bool := decide (weight l 0≤2 ∧ weight l 1≤2 ∧ weight l 2≤3)
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter low)
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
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
  have gen_complete : ∀ (l:List Nat) (lo:Nat), l.Pairwise (·≤·) → (∀ a∈l,lo≤a ∧ a<8) → low l=true → l∈gen l.length lo := gen_complete
  have cert_cover : ∀ (m:Fin 4) (hm:(2:Nat) ≤ m.val) (l:List Nat) (e:Fin 7), l∈gen 9 0 → weight l 2=3 → feasible l e.val=true → ∃ f:List Nat,valid m l e.val f=true := cert_cover
  intro k hk C ht S hS hi x hx hd0 hd1 hd2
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
  have h1 : weight m 1≤2 := (hweight 1).trans_le hd1
  have h2 : weight m 2=3 := (hweight 2).trans hd2
  have hlow : low m=true := decide_eq_true ⟨h0,h1,by omega⟩
  have hgen := gen_complete m 0 hms hmr hlow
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
  obtain ⟨f,hf⟩ := cert_cover k hk m e hgen h2 hfeas
  exact valid_graph k C S hi x hx l hl hn (fun u hu=>(hs u).mp hu) m rfl f hf

/-- At most one low exterior attachment on every maximum independent set. -/
def H1 : Prop :=
  ∀ m : Fin 4, 2 ≤ m.val → ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤9) →
    (∃ S : Finset (Fin 23), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 23))) →
    (∀ S : Finset (Fin 23), S.card=9 → C.IsIndepSet (S : Set (Fin 23)) → (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2 )).card≤1) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

/-- Some maximum independent set has two low vertices; none of these sets has an exterior vertex of attachment three. -/
def H2 : Prop :=
  ∀ m : Fin 4, 2 ≤ m.val → ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤9) →
    (∃ S : Finset (Fin 23), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 23))) →
    (∀ S : Finset (Fin 23), S.card=9 → C.IsIndepSet (S : Set (Fin 23)) → (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card≤2) →
    (∃ S : Finset (Fin 23), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧ (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card=2) →
    (∀ S : Finset (Fin 23), S.card=9 → C.IsIndepSet (S : Set (Fin 23)) → (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card=2 → ∀ u∉S, (S.filter (C.Adj u)).card≠3) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1.H3 := by
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  classical
  intro h1 h2 m hm C ht hmax hsome hlow
  change targetGraph m ⊑ Cᶜ
  by_cases hyes:targetGraph m ⊑ Cᶜ
  · exact hyes
  have choose2 (S:Finset (Fin 23))
      (hc:2≤(((univ:Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card):
      ∃ x:Fin 2 ↪ Fin 23,(∀ i,x i∉S)∧ ∀ i,(S.filter (C.Adj (x i))).card≤2 := by
    exact OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1.packed_choose_low 2 C S hc
  have no3 (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (hc:(((univ:Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card=2)
      (u:Fin 23) (hu:u∉S) (hd:(S.filter (C.Adj u)).card=3) : False := by
    obtain ⟨x,hx,hxlow⟩:=choose2 S (by omega)
    have hu0:u≠x 0 := by intro he;have h:=hxlow 0;rw [←he] at h;omega
    have hu1:u≠x 1 := by intro he;have h:=hxlow 1;rw [←he] at h;omega
    have hx01:x 0≠x 1 := x.injective.ne (by decide)
    let y:Fin 3 ↪ Fin 23:=⟨![x 0,x 1,u],by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | exact (hx01 h).elim | exact (hx01 h.symm).elim | exact (hu0 h).elim | exact (hu0 h.symm).elim | exact (hu1 h).elim | exact (hu1 h.symm).elim⟩
    have hy (i:Fin 3):y i∉S:=by
      fin_cases i
      · exact hx 0
      · exact hx 1
      · exact hu
    exact hyes (two_low_three m hm C ht S hS hi y hy (hxlow 0) (hxlow 1) hd)
  by_cases hall:∀ S : Finset (Fin 23), S.card=9 → C.IsIndepSet (S : Set (Fin 23)) → (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card≤1
  · exact h1 m hm C ht hmax hsome hall
  · push_neg at hall
    obtain ⟨S,hS,hi,hc⟩:=hall
    have htwo:(((univ:Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card=2 := by have h:=hlow S hS hi;omega
    exact h2 m hm C ht hmax hsome hlow ⟨S,hS,hi,htwo⟩ no3
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H3_R1
