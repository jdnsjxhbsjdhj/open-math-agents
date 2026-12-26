import OMAReductions.R_oeis_a121571_R1_H3_R1

/-! The last nineteen residue classes for the count of missing sums of distinct prime fourth powers. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2
open Finset
open scoped Classical
set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
private theorem grouped (f : ℕ → ℕ)
    (a : (([81,82,83,226,227,228] : List ℕ).map f).sum=5355089088)
    (b : (([84,85,229,230] : List ℕ).map f).sum=4339198294)
    (c : (([86,87,231,232] : List ℕ).map f).sum=2605387726)
    (d : (([88,89,153,233,234] : List ℕ).map f).sum=8315696)
    : (∑ r∈range 240,if (81≤r ∧ r≤89) ∨ r=153 ∨ (226≤r ∧ r≤234) then f r else 0)=12307990804 := by
  let l1 : List ℕ := [81,82,83,226,227,228]
  let l2 : List ℕ := [84,85,229,230]
  let l3 : List ℕ := [86,87,231,232]
  let l4 : List ℕ := [88,89,153,233,234]
  have distinct : (l1++l2++l3++l4).Nodup := by decide +kernel
  have cover : (l1++l2++l3++l4).toFinset=(range 240).filter (fun r => (81≤r ∧ r≤89) ∨ r=153 ∨ (226≤r ∧ r≤234)) := by decide +kernel
  rw [←sum_filter,←cover,List.sum_toFinset f distinct]
  simp only [List.map_append,List.sum_append]
  change (l1.map f).sum=5355089088 at a
  change (l2.map f).sum=4339198294 at b
  change (l3.map f).sum=2605387726 at c
  change (l4.map f).sum=8315696 at d
  omega

def H1 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (([81,82,83,226,227,228] : List ℕ).map f).sum=5355089088

def H2 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (([84,85,229,230] : List ℕ).map f).sum=4339198294

def H3 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (([86,87,231,232] : List ℕ).map f).sum=2605387726

def H4 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (([88,89,153,233,234] : List ℕ).map f).sum=8315696

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1.H3 := by
  intro a b c d
  exact grouped (fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card) a b c d
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2
