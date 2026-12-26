import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! In an independent eight-set, singleton attachments have distinct
support by the independence bound and triangle-freeness. Three such
vertices plus a fourth of attachment one or two give eight normalized
incidence patterns. The first two masks have precisely the stated
five-cycle obstructions. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H1_R1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_gen_complete :
  let cap (l:List Nat):Bool:=
    (List.range 4).all fun i=>decide ((l.filter fun a=>a.testBit i).length≤(if i=3 then 2 else 1))
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 16).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap)
  ∀ (l:List Nat) (lo:Nat)
    (hs:l.Pairwise (·≤·)) (hr:∀ a∈l,lo≤a ∧ a<16) (hw:cap l=true), l∈gen l.length lo := by
  intro cap gen
  have gen_complete (l:List Nat) (lo:Nat)
      (hs:l.Pairwise (·≤·)) (hr:∀ a∈l,lo≤a ∧ a<16) (hw:cap l=true):l∈gen l.length lo:=by
    induction l generalizing lo with
    | nil => simp [gen]
    | cons a l ih =>
      have ha:=hr a (by simp)
      have hs':=List.pairwise_cons.mp hs
      have hw':cap l=true:=by
        unfold cap at hw ⊢
        apply List.all_eq_true.mpr
        intro i hi
        have h:=List.all_eq_true.mp hw i hi
        simp only [decide_eq_true_eq] at h ⊢
        simp only [List.filter_cons] at h
        split at h <;> simp_all <;> omega
      have hL:l∈gen l.length a:=ih a hs'.2 (fun b hb=>⟨hs'.1 b hb,(hr b (by simp [hb])).2⟩) hw'
      simp only [List.length_cons,gen,List.mem_flatMap,List.mem_filter,List.mem_map]
      exact ⟨a,⟨List.mem_range.mpr ha.2,decide_eq_true ha.1⟩,⟨l,hL,rfl⟩,hw⟩
  exact @gen_complete

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_cases_complete :
  let cap (l:List Nat):Bool:=
    (List.range 4).all fun i=>decide ((l.filter fun a=>a.testBit i).length≤(if i=3 then 2 else 1))
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 16).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap)
  let weight (l:List Nat) (i:Nat):Nat:=(l.filter fun a=>a.testBit i).length
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let admTags (l:List Nat):Bool:=
    decide (weight l 0=1 ∧ weight l 1=1 ∧ weight l 2=1 ∧ (weight l 3=1∨weight l 3=2)) &&
      (List.range 4).all fun i=>(List.range 4).all fun j=>
        !(decide (i<j) && (decide (j<3) || decide (weight l 3=1))) || !(shared l i j)
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  ∀ (l:List Nat) (hl:l∈gen 8 0) (ht:admTags l=true), ∃ a:Fin 8,tagCases a=l := by
  intro cap gen weight shared admTags tagCases
  have cases_complete (l:List Nat) (hl:l∈gen 8 0) (ht:admTags l=true):∃ a:Fin 8,tagCases a=l:=by
    have h:(gen 8 0).all (fun l=> !(admTags l) || decide (∃ a:Fin 8,tagCases a=l))=true:=by decide
    have hh:=List.all_eq_true.mp h l hl
    simpa [ht] using hh
  exact @cases_complete

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 0) e) || decide (bad 0 (tagCases 0) e) || valid 0 (tagCases 0) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked0_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 0) e) || decide (bad 0 (tagCases 0) e) || valid 0 (tagCases 0) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 184860811827126), (1, 99098905000086), (2, 58416933939126), (3, 73809205226121), (4, 73809189501291), (5, 63914487813816), (6, 161771022689976), (7, 91402283751606)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked0_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 0) e) || decide (bad 1 (tagCases 0) e) || valid 1 (tagCases 0) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked0_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 0) e) || decide (bad 1 (tagCases 0) e) || valid 1 (tagCases 0) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 44673079285686), (1, 46528505297046), (2, 41374544598966), (3, 73809205226121), (4, 46528505354166), (5, 73809188449161), (6, 73809170627466), (7, 41374544533686)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked0_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 0) e) || decide (bad 2 (tagCases 0) e) || valid 2 (tagCases 0) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked0_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 0) e) || decide (bad 2 (tagCases 0) e) || valid 2 (tagCases 0) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(8, 36877721339286), (9, 36675857811561), (10, 36675856697466), (12, 36667270826091), (13, 55071156304536), (14, 55075451267496), (0, 55075450411446), (1, 55079740275606), (2, 55075450488246), (3, 55071156304536), (4, 37010857809771), (5, 36997982128056), (6, 55071154207416), (7, 55071154207416)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked0_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 0) e) || decide (bad 3 (tagCases 0) e) || valid 3 (tagCases 0) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked0_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 0) e) || decide (bad 3 (tagCases 0) e) || valid 3 (tagCases 0) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(8, 55079818734486), (9, 73811077126761), (10, 73810808691066), (12, 73811848877931), (13, 73811060157336), (14, 73810774948776), (0, 179363211737526), (1, 179363211738006), (2, 55066984348086), (3, 73809107859081), (4, 73809169786731), (5, 55088442075576), (6, 55084130335416), (7, 73809107850891)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked0_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 1) e) || decide (bad 0 (tagCases 1) e) || valid 0 (tagCases 1) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked1_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 1) e) || decide (bad 0 (tagCases 1) e) || valid 0 (tagCases 1) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 185960323450806), (1, 99098905000326), (8, 58416932956086), (9, 73809205226136), (16, 73809190549611), (17, 63914487809721), (24, 144178836645561), (25, 91402283747766)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked1_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 1) e) || decide (bad 1 (tagCases 1) e) || valid 1 (tagCases 1) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked1_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 1) e) || decide (bad 1 (tagCases 1) e) || valid 1 (tagCases 1) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 45772590909366), (1, 46528505297286), (8, 41374544660406), (9, 73809205226136), (16, 46528505415606), (17, 73809188449176), (24, 73809153850266), (25, 41374544529846)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked1_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 1) e) || decide (bad 2 (tagCases 1) e) || valid 2 (tagCases 1) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked1_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 1) e) || decide (bad 2 (tagCases 1) e) || valid 2 (tagCases 1) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(2, 36946440816006), (3, 36675857811816), (10, 36675856632186), (18, 36662975859051), (19, 55066860435096), (26, 55075451267241), (0, 55075450476726), (1, 55084035242886), (8, 55075450426806), (9, 55071156304521), (16, 37006562908011), (17, 36997981079481), (24, 55071153158841), (25, 55071153158841)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked1_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 1) e) || decide (bad 3 (tagCases 1) e) || valid 3 (tagCases 1) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked1_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 1) e) || decide (bad 3 (tagCases 1) e) || valid 3 (tagCases 1) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(2, 55084113701766), (3, 73811077192296), (10, 73810808756346), (18, 73811832166251), (19, 73811076995736), (26, 73810758171561), (0, 179363212785846), (1, 179363212786566), (8, 55067001125046), (9, 73809107859096), (16, 73809153075051), (17, 55088442075321), (24, 55079835368121), (25, 73809107846811)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked1_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 2) e) || decide (bad 0 (tagCases 2) e) || valid 0 (tagCases 2) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked2_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 2) e) || decide (bad 0 (tagCases 2) e) || valid 0 (tagCases 2) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 169467649034166), (2, 97999393372806), (8, 58416933017526), (10, 73809205225896), (32, 73809174820971), (34, 62814976181946), (40, 144178836641466), (42, 91402282699446)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked2_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 2) e) || decide (bad 1 (tagCases 2) e) || valid 1 (tagCases 2) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked2_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 2) e) || decide (bad 1 (tagCases 2) e) || valid 1 (tagCases 2) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 46803383060406), (2, 45428993669766), (8, 41305825249206), (10, 73809205225896), (32, 45428993853366), (34, 73809171671976), (40, 73809153850281), (42, 41305825053366)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked2_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 2) e) || decide (bad 2 (tagCases 2) e) || valid 2 (tagCases 2) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked2_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 2) e) || decide (bad 2 (tagCases 2) e) || valid 2 (tagCases 2) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(1, 37010865325446), (3, 36675857746536), (9, 36675856632441), (33, 36662974810731), (35, 55066859386536), (41, 55066858272681), (0, 55075449493686), (2, 55088330144646), (8, 55075449382326), (10, 55071156304266), (32, 36937843496811), (34, 36929261602746), (40, 55071153158586), (42, 55071153158586)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked2_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 2) e) || decide (bad 3 (tagCases 2) e) || valid 3 (tagCases 2) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked2_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 2) e) || decide (bad 3 (tagCases 2) e) || valid 3 (tagCases 2) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(1, 55088408664966), (3, 73811077257576), (9, 73810808821881), (33, 73811563796331), (35, 73811076995496), (41, 73810808625321), (0, 161771027790006), (2, 161771027790726), (8, 55067017836726), (10, 73809106810536), (32, 73809153136491), (34, 55084147108026), (40, 55079835367866), (42, 73809106798251)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked2_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 3) e) || decide (bad 0 (tagCases 3) e) || valid 0 (tagCases 3) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked3_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 3) e) || decide (bad 0 (tagCases 3) e) || valid 0 (tagCases 3) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 46249205470596), (1, 46249205450136), (2, 45149693757096), (3, 36333062366616), (4, 45149675931576), (5, 36328499033496), (6, 36323935631016), (7, 72637421627541), (8, 44050182067881), (9, 36333063414921), (10, 36333064393866), (12, 40751566768056), (13, 107821786315416), (14, 90229600336296), (16, 44050164242361), (17, 36328500081801), (18, 40751584593576), (19, 125413955578776), (20, 36328502039691), (22, 90229583620536), (24, 36319373276841), (25, 90229607672196), (26, 72637415340201), (28, 72637398624441), (30, 90229600336296), (32, 44050146420666), (33, 41851096286616), (34, 36323937727626), (35, 125413938863016), (36, 36323938706571), (37, 107821752883896), (40, 36319374325146), (41, 125413923130281), (42, 107821793647236), (44, 72637382891706), (45, 107821786315416), (48, 36319375304091), (49, 107821737151161), (50, 90229552155066), (51, 125413955578776), (52, 125413961866116)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked3_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 3) e) || decide (bad 1 (tagCases 3) e) || valid 1 (tagCases 3) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked3_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 3) e) || decide (bad 1 (tagCases 3) e) || valid 1 (tagCases 3) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36903356884356), (1, 36972076090776), (2, 36903356548776), (3, 36697198058121), (4, 36903338723256), (5, 36765899709321), (6, 36765881887626), (7, 22678352607381), (8, 36834637010601), (9, 36697198119576), (10, 36628478708136), (12, 36628398163896), (13, 36628397848971), (14, 36697099500171), (16, 36834619185081), (17, 36765899770776), (18, 36628415989416), (19, 36628415670666), (20, 36628460947896), (22, 36765818973066), (24, 36765864127386), (25, 23777864235396), (26, 36697081739931), (28, 36765801212826), (30, 25701976349316), (32, 36834601363386), (33, 36697135531416), (34, 36765882010536), (35, 36697135143561), (36, 36697162599096), (37, 36765836794761), (40, 36765864188841), (41, 36697135205016), (42, 24808656321156), (44, 36765801274281), (45, 25633273653636), (48, 36697144777401), (49, 36765836856216), (50, 36765819095976), (51, 24533778741636), (52, 25908151167876)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked3_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 3) e) || decide (bad 2 (tagCases 3) e) || valid 2 (tagCases 3) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked3_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 3) e) || decide (bad 2 (tagCases 3) e) || valid 2 (tagCases 3) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 18241577182596), (1, 36306356429976), (2, 36310651327656), (3, 18026828429976), (4, 36314928469176), (5, 18095546854296), (6, 18099840768936), (7, 18026821548696), (8, 36310651258281), (9, 18022533528201), (10, 17953814116746), (12, 36315347981496), (13, 36327964505496), (14, 36323668489896), (16, 36314928399801), (17, 18091251952521), (18, 36311054128296), (19, 36332260451736), (20, 17953813129611), (22, 36323668420536), (24, 18099839781801), (25, 18022527629961), (26, 36319640909481), (28, 36319640840121), (30, 18099836591016), (32, 36314910574266), (33, 36307027600536), (34, 18091250965386), (35, 36332260382376), (36, 18022531553931), (37, 36327964366776), (40, 18095544880026), (41, 36332528748201), (42, 17953809201546), (44, 36319909205946), (45, 18095542676376), (48, 18026825468571), (49, 36328232732601), (50, 36324205152186), (51, 18026824252056), (52, 17953810180491)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked3_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 3) e) || decide (bad 3 (tagCases 3) e) || valid 3 (tagCases 3) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked3_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 3) e) || decide (bad 3 (tagCases 3) e) || valid 3 (tagCases 3) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36332062020996), (1, 36332062004376), (2, 36332060894376), (3, 36332056636056), (4, 36327749153976), (5, 36327744895896), (6, 36323434199976), (7, 107821743449481), (8, 36332059780521), (9, 36332055653001), (10, 36332055714186), (12, 36310632461496), (13, 36310632135576), (14, 36306321439656), (16, 36327748040121), (17, 36327743912841), (18, 36314944201896), (19, 36314943875736), (20, 36327744035211), (22, 36306322483896), (24, 36319122521001), (25, 107821760226456), (26, 36302009760681), (28, 36302010804921), (30, 90230608927656), (32, 36323436295866), (33, 36314945311896), (34, 36323432233866), (35, 36314944919976), (36, 36323432295051), (37, 36310634224056), (40, 36319121537946), (41, 36314944981161), (42, 90229590955176), (44, 36302010866106), (45, 107822793927576), (48, 36319121599131), (49, 36310634285241), (50, 36306322606266), (51, 125414711540376), (52, 90229606618296)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked3_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked4_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 4) e) || decide (bad 0 (tagCases 4) e) || valid 0 (tagCases 4) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked4_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 4) e) || decide (bad 0 (tagCases 4) e) || valid 0 (tagCases 4) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 44050146436791), (1, 39652037273271), (2, 72637448894631), (3, 36312662178441), (4, 36323937520251), (5, 178190496995256), (6, 36323935561656), (7, 72637387020471), (8, 90229617113511), (9, 36312661195416), (10, 107821757926266), (12, 72637448890551), (14, 40751560505256), (16, 36319374187131), (17, 178190481262521), (18, 90229617109431), (20, 107821757926266), (22, 107821757922186), (24, 36319373207481), (25, 90229556283831), (26, 39652049860521), (28, 107821740161946), (30, 107821755833226)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked4_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked4_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 4) e) || decide (bad 1 (tagCases 4) e) || valid 1 (tagCases 4) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked4_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 4) e) || decide (bad 1 (tagCases 4) e) || valid 1 (tagCases 4) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36834601379511), (1, 36559660820151), (2, 36559723608231), (3, 36312664267401), (4, 36559723604151), (5, 36697181281161), (6, 36697162414986), (7, 36559660689591), (8, 36628425259431), (9, 36312664328856), (10, 23365530794151), (12, 36559723604151), (14, 24671184198276), (16, 36628425255351), (17, 36697181342616), (18, 36628425255351), (20, 24739903216506), (22, 36697099500426), (24, 36697144654746), (25, 36628362340791), (26, 24671167416981), (28, 36697081740186), (30, 24671184132996)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked4_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked4_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 4) e) || decide (bad 2 (tagCases 4) e) || valid 2 (tagCases 4) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked4_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 4) e) || decide (bad 2 (tagCases 4) e) || valid 2 (tagCases 4) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36310615607991), (1, 36310783462071), (2, 18039706311591), (3, 36306489670296), (4, 17910862338171), (5, 36315083658936), (6, 36316425508536), (7, 36315083658936), (8, 18044002257831), (9, 36302463138441), (10, 17915154356346), (12, 17910862338171), (13, 36327965549976), (14, 17966698883496), (16, 17979580762491), (17, 36315352024761), (18, 17979580762491), (19, 18026821483416), (20, 17910859389051), (22, 36328502285451), (24, 36316157134521), (25, 36315352024761), (26, 17897979472041), (28, 36328502216091), (30, 17953808951691)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked4_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked4_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 4) e) || decide (bad 3 (tagCases 4) e) || valid 3 (tagCases 4) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked4_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 4) e) || decide (bad 3 (tagCases 4) e) || valid 3 (tagCases 4) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36323436292791), (1, 36306319600311), (2, 71507802229671), (3, 36311720549016), (4, 36323438512251), (5, 36327762713016), (6, 36323434199736), (7, 36306319484811), (8, 89095676533671), (9, 36311720610441), (10, 36310649227386), (12, 17975413721211), (13, 55046353218456), (14, 36307123600296), (16, 36319126772091), (17, 36327762774201), (18, 17902399281531), (19, 36311720549016), (20, 72637402679991), (22, 36306321439416), (24, 36319122520761), (25, 36302008788891), (26, 36302811921321), (28, 36302009760441), (30, 90229586957496)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked4_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 5) e) || decide (bad 0 (tagCases 5) e) || valid 0 (tagCases 5) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked5_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 5) e) || decide (bad 0 (tagCases 5) e) || valid 0 (tagCases 5) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 44050163209911), (1, 72637465671831), (2, 39652038317751), (3, 90229669395081), (4, 36328232487291), (5, 36328230524856), (6, 160598310954936), (7, 72637387020471), (8, 90229617113751), (9, 107821758974841), (10, 36312661195176), (12, 72637465663671), (13, 40751560570776), (32, 36319374190971), (33, 90229617105591), (34, 160598295218106), (36, 107821758974841), (37, 107821758970761), (40, 36319373203386), (41, 107821740161961), (42, 90229555235511), (44, 107821740161961), (45, 107821755837321)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked5_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 5) e) || decide (bad 1 (tagCases 5) e) || valid 1 (tagCases 5) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked5_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 5) e) || decide (bad 1 (tagCases 5) e) || valid 1 (tagCases 5) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36834618152631), (1, 36559740385431), (2, 36559661864631), (3, 36628477541001), (4, 36559740377271), (5, 36697179192201), (6, 36697164503946), (7, 36559661734071), (8, 36628425259671), (9, 23365530859671), (10, 36312664328616), (12, 36559740377271), (13, 24671184202116), (32, 36628425251511), (33, 36628425251511), (34, 36697164565416), (36, 24739903220601), (37, 36697100549001), (40, 36697144654761), (41, 23365530729111), (42, 36628362336951), (44, 36697081740201), (45, 24671184071556)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked5_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 5) e) || decide (bad 2 (tagCases 5) e) || valid 2 (tagCases 5) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked5_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 5) e) || decide (bad 2 (tagCases 5) e) || valid 2 (tagCases 5) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36310632384951), (1, 18039706377111), (2, 36310783527351), (3, 17966698883736), (4, 17906568419451), (5, 36316692895416), (6, 36315082675896), (7, 36315082675896), (8, 18048297225111), (9, 17915154421881), (10, 36302463138186), (12, 17906568419451), (13, 17966698883736), (14, 36323670582696), (32, 17975285795451), (33, 17975285795451), (34, 36315350976186), (35, 18026821417896), (36, 17906564487291), (37, 36324207383691), (40, 36316156085946), (41, 36307024263081), (42, 36315350976186), (44, 36324207248811), (45, 17953808947851)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked5_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 5) e) || decide (bad 3 (tagCases 5) e) || valid 3 (tagCases 5) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked5_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 5) e) || decide (bad 3 (tagCases 5) e) || valid 3 (tagCases 5) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36327731259831), (1, 71512097196951), (2, 36306336377271), (3, 18052672674456), (4, 36327732430971), (5, 36327729166776), (6, 36323467745976), (7, 36306336257931), (8, 89095676537751), (9, 36310649292921), (10, 36311720610186), (12, 17979691911291), (13, 36307140377496), (14, 55046336441256), (32, 36319125723771), (33, 17902382504571), (34, 36323467806906), (35, 36311720548776), (36, 72637403728311), (37, 36306338216376), (40, 36319122520506), (41, 107821752956841), (42, 36302008784811), (44, 36302009760186), (45, 90229586896056)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked5_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 6) e) || decide (bad 0 (tagCases 6) e) || valid 0 (tagCases 6) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked6_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 6) e) || decide (bad 0 (tagCases 6) e) || valid 0 (tagCases 6) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 45149674833591), (1, 72637465672071), (2, 90229633890951), (3, 107821758978936), (8, 39652038379191), (9, 90229669395096), (10, 72637483415976), (16, 36328232491131), (17, 36328230520761), (18, 72637465659831), (19, 107821758970776), (24, 143006124910521), (25, 72637387016631), (32, 36323669158011), (33, 90229633878711), (34, 36323668166586), (35, 107821741210536), (40, 143006109177786), (42, 90229555235511), (48, 107821758978936), (49, 107821758970776), (50, 107821741210536), (51, 107821755837336)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked6_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 6) e) || decide (bad 1 (tagCases 6) e) || valid 1 (tagCases 6) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked6_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 6) e) || decide (bad 1 (tagCases 6) e) || valid 1 (tagCases 6) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36903337625271), (1, 36559740385671), (2, 36628442036871), (3, 23365530859911), (8, 36559661926071), (9, 36628477541016), (10, 36559758129576), (16, 36559740373431), (17, 36697179192216), (18, 36559740373431), (19, 23365530859911), (24, 36697147726746), (25, 36559661730231), (32, 36628442024631), (33, 36628442024631), (34, 36697161431976), (35, 23365530794631), (40, 36697147788201), (42, 36628363381431), (48, 24808622697336), (49, 36697100549016), (50, 36697082788776), (51, 24671184006036)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked6_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 6) e) || decide (bad 2 (tagCases 6) e) || valid 2 (tagCases 6) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked6_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 6) e) || decide (bad 2 (tagCases 6) e) || valid 2 (tagCases 6) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36310632450231), (1, 18044001344391), (2, 18048297290631), (3, 17915154422136), (8, 36310783531191), (9, 17966698883721), (10, 17897979472266), (16, 17902273452411), (17, 36316691846841), (18, 17902273452411), (19, 36302730475416), (24, 36315081627321), (25, 36315081627321), (26, 36319375615401), (32, 17970991876731), (33, 17970991876731), (34, 36316423472826), (35, 36307024328616), (40, 36315349993146), (41, 18026821352361), (42, 36315349993146), (48, 17902269520251), (49, 36319912416411), (50, 36319912347051), (51, 17953808943771)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked6_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 6) e) || decide (bad 3 (tagCases 6) e) || valid 3 (tagCases 6) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked6_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 6) e) || decide (bad 3 (tagCases 6) e) || valid 3 (tagCases 6) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36327732308151), (1, 71512097201031), (2, 89099971505031), (3, 36310649293176), (8, 36306336442551), (9, 18052672674441), (10, 18052672735626), (16, 36327731382651), (17, 36327729166521), (18, 17979675134331), (19, 107821753087896), (24, 36319172778681), (25, 36306336253851), (26, 55046319664041), (32, 36323419642491), (33, 17906660694651), (34, 36323417487546), (35, 107821753022376), (40, 36319172839866), (41, 36311720548521), (42, 36302025557931), (48, 72637403732151), (49, 36306338216121), (50, 36302026537146), (51, 90229586830521)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked6_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked7_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 7) e) || decide (bad 0 (tagCases 7) e) || valid 0 (tagCases 7) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked7_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 7) e) || decide (bad 0 (tagCases 7) e) || valid 0 (tagCases 7) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 150702522659691), (1, 24233589290136), (2, 24229025887656), (3, 18101982045336), (4, 27532123726731), (5, 36328246318776), (6, 36323699697336), (7, 55045721135286), (8, 24224462489001), (9, 18101983093641), (10, 18101984072586), (12, 36308119926456), (13, 90230656121496), (14, 72638470142376), (16, 26432612033691), (17, 36328230586041), (18, 36308102104761), (19, 18101981975976), (20, 106696960940931), (22, 111120005897091), (24, 36319137343161), (25, 72637890398646), (26, 55046285146281), (28, 111119989115796), (30, 111120005897091), (32, 26428048631211), (33, 36303538706106), (34, 36323668231866), (35, 18101982045336), (36, 106692397607811), (37, 110020510985091), (40, 36319121610426), (41, 18101983093641), (42, 90229806959286), (44, 110020477422501), (45, 110020510985091), (48, 106687834205076), (49, 108920999291796), (50, 108920982510501), (51, 108920999291796), (52, 75937004304696)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked7_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked7_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 7) e) || decide (bad 1 (tagCases 7) e) || valid 1 (tagCases 7) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked7_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 7) e) || decide (bad 1 (tagCases 7) e) || valid 1 (tagCases 7) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 10469554549611), (1, 8133092783256), (2, 8128529380776), (3, 36629472561801), (4, 36308198569656), (5, 8133092264841), (6, 8128528866186), (7, 36491462416566), (8, 8123965982121), (9, 36629472623256), (10, 36560753211816), (12, 36308119926456), (13, 24464762579331), (14, 24533465275011), (16, 36308180747961), (17, 8133092326296), (18, 36308102104761), (19, 23366604601731), (20, 7239739145091), (22, 25701697936266), (24, 8123965528986), (25, 36560165112246), (26, 24533448493716), (28, 25701680176026), (30, 24533465209731), (32, 36303617349306), (33, 36303538706106), (34, 8128528989096), (35, 23366604536451), (36, 7303895284611), (37, 25701715757961), (40, 8123965590441), (41, 23297884994196), (42, 36628615105206), (44, 25701680237481), (45, 24464762448771), (48, 7299331881876), (49, 25701715819416), (50, 25701698059176), (51, 24396042906516), (52, 24808359504771)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked7_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked7_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 7) e) || decide (bad 2 (tagCases 7) e) || valid 2 (tagCases 7) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked7_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 7) e) || decide (bad 2 (tagCases 7) e) || valid 2 (tagCases 7) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36325311395691), (1, 36303839605656), (2, 36307849360296), (3, 17954882435736), (4, 36299546773131), (5, 36312425514936), (6, 36312140371896), (7, 36310553806776), (8, 36307564147881), (9, 17950587533961), (10, 17881868122506), (12, 36297937229451), (13, 36329909085336), (14, 36325613069736), (16, 36303840687771), (17, 36312426493881), (18, 36301963757211), (19, 18022340909976), (20, 17882674518411), (22, 17911931877771), (24, 36311856207801), (25, 36310822172601), (26, 36321317119401), (28, 17843212404891), (30, 17881868118411), (32, 36307850442411), (33, 36306240898731), (34, 36312142329786), (35, 18026635807656), (36, 17951125555851), (37, 17976355338891), (40, 36311857186746), (41, 18026636786601), (42, 36311072782266), (44, 17838916393131), (45, 17950587525771), (48, 17955152083611), (49, 17972059327131), (50, 17903339854251), (51, 17954882423451), (52, 17881868425611)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked7_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked7_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 7) e) || decide (bad 3 (tagCases 7) e) || valid 3 (tagCases 7) e (row e))=true := by
  intro targetMask shared tagCases pairBit eadj triFree feasible bad adjB decode valid
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have checked7_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 7) e) || decide (bad 3 (tagCases 7) e) || valid 3 (tagCases 7) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 141880580126571), (1, 18301516989336), (2, 18228502549416), (3, 18052406270616), (4, 10604879754891), (5, 18301516466616), (6, 18228502026936), (7, 71490438928011), (8, 18155488105641), (9, 18052405287561), (10, 18052405348746), (12, 5811796915851), (13, 36307409791896), (14, 36303099095976), (16, 9505351354011), (17, 18301516527801), (18, 5738782475931), (19, 25316066282136), (20, 71078074487736), (22, 72637953055416), (24, 18155487648441), (25, 53898253928091), (26, 36298787417001), (28, 55045767072441), (30, 72637953055416), (32, 9432336914091), (33, 4639254075051), (34, 18228502149306), (35, 25315264121256), (36, 88597246092216), (37, 90229870668216), (40, 18155487709626), (41, 25315264182441), (42, 53893943232171), (44, 55045498702266), (45, 90229870668216), (48, 88524231648441), (49, 90229602298041), (50, 72637416315066), (51, 90229602298041), (52, 90229870668216)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked7_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_cover :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let cap (l:List Nat):Bool:=
    (List.range 4).all fun i=>decide ((l.filter fun a=>a.testBit i).length≤(if i=3 then 2 else 1))
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 16).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap)
  let weight (l:List Nat) (i:Nat):Nat:=(l.filter fun a=>a.testBit i).length
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let admTags (l:List Nat):Bool:=
    decide (weight l 0=1 ∧ weight l 1=1 ∧ weight l 2=1 ∧ (weight l 3=1∨weight l 3=2)) &&
      (List.range 4).all fun i=>(List.range 4).all fun j=>
        !(decide (i<j) && (decide (j<3) || decide (weight l 3=1))) || !(shared l i j)
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  ∀ (m:Fin 4) (l:List Nat) (e:Fin 64) (hl:l∈gen 8 0) (ht:admTags l=true)
    (htri:triFree e.val=true) (hf:feasible l e.val=true), (∃ n,valid m l e.val n=true)∨bad m l e.val := by
  intro targetMask cap gen weight shared admTags pairBit eadj triFree feasible bad adjB decode valid
  let tagCases : Fin 8 → List Nat := ![[0, 0, 0, 0, 0, 1, 10, 12],[0, 0, 0, 0, 0, 2, 9, 12],[0, 0, 0, 0, 0, 4, 9, 10],[0, 0, 0, 0, 1, 2, 4, 8],[0, 0, 0, 0, 1, 2, 8, 12],[0, 0, 0, 0, 1, 4, 8, 10],[0, 0, 0, 0, 2, 4, 8, 9],[0, 0, 0, 1, 2, 4, 8, 8]]
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  have cases_complete : ∀ (l:List Nat) (hl:l∈gen 8 0) (ht:admTags l=true), ∃ a:Fin 8,tagCases a=l := @packed_cases_complete
  have checked0_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 0) e) || decide (bad 0 (tagCases 0) e) || valid 0 (tagCases 0) e (row e))=true := @packed_checked0_0
  have checked0_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 0) e) || decide (bad 1 (tagCases 0) e) || valid 1 (tagCases 0) e (row e))=true := @packed_checked0_1
  have checked0_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 0) e) || decide (bad 2 (tagCases 0) e) || valid 2 (tagCases 0) e (row e))=true := @packed_checked0_2
  have checked0_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 0) e) || decide (bad 3 (tagCases 0) e) || valid 3 (tagCases 0) e (row e))=true := @packed_checked0_3
  have checked1_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 1) e) || decide (bad 0 (tagCases 1) e) || valid 0 (tagCases 1) e (row e))=true := @packed_checked1_0
  have checked1_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 1) e) || decide (bad 1 (tagCases 1) e) || valid 1 (tagCases 1) e (row e))=true := @packed_checked1_1
  have checked1_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 1) e) || decide (bad 2 (tagCases 1) e) || valid 2 (tagCases 1) e (row e))=true := @packed_checked1_2
  have checked1_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 1) e) || decide (bad 3 (tagCases 1) e) || valid 3 (tagCases 1) e (row e))=true := @packed_checked1_3
  have checked2_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 2) e) || decide (bad 0 (tagCases 2) e) || valid 0 (tagCases 2) e (row e))=true := @packed_checked2_0
  have checked2_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 2) e) || decide (bad 1 (tagCases 2) e) || valid 1 (tagCases 2) e (row e))=true := @packed_checked2_1
  have checked2_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 2) e) || decide (bad 2 (tagCases 2) e) || valid 2 (tagCases 2) e (row e))=true := @packed_checked2_2
  have checked2_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 2) e) || decide (bad 3 (tagCases 2) e) || valid 3 (tagCases 2) e (row e))=true := @packed_checked2_3
  have checked3_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 3) e) || decide (bad 0 (tagCases 3) e) || valid 0 (tagCases 3) e (row e))=true := @packed_checked3_0
  have checked3_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 3) e) || decide (bad 1 (tagCases 3) e) || valid 1 (tagCases 3) e (row e))=true := @packed_checked3_1
  have checked3_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 3) e) || decide (bad 2 (tagCases 3) e) || valid 2 (tagCases 3) e (row e))=true := @packed_checked3_2
  have checked3_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 3) e) || decide (bad 3 (tagCases 3) e) || valid 3 (tagCases 3) e (row e))=true := @packed_checked3_3
  have checked4_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 4) e) || decide (bad 0 (tagCases 4) e) || valid 0 (tagCases 4) e (row e))=true := @packed_checked4_0
  have checked4_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 4) e) || decide (bad 1 (tagCases 4) e) || valid 1 (tagCases 4) e (row e))=true := @packed_checked4_1
  have checked4_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 4) e) || decide (bad 2 (tagCases 4) e) || valid 2 (tagCases 4) e (row e))=true := @packed_checked4_2
  have checked4_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 4) e) || decide (bad 3 (tagCases 4) e) || valid 3 (tagCases 4) e (row e))=true := @packed_checked4_3
  have checked5_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 5) e) || decide (bad 0 (tagCases 5) e) || valid 0 (tagCases 5) e (row e))=true := @packed_checked5_0
  have checked5_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 5) e) || decide (bad 1 (tagCases 5) e) || valid 1 (tagCases 5) e (row e))=true := @packed_checked5_1
  have checked5_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 5) e) || decide (bad 2 (tagCases 5) e) || valid 2 (tagCases 5) e (row e))=true := @packed_checked5_2
  have checked5_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 5) e) || decide (bad 3 (tagCases 5) e) || valid 3 (tagCases 5) e (row e))=true := @packed_checked5_3
  have checked6_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 6) e) || decide (bad 0 (tagCases 6) e) || valid 0 (tagCases 6) e (row e))=true := @packed_checked6_0
  have checked6_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 6) e) || decide (bad 1 (tagCases 6) e) || valid 1 (tagCases 6) e (row e))=true := @packed_checked6_1
  have checked6_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 6) e) || decide (bad 2 (tagCases 6) e) || valid 2 (tagCases 6) e (row e))=true := @packed_checked6_2
  have checked6_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 6) e) || decide (bad 3 (tagCases 6) e) || valid 3 (tagCases 6) e (row e))=true := @packed_checked6_3
  have checked7_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 7) e) || decide (bad 0 (tagCases 7) e) || valid 0 (tagCases 7) e (row e))=true := @packed_checked7_0
  have checked7_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 7) e) || decide (bad 1 (tagCases 7) e) || valid 1 (tagCases 7) e (row e))=true := @packed_checked7_1
  have checked7_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 7) e) || decide (bad 2 (tagCases 7) e) || valid 2 (tagCases 7) e (row e))=true := @packed_checked7_2
  have checked7_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tagCases 7) e) || decide (bad 3 (tagCases 7) e) || valid 3 (tagCases 7) e (row e))=true := @packed_checked7_3
  have cover (m:Fin 4) (l:List Nat) (e:Fin 64) (hl:l∈gen 8 0) (ht:admTags l=true)
      (htri:triFree e.val=true) (hf:feasible l e.val=true): (∃ n,valid m l e.val n=true)∨bad m l e.val:=by
    obtain ⟨a,ha⟩:=cases_complete l hl ht
    subst l
    have hh:∃ row:Nat→Nat,(List.range 64).all (fun e=> !(triFree e && feasible (tagCases a) e) || decide (bad m (tagCases a) e) || valid m (tagCases a) e (row e))=true:=by
      fin_cases a <;> fin_cases m
      · exact checked0_0
      · exact checked0_1
      · exact checked0_2
      · exact checked0_3
      · exact checked1_0
      · exact checked1_1
      · exact checked1_2
      · exact checked1_3
      · exact checked2_0
      · exact checked2_1
      · exact checked2_2
      · exact checked2_3
      · exact checked3_0
      · exact checked3_1
      · exact checked3_2
      · exact checked3_3
      · exact checked4_0
      · exact checked4_1
      · exact checked4_2
      · exact checked4_3
      · exact checked5_0
      · exact checked5_1
      · exact checked5_2
      · exact checked5_3
      · exact checked6_0
      · exact checked6_1
      · exact checked6_2
      · exact checked6_3
      · exact checked7_0
      · exact checked7_1
      · exact checked7_2
      · exact checked7_3
    obtain ⟨row,hr⟩:=hh
    have h:=List.all_eq_true.mp hr e.val (List.mem_range.mpr e.isLt)
    by_cases hb:bad m (tagCases a) e.val
    · exact Or.inr hb
    · exact Or.inl ⟨_,by simpa [htri,hf,hb] using h⟩
  exact @cover

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_hall_exchange :
  ∀ (C : SimpleGraph (Fin 23))
    (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤8)
    (S : Finset (Fin 23)) (hS : S.card=8) (hI : C.IsIndepSet (S : Set (Fin 23)))
    (U R : Finset (Fin 23)) (hU : C.IsIndepSet (U : Set (Fin 23)))
    (hUS : Disjoint U S) (hR : R⊆S)
    (hN : ∀ u∈U,∀ s∈S,C.Adj u s → s∈R), U.card≤R.card := by
  have hall_exchange (C : SimpleGraph (Fin 23))
      (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤8)
      (S : Finset (Fin 23)) (hS : S.card=8) (hI : C.IsIndepSet (S : Set (Fin 23)))
      (U R : Finset (Fin 23)) (hU : C.IsIndepSet (U : Set (Fin 23)))
      (hUS : Disjoint U S) (hR : R⊆S)
      (hN : ∀ u∈U,∀ s∈S,C.Adj u s → s∈R) : U.card≤R.card := by
    classical
    let W := (S\R)∪U
    have hdis : Disjoint (S\R) U := hUS.symm.mono_left sdiff_subset
    have hWI : C.IsIndepSet (W : Set (Fin 23)) := by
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

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_singleton_distinct :
  ∀ (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤8)
    (S : Finset (Fin 23)) (hS : S.card=8) (hI : C.IsIndepSet (S : Set (Fin 23)))
    (u v p q : Fin 23) (hu : u∉S) (hv : v∉S) (huv : u≠v)
    (hp : S.filter (C.Adj u)={p}) (hq : S.filter (C.Adj v)={q}), p≠q := by
  have hall_exchange : ∀ (C : SimpleGraph (Fin 23))
      (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤8)
      (S : Finset (Fin 23)) (hS : S.card=8) (hI : C.IsIndepSet (S : Set (Fin 23)))
      (U R : Finset (Fin 23)) (hU : C.IsIndepSet (U : Set (Fin 23)))
      (hUS : Disjoint U S) (hR : R⊆S)
      (hN : ∀ u∈U,∀ s∈S,C.Adj u s → s∈R), U.card≤R.card := @packed_hall_exchange
  have singleton_distinct (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤8)
      (S : Finset (Fin 23)) (hS : S.card=8) (hI : C.IsIndepSet (S : Set (Fin 23)))
      (u v p q : Fin 23) (hu : u∉S) (hv : v∉S) (huv : u≠v)
      (hp : S.filter (C.Adj u)={p}) (hq : S.filter (C.Adj v)={q}) : p≠q := by
    classical
    intro h
    subst q
    have hp' : p∈S.filter (C.Adj u) := by rw [hp]; simp
    have hq' : p∈S.filter (C.Adj v) := by rw [hq]; simp
    have hup := (mem_filter.mp hp').2
    have hvp := (mem_filter.mp hq').2
    have hnp : ¬C.Adj u v := (C.isIndepSet_neighborSet_of_triangleFree ht p) hup.symm hvp.symm huv
    let U : Finset (Fin 23) := {u,v}
    let R : Finset (Fin 23) := {p}
    have hUI : C.IsIndepSet (U : Set (Fin 23)) := by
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
      · change s∈({p}:Finset (Fin 23)); exact hp ▸ mem_filter.mpr ⟨hs,had⟩
      · change s∈({p}:Finset (Fin 23)); exact hq ▸ mem_filter.mpr ⟨hs,had⟩
    have hh:=hall_exchange C hα S hS hI U R hUI hUS hRS hN
    simp [U,R,huv] at hh
  exact @singleton_distinct

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_tag_bound :
  let tag (p:Fin 4→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)
  ∀ (p:Fin 4→Bool), tag p<16 := by
  intro tag
  have tag_bound (p:Fin 4→Bool):tag p<16:=by decide +revert
  exact @tag_bound

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_tag_bit :
  let tag (p:Fin 4→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)
  ∀ (p:Fin 4→Bool) (i:Fin 4), (tag p).testBit i.val=p i := by
  intro tag
  have tag_bit (p:Fin 4→Bool) (i:Fin 4):(tag p).testBit i.val=p i:=by decide +revert
  exact @tag_bit

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_tag6_bound :
  let tag6 (p:Fin 6→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
  ∀ (p:Fin 6→Bool), tag6 p<64 := by
  intro tag6
  have tag6_bound (p:Fin 6→Bool):tag6 p<64:=by decide +revert
  exact @tag6_bound

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_tag6_bit :
  let tag6 (p:Fin 6→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
  ∀ (p:Fin 6→Bool) (i:Fin 6), (tag6 p).testBit i.val=p i := by
  intro tag6
  have tag6_bit (p:Fin 6→Bool) (i:Fin 6):(tag6 p).testBit i.val=p i:=by decide +revert
  exact @tag6_bit

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_edge_bound :
  let tag6 (p:Fin 6→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
  let edge (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23):Nat:=
    tag6 ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 2) (x 3))]
  ∀ (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23), edge C x<64 := by
  intro tag6 edge
  have tag6_bound : ∀ (p:Fin 6→Bool), tag6 p<64 := @packed_tag6_bound
  have edge_bound (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23):edge C x<64:=by exact tag6_bound _
  exact @edge_bound

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_edge_bit :
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let tag6 (p:Fin 6→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
  let edge (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23):Nat:=
    tag6 ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 2) (x 3))]
  ∀ (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23) (i j:Fin 4) (hne:i≠j), eadj (edge C x) i.val j.val=decide (C.Adj (x i) (x j)) := by
  intro pairBit eadj tag6 edge
  have tag6_bit : ∀ (p:Fin 6→Bool) (i:Fin 6), (tag6 p).testBit i.val=p i := @packed_tag6_bit
  have edge_bit (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23) (i j:Fin 4) (hne:i≠j):
      eadj (edge C x) i.val j.val=decide (C.Adj (x i) (x j)) := by
    classical
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact tag6_bit _ 0
    · exact tag6_bit _ 1
    · exact tag6_bit _ 2
    · change (edge C x).testBit 0=decide (C.Adj (x 1) (x 0))
      rw [C.adj_comm (x 1) (x 0)]
      exact tag6_bit _ 0
    · exact (hne rfl).elim
    · exact tag6_bit _ 3
    · exact tag6_bit _ 4
    · change (edge C x).testBit 1=decide (C.Adj (x 2) (x 0))
      rw [C.adj_comm (x 2) (x 0)]
      exact tag6_bit _ 1
    · change (edge C x).testBit 3=decide (C.Adj (x 2) (x 1))
      rw [C.adj_comm (x 2) (x 1)]
      exact tag6_bit _ 3
    · exact (hne rfl).elim
    · exact tag6_bit _ 5
    · change (edge C x).testBit 2=decide (C.Adj (x 3) (x 0))
      rw [C.adj_comm (x 3) (x 0)]
      exact tag6_bit _ 2
    · change (edge C x).testBit 4=decide (C.Adj (x 3) (x 1))
      rw [C.adj_comm (x 3) (x 1)]
      exact tag6_bit _ 4
    · change (edge C x).testBit 5=decide (C.Adj (x 3) (x 2))
      rw [C.adj_comm (x 3) (x 2)]
      exact tag6_bit _ 5
    · exact (hne rfl).elim
  exact @edge_bit

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_valid_graph :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  let tag (p:Fin 4→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)
  let tag6 (p:Fin 6→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
  let code (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23) (u:Fin 23):Nat:=tag fun i=>decide (C.Adj (x i) u)
  let edge (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23):Nat:=
    tag6 ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 2) (x 3))]
  ∀ (k:Fin 4) (C : SimpleGraph (Fin 23)) (S : Finset (Fin 23))
    (hi : C.IsIndepSet (S : Set (Fin 23)))
    (x : Fin 4 ↪ Fin 23) (hx : ∀ i,x i∉S)
    (l : List (Fin 23)) (hl : l.length=8) (hn : l.Nodup) (hs : ∀ u∈l,u∈S)
    (m : List Nat) (hm : m=l.map (code C x))
    (n : Nat) (hf : valid k m (edge C x) n=true), targetGraph k ⊑ Cᶜ := by
  intro targetMask targetGraph pairBit eadj adjB decode valid tag tag6 code edge
  have tag_bit : ∀ (p:Fin 4→Bool) (i:Fin 4), (tag p).testBit i.val=p i := @packed_tag_bit
  have edge_bit : ∀ (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23) (i j:Fin 4) (hne:i≠j), eadj (edge C x) i.val j.val=decide (C.Adj (x i) (x j)) := @packed_edge_bit
  have valid_graph (k:Fin 4) (C : SimpleGraph (Fin 23)) (S : Finset (Fin 23))
      (hi : C.IsIndepSet (S : Set (Fin 23)))
      (x : Fin 4 ↪ Fin 23) (hx : ∀ i,x i∉S)
      (l : List (Fin 23)) (hl : l.length=8) (hn : l.Nodup) (hs : ∀ u∈l,u∈S)
      (m : List Nat) (hm : m=l.map (code C x))
      (n : Nat) (hf : valid k m (edge C x) n=true) : targetGraph k ⊑ Cᶜ := by
    classical
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
    obtain ⟨⟨hfn,hfr⟩,hcheck⟩:=hf
    let g (i : Fin 12) := if h : i.val<8 then l[i.val]'(by omega)
      else x ⟨i.val-8,by omega⟩
    have gS (i : Fin 12) (h : i.val<8) : g i∈S := by
      simp only [g,dif_pos h]
      exact hs _ (List.getElem_mem _)
    have gNot (i : Fin 12) (h : ¬i.val<8) : g i∉S := by
      simp only [g,dif_neg h]
      exact hx _
    have gInj : Function.Injective g := by
      intro i j heq
      by_cases h1 : i.val<8 <;> by_cases h2 : j.val<8
      · simp only [g,dif_pos h1,dif_pos h2] at heq
        exact Fin.ext (hn.getElem_inj_iff.mp heq)
      · exact (gNot j h2 (heq ▸ gS i h1)).elim
      · exact (gNot i h1 (heq.symm ▸ gS j h2)).elim
      · simp only [g,dif_neg h1,dif_neg h2] at heq
        have he := congrArg Fin.val (x.injective heq)
        change i.val-8=j.val-8 at he
        apply Fin.ext; omega
    have lowHigh (i j : Fin 12) (hil : i.val<8) (hjl : ¬j.val<8)
        (ha : C.Adj (g i) (g j)) :
        (m[i.val]!).testBit (j.val-8)=true := by
      have hml : m.length=8 := by simp [hm,hl]
      rw [hm,getElem!_pos _ _ (by simp [hl]; omega),List.getElem_map]
      change (tag (fun k=>decide (C.Adj (x k) l[i.val]))).testBit (j.val-8)=true
      have hbit:=tag_bit (fun k=>decide (C.Adj (x k) l[i.val])) ⟨j.val-8,by omega⟩
      change (tag (fun k=>decide (C.Adj (x k) l[i.val]))).testBit (j.val-8)=decide (C.Adj (x ⟨j.val-8,by omega⟩) l[i.val]) at hbit
      rw [hbit]
      have hh : C.Adj (x ⟨j.val-8,by omega⟩) l[i.val] := by simpa [g,hil,hjl] using ha.symm
      exact decide_eq_true hh
    have sound (i j : Fin 12) (ha : C.Adj (g i) (g j)) :
        adjB m (edge C x) i.val j.val=true := by
      by_cases hil : i.val<8 <;> by_cases hjl : j.val<8
      · exact (hi (gS i hil) (gS j hjl) ha.ne ha).elim
      · simpa [adjB,hil,hjl] using lowHigh i j hil hjl ha
      · simpa [adjB,hil,hjl] using lowHigh j i hjl hil ha.symm
      · have hne : i.val≠j.val := fun h=>ha.ne (congrArg g (Fin.ext h))
        have hne' : (⟨i.val-8,by omega⟩ : Fin 4)≠⟨j.val-8,by omega⟩ :=
          fun h=>hne (by have he := congrArg Fin.val h; change i.val-8=j.val-8 at he; omega)
        have hh : C.Adj (x ⟨i.val-8,by omega⟩) (x ⟨j.val-8,by omega⟩) := by
          simpa [g,hil,hjl] using ha
        have he := edge_bit C x _ _ hne'
        change eadj (edge C x) (i.val-8) (j.val-8) =
          decide (C.Adj (x ⟨i.val-8,by omega⟩) (x ⟨j.val-8,by omega⟩)) at he
        simp [adjB,hil,hjl,hne,he,hh]
    let idx (i:Fin 12):Fin 12 := ⟨decode n i.val,hfr _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)⟩
    have idxInj:Function.Injective idx:=by
      intro i j h
      apply Fin.ext
      have hh:=congrArg Fin.val h
      change decode n i.val=decode n j.val at hh
      have hfn':((List.range 12).map (decode n)).Nodup:=hfn
      have hg:((List.range 12).map (decode n))[i.val]'(by simp) = ((List.range 12).map (decode n))[j.val]'(by simp):=by simpa only [List.getElem_map,List.getElem_range] using hh
      exact hfn'.getElem_inj_iff.mp hg
    let F := g ∘ idx
    refine ⟨⟨⟨F,?_⟩,gInj.comp idxInj⟩⟩
    intro i j h
    apply (compl_adj C _ _).mpr
    refine ⟨fun he=>h.1 (idxInj (gInj he)),?_⟩
    intro ha
    have hs' := sound _ _ ha
    have hc := hcheck _ (List.mem_range.mpr i.isLt) _ (List.mem_range.mpr j.isLt)
    have hn' : i.val≠j.val := fun he=>h.1 (Fin.ext he)
    change adjB m (edge C x) (decode n i.val) (decode n j.val) = true at hs'
    have htb : (targetMask k).testBit (min i.val j.val*12+max i.val j.val) =false := by simpa using h.2
    rw [htb,hs'] at hc
    simp [hn'] at hc
  exact @valid_graph

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_four_low :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let badActual (k:Fin 4) (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 4↪Fin 23):Prop :=
    let sh (i:Fin 3):Prop:=∃ u∈S,C.Adj (x (Fin.castAdd 1 i)) u ∧ C.Adj (x 3) u
    k.val<2 ∧ ((∃ i j:Fin 3,i≠j ∧ C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j)) ∧ sh i ∧ sh j)∨
      (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ C.Adj (x 3) (x (Fin.castAdd 1 i)) ∧ C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j)) ∧ C.Adj (x (Fin.castAdd 1 j)) (x (Fin.castAdd 1 k)) ∧ sh k))
  ∀ (k:Fin 4) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤8)
    (S:Finset (Fin 23)) (hS:S.card=8) (hi:C.IsIndepSet (S:Set (Fin 23)))
    (x:Fin 4↪Fin 23) (hx:∀ i,x i∉S) (hd:∀ i:Fin 4,i.val<3→(S.filter (C.Adj (x i))).card=1)
    (hd3:(S.filter (C.Adj (x 3))).card=1∨(S.filter (C.Adj (x 3))).card=2), targetGraph k ⊑ Cᶜ ∨ ((S.filter (C.Adj (x 3))).card=2 ∧ badActual k C S x) := by
  intro targetMask targetGraph badActual
  let cap (l:List Nat):Bool:=
    (List.range 4).all fun i=>decide ((l.filter fun a=>a.testBit i).length≤(if i=3 then 2 else 1))
  let gen : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 16).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap)
  let weight (l:List Nat) (i:Nat):Nat:=(l.filter fun a=>a.testBit i).length
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let admTags (l:List Nat):Bool:=
    decide (weight l 0=1 ∧ weight l 1=1 ∧ weight l 2=1 ∧ (weight l 3=1∨weight l 3=2)) &&
      (List.range 4).all fun i=>(List.range 4).all fun j=>
        !(decide (i<j) && (decide (j<3) || decide (weight l 3=1))) || !(shared l i j)
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
  let bad (m:Fin 4) (l:List Nat) (e:Nat):Prop := m.val<2 ∧ (
    (∃ i j:Fin 3,i≠j ∧ eadj e i.val j.val=true ∧ shared l i.val 3=true ∧ shared l j.val 3=true) ∨
    (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ eadj e 3 i.val=true ∧ eadj e i.val j.val=true ∧ eadj e j.val k.val=true ∧ shared l k.val 3=true))
  letI inst_bad (m:Fin 4) (l:List Nat) (e:Nat):Decidable (bad m l e):=by unfold bad;infer_instance
  let adjB (l:List Nat) (e i j:Nat):Bool:=
    if i<8 then if j<8 then false else (l[i]!).testBit (j-8)
    else if j<8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && eadj e (i-8) (j-8)
  let decode (n:Nat) (i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (l:List Nat) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB l e (decode n i) (decode n j)))
  let tag (p:Fin 4→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)
  let tag6 (p:Fin 6→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
  let code (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23) (u:Fin 23):Nat:=tag fun i=>decide (C.Adj (x i) u)
  let edge (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23):Nat:=
    tag6 ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 2) (x 3))]
  have gen_complete : ∀ (l:List Nat) (lo:Nat)
      (hs:l.Pairwise (·≤·)) (hr:∀ a∈l,lo≤a ∧ a<16) (hw:cap l=true), l∈gen l.length lo := @packed_gen_complete
  have cover : ∀ (m:Fin 4) (l:List Nat) (e:Fin 64) (hl:l∈gen 8 0) (ht:admTags l=true)
      (htri:triFree e.val=true) (hf:feasible l e.val=true), (∃ n,valid m l e.val n=true)∨bad m l e.val := @packed_cover
  have singleton_distinct : ∀ (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤8)
      (S : Finset (Fin 23)) (hS : S.card=8) (hI : C.IsIndepSet (S : Set (Fin 23)))
      (u v p q : Fin 23) (hu : u∉S) (hv : v∉S) (huv : u≠v)
      (hp : S.filter (C.Adj u)={p}) (hq : S.filter (C.Adj v)={q}), p≠q := @packed_singleton_distinct
  have tag_bound : ∀ (p:Fin 4→Bool), tag p<16 := @packed_tag_bound
  have tag_bit : ∀ (p:Fin 4→Bool) (i:Fin 4), (tag p).testBit i.val=p i := @packed_tag_bit
  have edge_bound : ∀ (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23), edge C x<64 := @packed_edge_bound
  have edge_bit : ∀ (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23) (i j:Fin 4) (hne:i≠j), eadj (edge C x) i.val j.val=decide (C.Adj (x i) (x j)) := @packed_edge_bit
  have valid_graph : ∀ (k:Fin 4) (C : SimpleGraph (Fin 23)) (S : Finset (Fin 23))
      (hi : C.IsIndepSet (S : Set (Fin 23)))
      (x : Fin 4 ↪ Fin 23) (hx : ∀ i,x i∉S)
      (l : List (Fin 23)) (hl : l.length=8) (hn : l.Nodup) (hs : ∀ u∈l,u∈S)
      (m : List Nat) (hm : m=l.map (code C x))
      (n : Nat) (hf : valid k m (edge C x) n=true), targetGraph k ⊑ Cᶜ := @packed_valid_graph
  have four_low (k:Fin 4) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤8)
      (S:Finset (Fin 23)) (hS:S.card=8) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (x:Fin 4↪Fin 23) (hx:∀ i,x i∉S) (hd:∀ i:Fin 4,i.val<3→(S.filter (C.Adj (x i))).card=1)
      (hd3:(S.filter (C.Adj (x 3))).card=1∨(S.filter (C.Adj (x 3))).card=2):
      targetGraph k ⊑ Cᶜ ∨ ((S.filter (C.Adj (x 3))).card=2 ∧ badActual k C S x) := by
    classical
    let l:=S.toList.mergeSort (fun a b=>decide (code C x a≤code C x b))
    let m:=l.map (code C x)
    have hp:l.Perm S.toList:=List.mergeSort_perm _ _
    have hl:l.length=8:=hp.length_eq.trans (by simp [hS])
    have hn:l.Nodup:=hp.nodup_iff.mpr S.nodup_toList
    have hs (u:Fin 23):u∈l↔u∈S:=hp.mem_iff.trans Finset.mem_toList
    have hml:m.length=8:=by simp [m,hl]
    have hms:m.Pairwise (·≤·):=by
      apply List.pairwise_map.mpr
      apply (List.pairwise_mergeSort
        (le:=fun a b:Fin 23=>decide (code C x a≤code C x b))
        (fun a b c hab hbc=>decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b=>by rcases le_total (code C x a) (code C x b) with h|h <;> simp [h]) _).imp
      exact fun h=>of_decide_eq_true h
    have hmr:∀ a∈m,0≤a ∧ a<16:=by
      intro a ha
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
      exact ⟨Nat.zero_le _,tag_bound (fun i=>decide (C.Adj (x i) v))⟩
    have hw (j:Fin 4):weight m j.val=(S.filter (C.Adj (x j))).card:=by
      change (m.filter (fun a=>a.testBit j.val)).length=_
      rw [show m=l.map (code C x) from rfl,List.filter_map,List.length_map]
      have he:(fun a=>(code C x a).testBit j.val)=(fun a=>decide (C.Adj (x j) a)):=by funext a;exact tag_bit (fun i=>decide (C.Adj (x i) a)) j
      change (l.filter (fun a=>(code C x a).testBit j.val)).length=_
      rw [he,(hp.filter _).length_eq,OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1.list_card]
    have hrow (j:Fin 4):weight m j.val≤(if j.val=3 then 2 else 1):=by
      rw [hw]
      by_cases he:j.val=3
      · have hj:j=3:=Fin.ext he
        subst j
        rcases hd3 with h|h <;> simp [h]
      · have hj:j.val<3:=by omega
        simp [he,hd j hj]
    have hcap:cap m=true:=by
      unfold cap
      apply List.all_eq_true.mpr
      intro i hi'
      exact decide_eq_true (hrow ⟨i,List.mem_range.mp hi'⟩)
    have hgen:=gen_complete m 0 hms hmr hcap
    rw [hml] at hgen
    have shared_iff (i j:Fin 4):shared m i.val j.val=true ↔ ∃ u∈S,C.Adj (x i) u ∧ C.Adj (x j) u:=by
      unfold shared
      rw [List.any_eq_true]
      constructor
      · rintro ⟨a,ha,hb⟩
        obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ha
        simp only [Bool.and_eq_true] at hb
        have hh:=hb
        exact ⟨u,(hs u).mp hu,of_decide_eq_true ((tag_bit (fun i=>decide (C.Adj (x i) u)) i).symm.trans hh.1),of_decide_eq_true ((tag_bit (fun i=>decide (C.Adj (x i) u)) j).symm.trans hh.2)⟩
      · rintro ⟨u,hu,ha,hb⟩
        refine ⟨code C x u,List.mem_map.mpr ⟨u,(hs u).mpr hu,rfl⟩,?_⟩
        simp only [Bool.and_eq_true]
        exact ⟨(tag_bit (fun i=>decide (C.Adj (x i) u)) i).trans (decide_eq_true ha),(tag_bit (fun i=>decide (C.Adj (x i) u)) j).trans (decide_eq_true hb)⟩
    have hdis (i j:Fin 4) (hne:i≠j) (hdi:(S.filter (C.Adj (x i))).card=1) (hdj:(S.filter (C.Adj (x j))).card=1): shared m i.val j.val=false:=by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨u,hu,ha,hb⟩:=(shared_iff i j).mp h
      obtain ⟨v,hv⟩:=card_eq_one.mp hdi
      obtain ⟨w,hw'⟩:=card_eq_one.mp hdj
      have hvu:u=v:=by have h':u∈S.filter (C.Adj (x i)):=mem_filter.mpr ⟨hu,ha⟩;simpa [hv] using h'
      have hwu:u=w:=by have h':u∈S.filter (C.Adj (x j)):=mem_filter.mpr ⟨hu,hb⟩;simpa [hw'] using h'
      exact (singleton_distinct C ht hα S hS hi (x i) (x j) v w (hx i) (hx j) (x.injective.ne hne) hv hw') (hvu.symm.trans hwu)
    have hw3:weight m 3=(S.filter (C.Adj (x 3))).card:=hw 3
    have htags:admTags m=true:=by
      unfold admTags
      simp only [Bool.and_eq_true]
      refine ⟨decide_eq_true ⟨(hw 0).trans (hd 0 (by decide)),(hw 1).trans (hd 1 (by decide)),(hw 2).trans (hd 2 (by decide)),by rw [hw3];exact hd3⟩,?_⟩
      apply List.all_eq_true.mpr
      intro i hi'
      apply List.all_eq_true.mpr
      intro j hj'
      by_cases hij:i<j
      · by_cases hc:j<3 ∨ weight m 3=1
        · let a:Fin 4:=⟨i,List.mem_range.mp hi'⟩
          let b:Fin 4:=⟨j,List.mem_range.mp hj'⟩
          have hab:a≠b:=fun he=>ne_of_lt hij (congrArg Fin.val he)
          have hai:(S.filter (C.Adj (x a))).card=1:=hd a (by change i<3;have h:=List.mem_range.mp hj';omega)
          have hbi:(S.filter (C.Adj (x b))).card=1:=by
            by_cases hb:j<3
            · exact hd b hb
            · have he:b=3:=Fin.ext (by change j=3;have h:=List.mem_range.mp hj';omega)
              rw [he,←hw3]
              exact hc.resolve_left hb
          have hh:=hdis a b hab hai hbi
          change shared m i j=false at hh
          simp [hij,hh]
        · simp [hij,not_or.mp hc]
      · simp [hij]
    let e:Fin 64:=⟨edge C x,edge_bound C x⟩
    have hfeas:feasible m e.val=true:=by
      unfold feasible
      apply List.all_eq_true.mpr
      intro i hi'
      apply List.all_eq_true.mpr
      intro j hj'
      by_cases hij:i<j
      · by_cases he:eadj e.val i j=true
        · let a:Fin 4:=⟨i,List.mem_range.mp hi'⟩
          let b:Fin 4:=⟨j,List.mem_range.mp hj'⟩
          have hab:a≠b:=fun h=>ne_of_lt hij (congrArg Fin.val h)
          have hh:C.Adj (x a) (x b):=of_decide_eq_true ((edge_bit C x a b hab).symm.trans he)
          have hsh:shared m i j=false:=by
            apply Bool.eq_false_iff.mpr
            intro h
            obtain ⟨u,hu,h1,h2⟩:=(shared_iff a b).mp h
            exact (C.isIndepSet_neighborSet_of_triangleFree ht u) h1.symm h2.symm (x.injective.ne hab) hh
          simp [hij,he,hsh]
        · simp [hij,Bool.eq_false_iff.mpr he]
      · simp [hij]
    have adjT (i j:Fin 4) (hn:i≠j) (h:eadj e.val i.val j.val=true):C.Adj (x i) (x j):=of_decide_eq_true ((edge_bit C x i j hn).symm.trans h)
    have notT (i j r:Fin 4) (hij:i≠j) (hir:i≠r) (hjr:j≠r): Bool.not (eadj e.val i.val j.val && eadj e.val i.val r.val && eadj e.val j.val r.val)=true:=by
      cases h:(eadj e.val i.val j.val && eadj e.val i.val r.val && eadj e.val j.val r.val)
      · rfl
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨a,b⟩,c⟩:=h
        exact False.elim ((C.isIndepSet_neighborSet_of_triangleFree ht (x i)) (adjT i j hij a) (adjT i r hir b) (x.injective.ne hjr) (adjT j r hjr c))
    have htri:triFree e.val=true:=by
      simp only [triFree,Bool.and_eq_true]
      exact ⟨⟨⟨notT 0 1 2 (by decide) (by decide) (by decide),notT 0 1 3 (by decide) (by decide) (by decide)⟩,notT 0 2 3 (by decide) (by decide) (by decide)⟩,notT 1 2 3 (by decide) (by decide) (by decide)⟩
    rcases cover k m e hgen htags htri hfeas with ⟨n,hf⟩|hb
    · exact Or.inl (valid_graph k C S hi x hx l hl hn (fun u hu=>(hs u).mp hu) m rfl n hf)
    · right
      let y (i:Fin 3):Fin 4:=Fin.castAdd 1 i
      have yn (i j:Fin 3) (h:i≠j):y i≠y j:=Fin.castAdd_injective 3 1 |>.ne h
      have yn3 (i:Fin 3):y i≠3:=by intro h;have he:=congrArg Fin.val h;change i.val=3 at he;omega
      have htwo:(S.filter (C.Adj (x 3))).card=2:=by
        rcases hd3 with h1|h2
        · obtain ⟨i,hsh⟩ : ∃ i:Fin 3,shared m i.val 3=true:=by
            rcases hb.2 with ⟨i,j,_,_,hi',_⟩|⟨i,j,r,_,_,_,_,_,_,hr'⟩
            · exact ⟨i,hi'⟩
            · exact ⟨r,hr'⟩
          have hh:=hdis (y i) 3 (yn3 i) (hd (y i) (by exact i.isLt)) h1
          change shared m i.val 3=false at hh
          exact Bool.noConfusion (hh.symm.trans hsh)
        · exact h2
      refine ⟨htwo,?_⟩
      have sh (i:Fin 3) (h:shared m i.val 3=true):∃ u∈S,C.Adj (x (y i)) u ∧ C.Adj (x 3) u:=(shared_iff (y i) 3).mp h
      refine ⟨hb.1,?_⟩
      rcases hb.2 with ⟨i,j,hij,he,hi',hj'⟩|⟨i,j,r,hij,hir,hjr,he1,he2,he3,hr'⟩
      · exact Or.inl ⟨i,j,hij,adjT (y i) (y j) (yn i j hij) he,sh i hi',sh j hj'⟩
      · exact Or.inr ⟨i,j,r,hij,hir,hjr,adjT 3 (y i) (yn3 i).symm he1,adjT (y i) (y j) (yn i j hij) he2,adjT (y j) (y r) (yn j r hjr) he3,sh r hr'⟩
  exact @four_low
def H1 : Prop :=
  ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤7) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

/-- Independence number eight: every maximum independent set has at most three singleton attachments, with the indicated C5 obstruction if a fourth vertex has attachment two. -/
def H2 : Prop :=
  ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤8) →
    (∃ S : Finset (Fin 23), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 23))) →
    (∀ S : Finset (Fin 23), S.card=8 → C.IsIndepSet (S : Set (Fin 23)) → (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=1)).card≤3) →
    (∀ S : Finset (Fin 23), S.card=8 → C.IsIndepSet (S : Set (Fin 23)) →
      ∀ x : Fin 4 ↪ Fin 23, (∀ i,x i∉S) → (∀ i:Fin 4,i.val<3→(S.filter (C.Adj (x i))).card=1) → (S.filter (C.Adj (x 3))).card=2 →
      (let sh (i:Fin 3):Prop:=∃ u∈S,C.Adj (x (Fin.castAdd 1 i)) u ∧ C.Adj (x 3) u
       m.val<2 ∧ ((∃ i j:Fin 3,i≠j ∧ C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j)) ∧ sh i ∧ sh j)∨
         (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ C.Adj (x 3) (x (Fin.castAdd 1 i)) ∧ C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j)) ∧ C.Adj (x (Fin.castAdd 1 j)) (x (Fin.castAdd 1 k)) ∧ sh k)))) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1.H1 := by
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let badActual (k:Fin 4) (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 4↪Fin 23):Prop :=
    let sh (i:Fin 3):Prop:=∃ u∈S,C.Adj (x (Fin.castAdd 1 i)) u ∧ C.Adj (x 3) u
    k.val<2 ∧ ((∃ i j:Fin 3,i≠j ∧ C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j)) ∧ sh i ∧ sh j)∨
      (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ C.Adj (x 3) (x (Fin.castAdd 1 i)) ∧ C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j)) ∧ C.Adj (x (Fin.castAdd 1 j)) (x (Fin.castAdd 1 k)) ∧ sh k))
  classical
  intro h1 h2 m C ht hα
  change targetGraph m ⊑ Cᶜ
  by_cases h7:∀ S:Finset (Fin 23), C.IsIndepSet (S:Set (Fin 23))→S.card≤7
  · exact h1 m C ht h7
  · push_neg at h7
    obtain ⟨S,hI,hS⟩:=h7
    have h8:S.card=8:=by have h:=hα S hI;omega
    by_contra hNo
    have hcount (W:Finset (Fin 23)) (hW:W.card=8) (hIW:C.IsIndepSet (W:Set (Fin 23))):
        (((univ:Finset (Fin 23))\W).filter (fun u=>(W.filter (C.Adj u)).card=1)).card≤3:=by
      by_contra! h
      obtain ⟨U,hU,hUc⟩:=exists_subset_card_eq (show 4≤(((univ:Finset (Fin 23))\W).filter (fun u=>(W.filter (C.Adj u)).card=1)).card by omega)
      let e:Fin 4≃U:=Fintype.equivOfCardEq (by simp [hUc])
      let x:Fin 4↪Fin 23:=e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
      have hx (i:Fin 4):x i∉W:=(mem_sdiff.mp (mem_filter.mp (hU (e i).property)).1).2
      have hd (i:Fin 4):(W.filter (C.Adj (x i))).card=1:=(mem_filter.mp (hU (e i).property)).2
      have hh:=(packed_four_low m C ht hα W hW hIW x hx (fun i _=>hd i) (Or.inl (hd 3))).resolve_left hNo
      have h':=hd 3
      omega
    have hbad (W:Finset (Fin 23)) (hW:W.card=8) (hIW:C.IsIndepSet (W:Set (Fin 23)))
        (x:Fin 4↪Fin 23) (hx:∀ i,x i∉W) (hd:∀ i:Fin 4,i.val<3→(W.filter (C.Adj (x i))).card=1)
        (hd3:(W.filter (C.Adj (x 3))).card=2):badActual m C W x:=
      ((packed_four_low m C ht hα W hW hIW x hx hd (Or.inr hd3)).resolve_left hNo).2
    exact hNo (h2 m C ht hα ⟨S,h8,hI⟩ hcount hbad)
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H1_R1
