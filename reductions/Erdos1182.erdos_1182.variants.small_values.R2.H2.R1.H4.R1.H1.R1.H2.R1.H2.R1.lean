import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Retain all original rich low-attachment hypotheses. Mixed triples
and common-support triples give additional structural restrictions;
four chosen low/degree-three carriers must form a matching. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_tag_bound :
  let tag (p : Fin 3 → Bool) : Nat :=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)
  ∀ (p : Fin 3 → Bool), tag p < 8 := by
  intro tag
  have tag_bound (p : Fin 3 → Bool) : tag p < 8 := by
    have h : ∀ p : Fin 3→Bool, tag p < 8 := by decide
    exact h p
  exact @tag_bound

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_tag_bit :
  let tag (p : Fin 3 → Bool) : Nat :=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)
  ∀ (p : Fin 3 → Bool) (i : Fin 3), (tag p).testBit i.val=p i := by
  intro tag
  have tag_bit (p : Fin 3 → Bool) (i : Fin 3) : (tag p).testBit i.val=p i := by
    have h : ∀ (p : Fin 3→Bool) (i : Fin 3), (tag p).testBit i.val=p i := by decide
    exact h p i
  exact @tag_bit

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_edge_bit :
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  let tag (p : Fin 3 → Bool) : Nat :=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)
  let edge (C : SimpleGraph (Fin 23)) (x : Fin 3 ↪ Fin 23) : Nat :=
    tag ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 1) (x 2))]
  ∀ (C : SimpleGraph (Fin 23)) (x : Fin 3 ↪ Fin 23) (i j : Fin 3) (hne : i≠j), (edge C x).testBit (pairBit i.val j.val)=decide (C.Adj (x i) (x j)) := by
  intro pairBit tag edge
  have tag_bit : ∀ (p : Fin 3 → Bool) (i : Fin 3), (tag p).testBit i.val=p i := @packed_tag_bit
  have edge_bit (C : SimpleGraph (Fin 23)) (x : Fin 3 ↪ Fin 23) (i j : Fin 3) (hne : i≠j) :
      (edge C x).testBit (pairBit i.val j.val)=decide (C.Adj (x i) (x j)) := by
    classical
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact tag_bit _ 0
    · exact tag_bit _ 1
    · change (edge C x).testBit 0=decide (C.Adj (x 1) (x 0))
      rw [C.adj_comm (x 1) (x 0)]
      exact tag_bit _ 0
    · exact (hne rfl).elim
    · exact tag_bit _ 2
    · change (edge C x).testBit 1=decide (C.Adj (x 2) (x 0))
      rw [C.adj_comm (x 2) (x 0)]
      exact tag_bit _ 1
    · change (edge C x).testBit 2=decide (C.Adj (x 2) (x 1))
      rw [C.adj_comm (x 2) (x 1)]
      exact tag_bit _ 2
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
  let tag (p : Fin 3 → Bool) : Nat :=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)
  let code (C : SimpleGraph (Fin 23)) (x : Fin 3 ↪ Fin 23) (u : Fin 23) : Nat :=
    tag fun i=>decide (C.Adj (x i) u)
  let edge (C : SimpleGraph (Fin 23)) (x : Fin 3 ↪ Fin 23) : Nat :=
    tag ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 1) (x 2))]
  ∀ (k:Fin 4) (C : SimpleGraph (Fin 23)) (S : Finset (Fin 23))
    (hi : C.IsIndepSet (S : Set (Fin 23)))
    (x : Fin 3 ↪ Fin 23) (hx : ∀ i,x i∉S)
    (l : List (Fin 23)) (hl : l.length=9) (hn : l.Nodup) (hs : ∀ u∈l,u∈S)
    (m : List Nat) (hm : m=l.map (code C x))
    (f : List Nat) (hf : valid k m (edge C x) f=true), targetGraph k ⊑ Cᶜ := by
  intro targetMask targetGraph pairBit adjB valid tag code edge
  have tag_bit : ∀ (p : Fin 3 → Bool) (i : Fin 3), (tag p).testBit i.val=p i := @packed_tag_bit
  have edge_bit : ∀ (C : SimpleGraph (Fin 23)) (x : Fin 3 ↪ Fin 23) (i j : Fin 3) (hne : i≠j), (edge C x).testBit (pairBit i.val j.val)=decide (C.Adj (x i) (x j)) := @packed_edge_bit
  have valid_graph (k:Fin 4) (C : SimpleGraph (Fin 23)) (S : Finset (Fin 23))
      (hi : C.IsIndepSet (S : Set (Fin 23)))
      (x : Fin 3 ↪ Fin 23) (hx : ∀ i,x i∉S)
      (l : List (Fin 23)) (hl : l.length=9) (hn : l.Nodup) (hs : ∀ u∈l,u∈S)
      (m : List Nat) (hm : m=l.map (code C x))
      (f : List Nat) (hf : valid k m (edge C x) f=true) : targetGraph k ⊑ Cᶜ := by
    classical
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
    obtain ⟨⟨⟨hfl,hfn⟩,hfr⟩,hcheck⟩:=hf
    let g (i : Fin 12) := if h : i.val<9 then l[i.val]'(by omega)
      else x ⟨i.val-9,by omega⟩
    have gS (i : Fin 12) (h : i.val<9) : g i∈S := by
      simp only [g,dif_pos h]
      exact hs _ (List.getElem_mem _)
    have gNot (i : Fin 12) (h : ¬i.val<9) : g i∉S := by
      simp only [g,dif_neg h]
      exact hx _
    have gInj : Function.Injective g := by
      intro i j heq
      by_cases h1 : i.val<9 <;> by_cases h2 : j.val<9
      · simp only [g,dif_pos h1,dif_pos h2] at heq
        exact Fin.ext (hn.getElem_inj_iff.mp heq)
      · exact (gNot j h2 (heq ▸ gS i h1)).elim
      · exact (gNot i h1 (heq.symm ▸ gS j h2)).elim
      · simp only [g,dif_neg h1,dif_neg h2] at heq
        have he := congrArg Fin.val (x.injective heq)
        change i.val-9=j.val-9 at he
        apply Fin.ext; omega
    have lowHigh (i j : Fin 12) (hil : i.val<9) (hjl : ¬j.val<9)
        (ha : C.Adj (g i) (g j)) :
        (m[i.val]!).testBit (j.val-9)=true := by
      have hml : m.length=9 := by simp [hm,hl]
      rw [hm,getElem!_pos _ _ (by simp [hl]; omega),List.getElem_map]
      change (tag (fun k=>decide (C.Adj (x k) l[i.val]))).testBit (j.val-9)=true
      rw [tag_bit (fun k=>decide (C.Adj (x k) l[i.val])) ⟨j.val-9,by omega⟩]
      have hh : C.Adj (x ⟨j.val-9,by omega⟩) l[i.val] := by simpa [g,hil,hjl] using ha.symm
      exact decide_eq_true hh
    have sound (i j : Fin 12) (ha : C.Adj (g i) (g j)) :
        adjB m (edge C x) i.val j.val=true := by
      by_cases hil : i.val<9 <;> by_cases hjl : j.val<9
      · exact (hi (gS i hil) (gS j hjl) ha.ne ha).elim
      · simpa [adjB,hil,hjl] using lowHigh i j hil hjl ha
      · simpa [adjB,hil,hjl] using lowHigh j i hjl hil ha.symm
      · have hne : i.val≠j.val := fun h=>ha.ne (congrArg g (Fin.ext h))
        have hne' : (⟨i.val-9,by omega⟩ : Fin 3)≠⟨j.val-9,by omega⟩ :=
          fun h=>hne (by have he := congrArg Fin.val h; change i.val-9=j.val-9 at he; omega)
        have hh : C.Adj (x ⟨i.val-9,by omega⟩) (x ⟨j.val-9,by omega⟩) := by
          simpa [g,hil,hjl] using ha
        have he := edge_bit C x _ _ hne'
        change (edge C x).testBit (pairBit (i.val-9) (j.val-9)) =
          decide (C.Adj (x ⟨i.val-9,by omega⟩) (x ⟨j.val-9,by omega⟩)) at he
        simp [adjB,hil,hjl,hne,he,hh]
    let idx (i : Fin 12) : Fin 12 :=
      ⟨f[i.val]!,by apply hfr; rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _⟩
    have idxInj : Function.Injective idx := by
      intro i j h
      apply Fin.ext
      have hh := congrArg Fin.val h
      change f[i.val]! = f[j.val]! at hh
      rw [getElem!_pos _ _ (by omega),getElem!_pos _ _ (by omega)] at hh
      exact hfn.getElem_inj_iff.mp hh
    let F := g ∘ idx
    refine ⟨⟨⟨F,?_⟩,gInj.comp idxInj⟩⟩
    intro i j h
    apply (compl_adj C _ _).mpr
    refine ⟨fun he=>h.1 (idxInj (gInj he)),?_⟩
    intro ha
    have hs' := sound _ _ ha
    have hc := hcheck _ (List.mem_range.mpr i.isLt) _ (List.mem_range.mpr j.isLt)
    have hn' : i.val≠j.val := fun he=>h.1 (Fin.ext he)
    change adjB m (edge C x) f[i.val]! f[j.val]! = true at hs'
    have htb : (targetMask k).testBit (min i.val j.val*12+max i.val j.val) =false := by simpa using h.2
    rw [htb,hs'] at hc
    simp [hn'] at hc
  exact @valid_graph

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_gen3_complete :
  let cap3 (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide ((l.filter fun a=>a.testBit i).length≤3)
  let gen3 : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap3)
  ∀ (l : List Nat) (lo : Nat)
    (hs : l.Pairwise (·≤·)) (hr : ∀ a∈l,lo≤a ∧ a<8)
    (hw : cap3 l=true), l∈gen3 l.length lo := by
  intro cap3 gen3
  have gen3_complete (l : List Nat) (lo : Nat)
      (hs : l.Pairwise (·≤·)) (hr : ∀ a∈l,lo≤a ∧ a<8)
      (hw : cap3 l=true) : l∈gen3 l.length lo := by
    induction l generalizing lo with
    | nil => simp [gen3]
    | cons a l ih =>
      have ha := hr a (by simp)
      have hs' := List.pairwise_cons.mp hs
      have hw' : cap3 l=true := by
        unfold cap3 at hw ⊢
        apply List.all_eq_true.mpr
        intro i hi
        have h := List.all_eq_true.mp hw i hi
        simp only [decide_eq_true_eq] at h ⊢
        simp only [List.filter_cons] at h
        split at h <;> simp_all <;> omega
      have hL : l∈gen3 l.length a := ih a hs'.2
        (fun b hb=>⟨hs'.1 b hb,(hr b (by simp [hb])).2⟩) hw'
      simp only [List.length_cons,gen3,List.mem_flatMap,List.mem_filter, List.mem_map]
      exact ⟨a,⟨List.mem_range.mpr ha.2,decide_eq_true ha.1⟩,⟨l,hL,rfl⟩,hw⟩
  exact @gen3_complete

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0 :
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
  let cap3 (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide ((l.filter fun a=>a.testBit i).length≤3)
  let gen3 : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap3)
  let adm3 (l:List Nat):Bool :=
    decide (7∈l) && (List.range 3).all (fun i=>decide ((l.filter fun a=>a.testBit i).length=3))
  let badCommon (k:Fin 4) (l:List Nat):Prop :=
    k.val=1 ∧ (l=[0,0,0,0,0,0,7,7,7] ∨ l=[0,0,1,1,2,2,4,4,7])
  letI inst_badCommon (k:Fin 4) (l:List Nat):Decidable (badCommon k l):=by unfold badCommon;infer_instance
  ∃ f:List Nat→List Nat,
    (gen3 9 0).all (fun l=> !(adm3 l) || decide (badCommon 0 l) || valid 0 l 0 (f l))=true := by
  intro targetMask pairBit adjB valid cap3 gen3 adm3 badCommon
  letI inst_badCommon (k:Fin 4) (l:List Nat):Decidable (badCommon k l):=by unfold badCommon;infer_instance
  have checked0 : ∃ f:List Nat→List Nat,
      (gen3 9 0).all (fun l=> !(adm3 l) || decide (badCommon 0 l) || valid 0 l 0 (f l))=true := by
    let f : List Nat→List Nat := fun
      | [0, 0, 0, 0, 0, 0, 7, 7, 7] => [9, 6, 10, 7, 11, 8, 0, 1, 2, 3, 4, 5]
      | [0, 0, 0, 0, 0, 1, 6, 7, 7] => [5, 9, 7, 10, 8, 11, 6, 0, 1, 2, 3, 4]
      | [0, 0, 0, 0, 0, 2, 5, 7, 7] => [9, 6, 10, 7, 11, 8, 0, 4, 1, 2, 3, 5]
      | [0, 0, 0, 0, 0, 3, 4, 7, 7] => [9, 5, 10, 7, 11, 8, 0, 4, 1, 2, 6, 3]
      | [0, 0, 0, 0, 0, 3, 5, 6, 7] => [5, 9, 6, 10, 8, 11, 7, 0, 1, 2, 3, 4]
      | [0, 0, 0, 0, 1, 1, 6, 6, 7] => [4, 9, 5, 10, 8, 11, 6, 7, 0, 1, 2, 3]
      | [0, 0, 0, 0, 1, 2, 4, 7, 7] => [9, 4, 10, 7, 11, 8, 2, 3, 0, 1, 6, 5]
      | [0, 0, 0, 0, 1, 2, 5, 6, 7] => [4, 9, 6, 10, 8, 11, 5, 7, 0, 1, 2, 3]
      | [0, 0, 0, 0, 1, 3, 4, 6, 7] => [4, 9, 5, 10, 8, 11, 6, 7, 0, 1, 2, 3]
      | [0, 0, 0, 0, 2, 2, 5, 5, 7] => [9, 6, 11, 8, 2, 7, 3, 10, 4, 5, 0, 1]
      | [0, 0, 0, 0, 2, 3, 4, 5, 7] => [9, 5, 10, 7, 11, 8, 2, 3, 0, 1, 6, 4]
      | [0, 0, 0, 0, 3, 3, 4, 4, 7] => [9, 4, 10, 8, 2, 5, 3, 11, 6, 7, 0, 1]
      | [0, 0, 0, 1, 1, 2, 4, 6, 7] => [0, 3, 9, 7, 10, 8, 2, 11, 6, 1, 5, 4]
      | [0, 0, 0, 1, 2, 2, 4, 5, 7] => [9, 3, 11, 8, 1, 7, 2, 10, 4, 5, 0, 6]
      | [0, 0, 0, 1, 2, 3, 4, 4, 7] => [9, 3, 10, 8, 1, 5, 2, 11, 6, 7, 0, 4]
      | [0, 0, 1, 1, 2, 2, 4, 4, 7] => [0, 2, 9, 8, 10, 5, 1, 11, 6, 7, 4, 3]
      | _ => []
    exact ⟨f,by decide⟩
  exact @checked0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1 :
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
  let cap3 (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide ((l.filter fun a=>a.testBit i).length≤3)
  let gen3 : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap3)
  let adm3 (l:List Nat):Bool :=
    decide (7∈l) && (List.range 3).all (fun i=>decide ((l.filter fun a=>a.testBit i).length=3))
  let badCommon (k:Fin 4) (l:List Nat):Prop :=
    k.val=1 ∧ (l=[0,0,0,0,0,0,7,7,7] ∨ l=[0,0,1,1,2,2,4,4,7])
  letI inst_badCommon (k:Fin 4) (l:List Nat):Decidable (badCommon k l):=by unfold badCommon;infer_instance
  ∃ f:List Nat→List Nat,
    (gen3 9 0).all (fun l=> !(adm3 l) || decide (badCommon 1 l) || valid 1 l 0 (f l))=true := by
  intro targetMask pairBit adjB valid cap3 gen3 adm3 badCommon
  letI inst_badCommon (k:Fin 4) (l:List Nat):Decidable (badCommon k l):=by unfold badCommon;infer_instance
  have checked1 : ∃ f:List Nat→List Nat,
      (gen3 9 0).all (fun l=> !(adm3 l) || decide (badCommon 1 l) || valid 1 l 0 (f l))=true := by
    let f : List Nat→List Nat := fun
      | [0, 0, 0, 0, 0, 1, 6, 7, 7] => [5, 9, 7, 10, 8, 11, 6, 0, 1, 2, 3, 4]
      | [0, 0, 0, 0, 0, 2, 5, 7, 7] => [6, 9, 7, 11, 8, 10, 5, 0, 1, 2, 3, 4]
      | [0, 0, 0, 0, 0, 3, 4, 7, 7] => [5, 9, 7, 10, 8, 11, 6, 0, 1, 2, 3, 4]
      | [0, 0, 0, 0, 0, 3, 5, 6, 7] => [5, 9, 6, 10, 8, 11, 7, 0, 1, 2, 3, 4]
      | [0, 0, 0, 0, 1, 1, 6, 6, 7] => [4, 9, 8, 10, 5, 11, 6, 7, 0, 1, 2, 3]
      | [0, 0, 0, 0, 1, 2, 4, 7, 7] => [4, 9, 7, 10, 8, 11, 6, 5, 0, 1, 2, 3]
      | [0, 0, 0, 0, 1, 2, 5, 6, 7] => [4, 9, 6, 10, 8, 11, 7, 5, 0, 1, 2, 3]
      | [0, 0, 0, 0, 1, 3, 4, 6, 7] => [4, 9, 8, 10, 5, 11, 6, 7, 0, 1, 2, 3]
      | [0, 0, 0, 0, 2, 2, 5, 5, 7] => [6, 9, 8, 11, 7, 10, 4, 5, 0, 1, 2, 3]
      | [0, 0, 0, 0, 2, 3, 4, 5, 7] => [5, 9, 7, 10, 8, 11, 6, 4, 0, 1, 2, 3]
      | [0, 0, 0, 0, 3, 3, 4, 4, 7] => [4, 9, 8, 10, 5, 11, 6, 7, 0, 1, 2, 3]
      | [0, 0, 0, 1, 1, 2, 4, 6, 7] => [0, 3, 9, 7, 10, 8, 2, 11, 6, 4, 5, 1]
      | [0, 0, 0, 1, 2, 2, 4, 5, 7] => [0, 3, 9, 7, 10, 8, 2, 11, 6, 4, 5, 1]
      | [0, 0, 0, 1, 2, 3, 4, 4, 7] => [0, 3, 9, 8, 10, 7, 2, 11, 6, 4, 5, 1]
      | _ => []
    exact ⟨f,by decide⟩
  exact @checked1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_cover3 :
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
  let cap3 (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide ((l.filter fun a=>a.testBit i).length≤3)
  let gen3 : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap3)
  let adm3 (l:List Nat):Bool :=
    decide (7∈l) && (List.range 3).all (fun i=>decide ((l.filter fun a=>a.testBit i).length=3))
  let badCommon (k:Fin 4) (l:List Nat):Prop :=
    k.val=1 ∧ (l=[0,0,0,0,0,0,7,7,7] ∨ l=[0,0,1,1,2,2,4,4,7])
  letI inst_badCommon (k:Fin 4) (l:List Nat):Decidable (badCommon k l):=by unfold badCommon;infer_instance
  ∀ (k:Fin 4) (hk:k.val<2) (l:List Nat) (hl:l∈gen3 9 0) (ha:adm3 l=true), (∃ f,valid k l 0 f=true)∨badCommon k l := by
  intro targetMask pairBit adjB valid cap3 gen3 adm3 badCommon
  letI inst_badCommon (k:Fin 4) (l:List Nat):Decidable (badCommon k l):=by unfold badCommon;infer_instance
  have checked0 : ∃ f:List Nat→List Nat,
      (gen3 9 0).all (fun l=> !(adm3 l) || decide (badCommon 0 l) || valid 0 l 0 (f l))=true := @packed_checked0
  have checked1 : ∃ f:List Nat→List Nat,
      (gen3 9 0).all (fun l=> !(adm3 l) || decide (badCommon 1 l) || valid 1 l 0 (f l))=true := @packed_checked1
  have cover3 (k:Fin 4) (hk:k.val<2) (l:List Nat) (hl:l∈gen3 9 0) (ha:adm3 l=true):
      (∃ f,valid k l 0 f=true)∨badCommon k l := by
    have h:∃ f:List Nat→List Nat,
      (gen3 9 0).all (fun l=> !(adm3 l) || decide (badCommon k l) || valid k l 0 (f l))=true := by
      fin_cases k
      · exact checked0
      · exact checked1
      · exact ((by decide : ¬ (2 : Fin 4).val<2) hk).elim
      · exact ((by decide : ¬ (3 : Fin 4).val<2) hk).elim
    obtain ⟨f,hf⟩:=h
    have hh:=List.all_eq_true.mp hf l hl
    by_cases hb:badCommon k l
    · exact Or.inr hb
    · exact Or.inl ⟨f l,by simpa [ha,hb] using hh⟩
  exact @cover3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_same_tag :
  ∀ (a:Fin 8) (i:Fin 3), (a.val=0∨a.val=7)→a.val.testBit i.val=a.val.testBit 0 := by
  have same_tag : ∀ (a:Fin 8) (i:Fin 3), (a.val=0∨a.val=7)→a.val.testBit i.val=a.val.testBit 0:=by decide
  exact @same_tag

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_petal_tag :
  ∀ (a:Fin 8) (i j:Fin 3), i≠j→(a.val=0∨a.val=1∨a.val=2∨a.val=4∨a.val=7)→a.val.testBit i.val=true→a.val.testBit j.val=true→a.val=7 := by
  have petal_tag : ∀ (a:Fin 8) (i j:Fin 3), i≠j→(a.val=0∨a.val=1∨a.val=2∨a.val=4∨a.val=7)→a.val.testBit i.val=true→a.val.testBit j.val=true→a.val=7:=by decide
  exact @petal_tag

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_tag_all :
  let tag (p : Fin 3 → Bool) : Nat :=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)
  ∀ p:Fin 3→Bool, (∀ i,p i=true)→tag p=7 := by
  intro tag
  have tag_all : ∀ p:Fin 3→Bool, (∀ i,p i=true)→tag p=7:=by decide
  exact @tag_all

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_common_three :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  ∀ (k:Fin 4) (hk:k.val<2) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
    (x:Fin 3↪Fin 23) (hx:∀ i,x i∉S) (hd:∀ i,(S.filter (C.Adj (x i))).card=3)
    (u:Fin 23) (hu:u∈S) (hcu:∀ i,C.Adj (x i) u), targetGraph k ⊑ Cᶜ ∨
      (k.val=1 ∧ ((∀ i:Fin 3,S.filter (C.Adj (x i))=S.filter (C.Adj (x 0))) ∨
        (∀ i j:Fin 3,i≠j→∀ v∈S,C.Adj (x i) v→C.Adj (x j) v→v=u))) := by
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
  let tag (p : Fin 3 → Bool) : Nat :=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)
  let code (C : SimpleGraph (Fin 23)) (x : Fin 3 ↪ Fin 23) (u : Fin 23) : Nat :=
    tag fun i=>decide (C.Adj (x i) u)
  let edge (C : SimpleGraph (Fin 23)) (x : Fin 3 ↪ Fin 23) : Nat :=
    tag ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 1) (x 2))]
  let cap3 (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide ((l.filter fun a=>a.testBit i).length≤3)
  let gen3 : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap3)
  let adm3 (l:List Nat):Bool :=
    decide (7∈l) && (List.range 3).all (fun i=>decide ((l.filter fun a=>a.testBit i).length=3))
  let badCommon (k:Fin 4) (l:List Nat):Prop :=
    k.val=1 ∧ (l=[0,0,0,0,0,0,7,7,7] ∨ l=[0,0,1,1,2,2,4,4,7])
  letI inst_badCommon (k:Fin 4) (l:List Nat):Decidable (badCommon k l):=by unfold badCommon;infer_instance
  have tag_bound : ∀ (p : Fin 3 → Bool), tag p < 8 := @packed_tag_bound
  have tag_bit : ∀ (p : Fin 3 → Bool) (i : Fin 3), (tag p).testBit i.val=p i := @packed_tag_bit
  have valid_graph : ∀ (k:Fin 4) (C : SimpleGraph (Fin 23)) (S : Finset (Fin 23))
      (hi : C.IsIndepSet (S : Set (Fin 23)))
      (x : Fin 3 ↪ Fin 23) (hx : ∀ i,x i∉S)
      (l : List (Fin 23)) (hl : l.length=9) (hn : l.Nodup) (hs : ∀ u∈l,u∈S)
      (m : List Nat) (hm : m=l.map (code C x))
      (f : List Nat) (hf : valid k m (edge C x) f=true), targetGraph k ⊑ Cᶜ := @packed_valid_graph
  have gen3_complete : ∀ (l : List Nat) (lo : Nat)
      (hs : l.Pairwise (·≤·)) (hr : ∀ a∈l,lo≤a ∧ a<8)
      (hw : cap3 l=true), l∈gen3 l.length lo := @packed_gen3_complete
  have cover3 : ∀ (k:Fin 4) (hk:k.val<2) (l:List Nat) (hl:l∈gen3 9 0) (ha:adm3 l=true), (∃ f,valid k l 0 f=true)∨badCommon k l := @packed_cover3
  have same_tag : ∀ (a:Fin 8) (i:Fin 3), (a.val=0∨a.val=7)→a.val.testBit i.val=a.val.testBit 0 := @packed_same_tag
  have petal_tag : ∀ (a:Fin 8) (i j:Fin 3), i≠j→(a.val=0∨a.val=1∨a.val=2∨a.val=4∨a.val=7)→a.val.testBit i.val=true→a.val.testBit j.val=true→a.val=7 := @packed_petal_tag
  have tag_all : ∀ p:Fin 3→Bool, (∀ i,p i=true)→tag p=7 := @packed_tag_all
  have common_three (k:Fin 4) (hk:k.val<2) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (x:Fin 3↪Fin 23) (hx:∀ i,x i∉S) (hd:∀ i,(S.filter (C.Adj (x i))).card=3)
      (u:Fin 23) (hu:u∈S) (hcu:∀ i,C.Adj (x i) u):
      targetGraph k ⊑ Cᶜ ∨
        (k.val=1 ∧ ((∀ i:Fin 3,S.filter (C.Adj (x i))=S.filter (C.Adj (x 0))) ∨
          (∀ i j:Fin 3,i≠j→∀ v∈S,C.Adj (x i) v→C.Adj (x j) v→v=u))) := by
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
    have hw (j:Fin 3):(m.filter fun a=>a.testBit j.val).length=3:=by
      rw [show m=l.map (code C x) from rfl,List.filter_map,List.length_map]
      have he:(fun a=>(code C x a).testBit j.val)=(fun a=>decide (C.Adj (x j) a)):=by
        funext a;exact tag_bit (fun i=>decide (C.Adj (x i) a)) j
      change (l.filter (fun a=>(code C x a).testBit j.val)).length=3
      rw [he,(hp.filter _).length_eq,OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1.list_card]
      exact hd j
    have hcap:cap3 m=true:=by
      unfold cap3
      apply List.all_eq_true.mpr
      intro i hi'
      exact decide_eq_true (le_of_eq (hw ⟨i,List.mem_range.mp hi'⟩))
    have hgen:=gen3_complete m 0 hms hmr hcap
    rw [hml] at hgen
    have hcode (v:Fin 23) (hv:∀ i,C.Adj (x i) v):code C x v=7:=
      tag_all _ (fun i=>decide_eq_true (hv i))
    have hu7:7∈m:=List.mem_map.mpr ⟨u,(hs u).mpr hu,hcode u hcu⟩
    have hadm:adm3 m=true:=by
      unfold adm3
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨hu7,List.all_eq_true.mpr ?_⟩
      intro i hi'
      exact decide_eq_true (hw ⟨i,List.mem_range.mp hi'⟩)
    have hnAdj (i j:Fin 3) (hne:i≠j):¬C.Adj (x i) (x j):=
      (C.isIndepSet_neighborSet_of_triangleFree ht u) (hcu i).symm (hcu j).symm (x.injective.ne hne)
    have he:edge C x=0:=by
      unfold edge tag
      simp [hnAdj 0 1 (by decide),hnAdj 0 2 (by decide),hnAdj 1 2 (by decide)]
    rcases cover3 k hk m hgen hadm with ⟨f,hf⟩|hb
    · exact Or.inl (valid_graph k C S hi x hx l hl hn (fun v hv=>(hs v).mp hv) m rfl f (he.symm ▸ hf))
    · right
      refine ⟨hb.1,?_⟩
      rcases hb.2 with hsame|hpetal
      · left
        intro i
        ext v
        simp only [mem_filter]
        by_cases hv:v∈S
        · simp only [hv,true_and]
          have hmem:code C x v∈m:=List.mem_map.mpr ⟨v,(hs v).mpr hv,rfl⟩
          rw [hsame] at hmem
          have hc:code C x v=0∨code C x v=7:=by simpa using hmem
          have heq:=same_tag ⟨code C x v,tag_bound (fun j=>decide (C.Adj (x j) v))⟩ i hc
          change (code C x v).testBit i.val=(code C x v).testBit 0 at heq
          have hbi:(code C x v).testBit i.val=decide (C.Adj (x i) v):=tag_bit (fun j=>decide (C.Adj (x j) v)) i
          have hb0:(code C x v).testBit 0=decide (C.Adj (x 0) v):=tag_bit (fun j=>decide (C.Adj (x j) v)) 0
          rw [hbi,hb0] at heq
          exact decide_eq_decide.mp heq
        · simp [hv]
      · right
        have hlen:((l.filter fun v=>code C x v==7).length)=1:=by
          have h:(m.filter fun a=>a==7).length=1:=by rw [hpetal];decide
          rw [show m=l.map (code C x) from rfl,List.filter_map,List.length_map] at h
          exact h
        obtain ⟨w,hw'⟩:=List.length_eq_one_iff.mp hlen
        intro i j hij v hv hvi hvj
        have hvmem:code C x v∈m:=List.mem_map.mpr ⟨v,(hs v).mpr hv,rfl⟩
        rw [hpetal] at hvmem
        have hvshape:code C x v=0∨code C x v=1∨code C x v=2∨code C x v=4∨code C x v=7:=by simpa using hvmem
        have hvi':(code C x v).testBit i.val=true:=(tag_bit (fun j=>decide (C.Adj (x j) v)) i).trans (decide_eq_true hvi)
        have hvj':(code C x v).testBit j.val=true:=(tag_bit (fun j=>decide (C.Adj (x j) v)) j).trans (decide_eq_true hvj)
        have hv7:=petal_tag ⟨code C x v,tag_bound (fun j=>decide (C.Adj (x j) v))⟩ i j hij hvshape hvi' hvj'
        have hV:v∈l.filter (fun v=>code C x v==7):=List.mem_filter.mpr ⟨(hs v).mpr hv,beq_iff_eq.mpr hv7⟩
        have hU:u∈l.filter (fun v=>code C x v==7):=List.mem_filter.mpr ⟨(hs u).mpr hu,beq_iff_eq.mpr (hcode u hcu)⟩
        rw [hw'] at hV hU
        exact (List.mem_singleton.mp hV).trans (List.mem_singleton.mp hU).symm
  exact @common_three

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_hall_exchange :
  ∀ (C : SimpleGraph (Fin 23))
    (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤9)
    (S : Finset (Fin 23)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 23)))
    (U R : Finset (Fin 23)) (hU : C.IsIndepSet (U : Set (Fin 23)))
    (hUS : Disjoint U S) (hR : R⊆S)
    (hN : ∀ u∈U,∀ s∈S,C.Adj u s → s∈R), U.card≤R.card := by
  have hall_exchange (C : SimpleGraph (Fin 23))
      (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤9)
      (S : Finset (Fin 23)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 23)))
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
theorem packed_bound_zero :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let thirds (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)):Finset (Fin 23):=
    (univ\S).filter (fun u=>(S.filter (C.Adj u)).card=3)
  let near (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (u:Fin 23):Finset (Fin 23):=
    (thirds C S).filter (C.Adj u)
  ∀ (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
    (u:Fin 23) (hu:u∈S) (hNo:¬targetGraph 0 ⊑ Cᶜ), (near C S u).card≤2 := by
  intro targetMask targetGraph thirds near
  have common_three : ∀ (k:Fin 4) (hk:k.val<2) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (x:Fin 3↪Fin 23) (hx:∀ i,x i∉S) (hd:∀ i,(S.filter (C.Adj (x i))).card=3)
      (u:Fin 23) (hu:u∈S) (hcu:∀ i,C.Adj (x i) u), targetGraph k ⊑ Cᶜ ∨
        (k.val=1 ∧ ((∀ i:Fin 3,S.filter (C.Adj (x i))=S.filter (C.Adj (x 0))) ∨
          (∀ i j:Fin 3,i≠j→∀ v∈S,C.Adj (x i) v→C.Adj (x j) v→v=u))) := @packed_common_three
  have bound_zero (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (u:Fin 23) (hu:u∈S) (hNo:¬targetGraph 0 ⊑ Cᶜ): (near C S u).card≤2:=by
    classical
    by_contra! hn
    obtain ⟨U,hU,hUc⟩:=exists_subset_card_eq (show 3≤(near C S u).card by omega)
    let e:Fin 3≃U:=Fintype.equivOfCardEq (by simp [hUc])
    let x:Fin 3↪Fin 23:=e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    have hx (i:Fin 3):x i∈near C S u:=hU (e i).property
    have hxo (i:Fin 3):x i∉S:=(mem_sdiff.mp (mem_filter.mp (mem_filter.mp (hx i)).1).1).2
    have hd (i:Fin 3):(S.filter (C.Adj (x i))).card=3:=(mem_filter.mp (mem_filter.mp (hx i)).1).2
    have hc (i:Fin 3):C.Adj (x i) u:=(mem_filter.mp (hx i)).2.symm
    have hb:= (common_three 0 (by decide) C ht S hS hi x hxo hd u hu hc).resolve_left hNo
    exact (by decide : ¬ (0:Fin 4).val=1) hb.1
  exact @bound_zero

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_triple_shape_of_cover :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let thirds (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)):Finset (Fin 23):=
    (univ\S).filter (fun u=>(S.filter (C.Adj u)).card=3)
  let near (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (u:Fin 23):Finset (Fin 23):=
    (thirds C S).filter (C.Adj u)
  ∀ (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
    (u:Fin 23) (hu:u∈S) (hNo:¬targetGraph 1 ⊑ Cᶜ)
    (a b c:Fin 23) (ha:a∈near C S u) (hb:b∈near C S u) (hc:c∈near C S u)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c), (S.filter (C.Adj a)=S.filter (C.Adj b) ∧ S.filter (C.Adj a)=S.filter (C.Adj c)) ∨
      (∀ v∈S.filter (C.Adj a),v∈S.filter (C.Adj b)→v=u) := by
  intro targetMask targetGraph thirds near
  have common_three : ∀ (k:Fin 4) (hk:k.val<2) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (x:Fin 3↪Fin 23) (hx:∀ i,x i∉S) (hd:∀ i,(S.filter (C.Adj (x i))).card=3)
      (u:Fin 23) (hu:u∈S) (hcu:∀ i,C.Adj (x i) u), targetGraph k ⊑ Cᶜ ∨
        (k.val=1 ∧ ((∀ i:Fin 3,S.filter (C.Adj (x i))=S.filter (C.Adj (x 0))) ∨
          (∀ i j:Fin 3,i≠j→∀ v∈S,C.Adj (x i) v→C.Adj (x j) v→v=u))) := @packed_common_three
  have triple_shape_of_cover (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (u:Fin 23) (hu:u∈S) (hNo:¬targetGraph 1 ⊑ Cᶜ)
      (a b c:Fin 23) (ha:a∈near C S u) (hb:b∈near C S u) (hc:c∈near C S u)
      (hab:a≠b) (hac:a≠c) (hbc:b≠c):
        (S.filter (C.Adj a)=S.filter (C.Adj b) ∧ S.filter (C.Adj a)=S.filter (C.Adj c)) ∨
        (∀ v∈S.filter (C.Adj a),v∈S.filter (C.Adj b)→v=u) := by
    classical
    let x:Fin 3↪Fin 23:=⟨![a,b,c],by
      intro i j he
      fin_cases i <;> fin_cases j <;> simp at he ⊢ <;>
        first | exact (hab he).elim | exact (hab he.symm).elim | exact (hac he).elim | exact (hac he.symm).elim | exact (hbc he).elim | exact (hbc he.symm).elim⟩
    have hx (i:Fin 3):x i∈near C S u:=by fin_cases i <;> assumption
    have hxo (i:Fin 3):x i∉S:=(mem_sdiff.mp (mem_filter.mp (mem_filter.mp (hx i)).1).1).2
    have hd (i:Fin 3):(S.filter (C.Adj (x i))).card=3:=(mem_filter.mp (mem_filter.mp (hx i)).1).2
    have hcu (i:Fin 3):C.Adj (x i) u:=(mem_filter.mp (hx i)).2.symm
    have h:=(common_three 1 (by decide) C ht S hS hi x hxo hd u hu hcu).resolve_left hNo
    rcases h.2 with hEq|hPetal
    · exact Or.inl ⟨(hEq 1).symm,(hEq 2).symm⟩
    · exact Or.inr (fun v hv hv'=>hPetal 0 1 (by decide) v (mem_filter.mp hv).1 (mem_filter.mp hv).2 (mem_filter.mp hv').2)
  exact @triple_shape_of_cover

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_bound_one :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let thirds (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)):Finset (Fin 23):=
    (univ\S).filter (fun u=>(S.filter (C.Adj u)).card=3)
  let near (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (u:Fin 23):Finset (Fin 23):=
    (thirds C S).filter (C.Adj u)
  ∀ (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤9)
    (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
    (u:Fin 23) (hu:u∈S) (hNo:¬targetGraph 1 ⊑ Cᶜ), (near C S u).card≤4 := by
  intro targetMask targetGraph thirds near
  have hall_exchange : ∀ (C : SimpleGraph (Fin 23))
      (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤9)
      (S : Finset (Fin 23)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 23)))
      (U R : Finset (Fin 23)) (hU : C.IsIndepSet (U : Set (Fin 23)))
      (hUS : Disjoint U S) (hR : R⊆S)
      (hN : ∀ u∈U,∀ s∈S,C.Adj u s → s∈R), U.card≤R.card := @packed_hall_exchange
  have triple_shape_of_cover : ∀ (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (u:Fin 23) (hu:u∈S) (hNo:¬targetGraph 1 ⊑ Cᶜ)
      (a b c:Fin 23) (ha:a∈near C S u) (hb:b∈near C S u) (hc:c∈near C S u)
      (hab:a≠b) (hac:a≠c) (hbc:b≠c), (S.filter (C.Adj a)=S.filter (C.Adj b) ∧ S.filter (C.Adj a)=S.filter (C.Adj c)) ∨
        (∀ v∈S.filter (C.Adj a),v∈S.filter (C.Adj b)→v=u) := @packed_triple_shape_of_cover
  have bound_one (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤9)
      (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (u:Fin 23) (hu:u∈S) (hNo:¬targetGraph 1 ⊑ Cᶜ): (near C S u).card≤4:=by
    classical
    by_contra! hn
    obtain ⟨U,hU,hUc⟩:=exists_subset_card_eq (show 5≤(near C S u).card by omega)
    let e:Fin 5≃U:=Fintype.equivOfCardEq (by simp [hUc])
    let x:Fin 5↪Fin 23:=e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    let A (i:Fin 5):Finset (Fin 23):=S.filter (C.Adj (x i))
    have hx (i:Fin 5):x i∈near C S u:=hU (e i).property
    have hxo (i:Fin 5):x i∉S:=(mem_sdiff.mp (mem_filter.mp (mem_filter.mp (hx i)).1).1).2
    have hd (i:Fin 5):(A i).card=3:=(mem_filter.mp (mem_filter.mp (hx i)).1).2
    have hcu (i:Fin 5):C.Adj (x i) u:=(mem_filter.mp (hx i)).2.symm
    have hAu (i:Fin 5):u∈A i:=mem_filter.mpr ⟨hu,hcu i⟩
    have hAS (i:Fin 5):A i⊆S:=filter_subset _ _
    have shape (i j k:Fin 5) (hij:i≠j) (hik:i≠k) (hjk:j≠k):
        (A i=A j ∧ A i=A k)∨(∀ v∈A i,v∈A j→v=u):=
      triple_shape_of_cover C ht S hS hi u hu hNo (x i) (x j) (x k) (hx i) (hx j) (hx k)
        (x.injective.ne hij) (x.injective.ne hik) (x.injective.ne hjk)
    by_cases hA:Function.Injective A
    · let B (i:Fin 5):Finset (Fin 23):=(A i).erase u
      have hB (i:Fin 5):(B i).card=2:=by rw [show B i=(A i).erase u by rfl,card_erase_of_mem (hAu i),hd]
      have hpair:((univ:Finset (Fin 5)):Set (Fin 5)).PairwiseDisjoint B:=by
        intro i _ j _ hij
        apply Finset.disjoint_left.mpr
        intro v hvi hvj
        have third_all : ∀ i j:Fin 5,∃ k:Fin 5,i≠k ∧ j≠k := by decide
        have third := third_all i j
        obtain ⟨k,hik,hjk⟩:=third
        have hsh:=shape i j k hij hik hjk
        rcases hsh with hEq|hPetal
        · exact hij (hA hEq.1)
        · exact (mem_erase.mp hvi).1 (hPetal v (mem_erase.mp hvi).2 (mem_erase.mp hvj).2)
      have hsub:(univ:Finset (Fin 5)).biUnion B⊆S.erase u:=by
        intro v hv
        obtain ⟨i,_,hvi⟩:=mem_biUnion.mp hv
        exact mem_erase.mpr ⟨(mem_erase.mp hvi).1,hAS i (mem_erase.mp hvi).2⟩
      have hcard:((univ:Finset (Fin 5)).biUnion B).card=10:=by rw [card_biUnion hpair];simp [hB]
      have hh:=card_le_card hsub
      rw [hcard,card_erase_of_mem hu,hS] at hh
      omega
    · have hdup : ∃ i j:Fin 5,A i=A j ∧ i≠j := by
        by_contra hn
        apply hA
        intro i j he
        by_contra hne
        exact hn ⟨i,j,he,hne⟩
      obtain ⟨i,j,hEq,hij⟩:=hdup
      have allEq (k:Fin 5):A k=A i:=by
        by_cases hki:k=i
        · subst k;rfl
        by_cases hkj:k=j
        · subst k;exact hEq.symm
        rcases shape i j k hij (Ne.symm hki) (Ne.symm hkj) with h|h
        · exact h.2.symm
        · have hsub:A i⊆{u}:=by
            intro v hv
            exact mem_singleton.mpr (h v hv (hEq ▸ hv))
          have hh:=card_le_card hsub
          rw [hd,card_singleton] at hh
          omega
      have hUI:C.IsIndepSet (U:Set (Fin 23)):=by
        intro a ha b hb hab had
        let ia:=e.symm ⟨a,ha⟩
        let ib:=e.symm ⟨b,hb⟩
        have ha':x ia=a:=by simp [x,ia]
        have hb':x ib=b:=by simp [x,ib]
        rw [←ha',←hb'] at had
        exact (C.isIndepSet_neighborSet_of_triangleFree ht u) (hcu ia).symm (hcu ib).symm had.ne had
      have hUS:Disjoint U S:=by
        apply Finset.disjoint_left.mpr
        intro a ha
        let ia:=e.symm ⟨a,ha⟩
        have ha':x ia=a:=by simp [x,ia]
        exact ha' ▸ hxo ia
      have hN:∀ a∈U,∀ s∈S,C.Adj a s→s∈A i:=by
        intro a ha s hs had
        let ia:=e.symm ⟨a,ha⟩
        have ha':x ia=a:=by simp [x,ia]
        rw [←allEq ia]
        exact mem_filter.mpr ⟨hs,ha'.symm ▸ had⟩
      have hh:=hall_exchange C hα S hS hi U (A i) hUI hUS (hAS i) hN
      rw [hUc,hd] at hh
      omega
  exact @bound_one

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_count_thirds :
  let thirds (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)):Finset (Fin 23):=
    (univ\S).filter (fun u=>(S.filter (C.Adj u)).card=3)
  let near (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (u:Fin 23):Finset (Fin 23):=
    (thirds C S).filter (C.Adj u)
  ∀ (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (hS:S.card=9) (B:Nat)
    (h:∀ u∈S,(near C S u).card≤B), 3*(thirds C S).card≤9*B := by
  intro thirds near
  have count_thirds (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (hS:S.card=9) (B:Nat)
      (h:∀ u∈S,(near C S u).card≤B):3*(thirds C S).card≤9*B:=by
    classical
    have hsum : (∑ u∈S,(near C S u).card)=∑ v∈thirds C S,(S.filter (C.Adj v)).card:=by
      simp only [near,card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro u hu
      rw [C.adj_comm]
    have hright : (∑ v∈thirds C S,(S.filter (C.Adj v)).card)=3*(thirds C S).card:=by
      rw [show (∑ v∈thirds C S,(S.filter (C.Adj v)).card)=∑ _v∈thirds C S,3 from
        sum_congr rfl (fun v hv=>(mem_filter.mp hv).2)]
      simp [Nat.mul_comm]
    have hleft : (∑ u∈S,(near C S u).card)≤∑ _u∈S,B:=sum_le_sum h
    rw [hsum,hright] at hleft
    simpa [hS] using hleft
  exact @count_thirds

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_mixed_obstruction :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let obstruction (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 3↪Fin 23):Prop :=
    (C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 1) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 2) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
    (C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 1) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
    (C.Adj (x 1) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 0) v ∧ C.Adj (x 2) v))
  ∀ (m:Fin 4) (hm:m.val<2) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
    (x:Fin 3↪Fin 23) (hx:∀ i,x i∉S) (h0:(S.filter (C.Adj (x 0))).card≤2)
    (h1:(S.filter (C.Adj (x 1))).card≤2) (h2:(S.filter (C.Adj (x 2))).card=3)
    (hNo:¬targetGraph m ⊑ Cᶜ), obstruction C S x := by
  intro targetMask targetGraph obstruction
  have mixed_obstruction (m:Fin 4) (hm:m.val<2) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (x:Fin 3↪Fin 23) (hx:∀ i,x i∉S) (h0:(S.filter (C.Adj (x 0))).card≤2)
      (h1:(S.filter (C.Adj (x 1))).card≤2) (h2:(S.filter (C.Adj (x 2))).card=3)
      (hNo:¬targetGraph m ⊑ Cᶜ):obstruction C S x:=by
    exact ((OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1.mixed false m hm C ht S hS hi x hx h0 h1 h2 (by simp)).resolve_left hNo).2
  exact @mixed_obstruction

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_obstruction_count :
  let obstruction (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 3↪Fin 23):Prop :=
    (C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 1) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 2) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
    (C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 1) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
    (C.Adj (x 1) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 0) v ∧ C.Adj (x 2) v))
  ∀ (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 3↪Fin 23)
    (h:obstruction C S x), (if C.Adj (x 0) (x 1) then (1:Nat) else 0)+(if C.Adj (x 0) (x 2) then 1 else 0)+(if C.Adj (x 1) (x 2) then 1 else 0)=1 := by
  intro obstruction
  have obstruction_count (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 3↪Fin 23)
      (h:obstruction C S x): (if C.Adj (x 0) (x 1) then (1:Nat) else 0)+(if C.Adj (x 0) (x 2) then 1 else 0)+(if C.Adj (x 1) (x 2) then 1 else 0)=1 := by
    rcases h with ⟨ha,hb,hc,_,_⟩|⟨ha,hb,hc,_,_⟩|⟨ha,hb,hc,_,_⟩ <;> simp [ha,hb,hc]
  exact @obstruction_count

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_matching_four :
  ∀ (a b c d e f:Bool),
    (if a then (1:Nat) else 0)+(if b then 1 else 0)+(if d then 1 else 0)=1 →
    (if a then (1:Nat) else 0)+(if c then 1 else 0)+(if e then 1 else 0)=1 →
    (if b then (1:Nat) else 0)+(if c then 1 else 0)+(if f then 1 else 0)=1 →
    (if d then (1:Nat) else 0)+(if e then 1 else 0)+(if f then 1 else 0)=1 →
    ((if a then (1:Nat) else 0)+(if b then 1 else 0)+(if c then 1 else 0)=1) ∧
    ((if a then (1:Nat) else 0)+(if d then 1 else 0)+(if e then 1 else 0)=1) ∧
    ((if b then (1:Nat) else 0)+(if d then 1 else 0)+(if f then 1 else 0)=1) ∧
    ((if c then (1:Nat) else 0)+(if e then 1 else 0)+(if f then 1 else 0)=1) := by
  have matching_four : ∀ (a b c d e f:Bool),
      (if a then (1:Nat) else 0)+(if b then 1 else 0)+(if d then 1 else 0)=1 →
      (if a then (1:Nat) else 0)+(if c then 1 else 0)+(if e then 1 else 0)=1 →
      (if b then (1:Nat) else 0)+(if c then 1 else 0)+(if f then 1 else 0)=1 →
      (if d then (1:Nat) else 0)+(if e then 1 else 0)+(if f then 1 else 0)=1 →
      ((if a then (1:Nat) else 0)+(if b then 1 else 0)+(if c then 1 else 0)=1) ∧
      ((if a then (1:Nat) else 0)+(if d then 1 else 0)+(if e then 1 else 0)=1) ∧
      ((if b then (1:Nat) else 0)+(if d then 1 else 0)+(if f then 1 else 0)=1) ∧
      ((if c then (1:Nat) else 0)+(if e then 1 else 0)+(if f then 1 else 0)=1) := by decide
  exact @matching_four

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_four_structure :
  let obstruction (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 3↪Fin 23):Prop :=
    (C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 1) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 2) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
    (C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 1) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
    (C.Adj (x 1) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 0) v ∧ C.Adj (x 2) v))
  ∀ (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 4↪Fin 23)
    (hx:∀ i,x i∉S) (hl:∀ i:Fin 4,i.val<3→(S.filter (C.Adj (x i))).card≤2)
    (hd:(S.filter (C.Adj (x 3))).card≤3)
    (htr:∀ y:Fin 3↪Fin 23,(∀ i,y i∉S)→
      (S.filter (C.Adj (y 0))).card≤2→(S.filter (C.Adj (y 1))).card≤2→
      (S.filter (C.Adj (y 2))).card≤3 → obstruction C S y), ∀ i:Fin 4,((univ:Finset (Fin 4)).filter (fun j=>C.Adj (x i) (x j))).card=1 := by
  intro obstruction
  have obstruction_count : ∀ (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 3↪Fin 23)
      (h:obstruction C S x), (if C.Adj (x 0) (x 1) then (1:Nat) else 0)+(if C.Adj (x 0) (x 2) then 1 else 0)+(if C.Adj (x 1) (x 2) then 1 else 0)=1 := @packed_obstruction_count
  have matching_four : ∀ (a b c d e f:Bool),
      (if a then (1:Nat) else 0)+(if b then 1 else 0)+(if d then 1 else 0)=1 →
      (if a then (1:Nat) else 0)+(if c then 1 else 0)+(if e then 1 else 0)=1 →
      (if b then (1:Nat) else 0)+(if c then 1 else 0)+(if f then 1 else 0)=1 →
      (if d then (1:Nat) else 0)+(if e then 1 else 0)+(if f then 1 else 0)=1 →
      ((if a then (1:Nat) else 0)+(if b then 1 else 0)+(if c then 1 else 0)=1) ∧
      ((if a then (1:Nat) else 0)+(if d then 1 else 0)+(if e then 1 else 0)=1) ∧
      ((if b then (1:Nat) else 0)+(if d then 1 else 0)+(if f then 1 else 0)=1) ∧
      ((if c then (1:Nat) else 0)+(if e then 1 else 0)+(if f then 1 else 0)=1) := @packed_matching_four
  have four_structure (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 4↪Fin 23)
      (hx:∀ i,x i∉S) (hl:∀ i:Fin 4,i.val<3→(S.filter (C.Adj (x i))).card≤2)
      (hd:(S.filter (C.Adj (x 3))).card≤3)
      (htr:∀ y:Fin 3↪Fin 23,(∀ i,y i∉S)→
        (S.filter (C.Adj (y 0))).card≤2→(S.filter (C.Adj (y 1))).card≤2→
        (S.filter (C.Adj (y 2))).card≤3 → obstruction C S y):
        ∀ i:Fin 4,((univ:Finset (Fin 4)).filter (fun j=>C.Adj (x i) (x j))).card=1 := by
    classical
    let make (i j k:Fin 4) (hij:i<j) (hjk:j<k):Fin 3↪Fin 23:=
      ⟨![x i,x j,x k],by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega⟩
    let d (i j:Fin 4):Bool:=decide (C.Adj (x i) (x j))
    have triple (i j k:Fin 4) (hij:i<j) (hjk:j<k):
        (if d i j then (1:Nat) else 0)+(if d i k then 1 else 0)+(if d j k then 1 else 0)=1:=by
      let y:=make i j k hij hjk
      have hy (a:Fin 3):y a∉S:=by fin_cases a;exact hx i;exact hx j;exact hx k
      have hi3:i.val<3:=by omega
      have hj3:j.val<3:=by omega
      have hk3:(S.filter (C.Adj (x k))).card≤3:=by
        by_cases h:k.val<3
        · exact le_trans (hl k h) (by decide)
        · have he:k=3:=Fin.ext (by omega);subst k;exact hd
      have h:=htr y hy (hl i hi3) (hl j hj3) hk3
      have hh:=obstruction_count C S y h
      change (if C.Adj (x i) (x j) then (1:Nat) else 0)+(if C.Adj (x i) (x k) then 1 else 0)+(if C.Adj (x j) (x k) then 1 else 0)=1 at hh
      simpa [d] using hh
    obtain ⟨ha,hb,hc,he⟩:=matching_four (d 0 1) (d 0 2) (d 0 3) (d 1 2) (d 1 3) (d 2 3)
      (triple 0 1 2 (by decide) (by decide)) (triple 0 1 3 (by decide) (by decide))
      (triple 0 2 3 (by decide) (by decide)) (triple 1 2 3 (by decide) (by decide))
    intro i
    have card_eq (i:Fin 4):((univ:Finset (Fin 4)).filter (fun j=>C.Adj (x i) (x j))).card =
        (if C.Adj (x i) (x 0) then (1:Nat) else 0)+(if C.Adj (x i) (x 1) then 1 else 0)+
        (if C.Adj (x i) (x 2) then 1 else 0)+(if C.Adj (x i) (x 3) then 1 else 0):=by
      rw [card_filter,Fin.sum_univ_four]
    rw [card_eq]
    fin_cases i
    · simpa [d] using ha
    · simpa [d,C.adj_comm (x 1) (x 0)] using hb
    · simpa [d,C.adj_comm (x 2) (x 0),C.adj_comm (x 2) (x 1)] using hc
    · simpa [d,C.adj_comm (x 3) (x 0),C.adj_comm (x 3) (x 1),C.adj_comm (x 3) (x 2)] using he
  exact @four_structure
def H1 : Prop :=
  ∀ m : Fin 4, m.val<2 → ∀ C : SimpleGraph (Fin 23),
    let A (S : Finset (Fin 23)) (u : Fin 23) := S.filter (C.Adj u)
    let L (S : Finset (Fin 23)) := (univ \ S).filter (fun u => (A S u).card ≤ 2)
    let T (S : Finset (Fin 23)) := (univ \ S).filter (fun u => (A S u).card = 3)
    let I (S : Finset (Fin 23)) := S.card = 9 ∧ C.IsIndepSet (S : Set (Fin 23))
    C.CliqueFree 3 → (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card ≤ 9) →
    (∃ S, I S ∧ (L S).card ≥ 2) →
    (∀ S, I S → (L S).card ≤ 2 ∧ (2 ≤ (L S).card → (L S).card+(T S).card ≤ 4)) →
    (∀ S, I S → ∀ u ∈ S, ((T S).filter (C.Adj u)).card ≤ (if m.val=0 then 2 else 4)) →
    (∀ S, I S → ∀ x : Fin 3 ↪ Fin 23, x 0 ∈ L S → x 1 ∈ L S → x 2 ∈ L S ∪ T S →
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ C.Adj (x i) (x j) ∧
        (A S (x i) ∩ A S (x k)).Nonempty ∧ (A S (x j) ∩ A S (x k)).Nonempty) →
    (∀ S, I S → ∀ x : Fin 3 ↪ Fin 23, (∀ i,x i∈T S) → ∀ u∈S,
      (∀ i,C.Adj (x i) u) → m.val=1 ∧
      ((∀ i, A S (x i)=A S (x 0)) ∨ (∀ i j,i≠j → A S (x i) ∩ A S (x j) = {u}))) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

def H2 : Prop :=
  ∀ m : Fin 4, m.val<2 → ∀ C : SimpleGraph (Fin 23),
    let A (S : Finset (Fin 23)) (u : Fin 23) := S.filter (C.Adj u)
    let L (S : Finset (Fin 23)) := (univ \ S).filter (fun u => (A S u).card ≤ 2)
    let T (S : Finset (Fin 23)) := (univ \ S).filter (fun u => (A S u).card = 3)
    let I (S : Finset (Fin 23)) := S.card = 9 ∧ C.IsIndepSet (S : Set (Fin 23))
    C.CliqueFree 3 → (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card ≤ 9) →
    (∃ S, I S ∧ (L S).card ≥ 3) →
    (∀ S, I S → (L S).card ≤ 4 ∧ (2 ≤ (L S).card → (L S).card+(T S).card ≤ 4)) →
    (∀ S, I S → ∀ u ∈ S, ((T S).filter (C.Adj u)).card ≤ (if m.val=0 then 2 else 4)) →
    (∀ S, I S → ∀ x : Fin 3 ↪ Fin 23, x 0 ∈ L S → x 1 ∈ L S → x 2 ∈ L S ∪ T S →
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ C.Adj (x i) (x j) ∧
        (A S (x i) ∩ A S (x k)).Nonempty ∧ (A S (x j) ∩ A S (x k)).Nonempty) →
    (∀ S, I S → ∀ x : Fin 3 ↪ Fin 23, (∀ i,x i∈T S) → ∀ u∈S,
      (∀ i,C.Adj (x i) u) → m.val=1 ∧
      ((∀ i, A S (x i)=A S (x 0)) ∨ (∀ i j,i≠j → A S (x i) ∩ A S (x j) = {u}))) →
    (∀ S, I S → ∀ x : Fin 4 ↪ Fin 23, (∀ i : Fin 4,i.val<3 → x i∈L S) → x 3∈L S∪T S →
      ∀ i : Fin 4, ((univ : Finset (Fin 4)).filter (fun j=>C.Adj (x i) (x j))).card=1) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let thirds (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)):Finset (Fin 23):=
    (univ\S).filter (fun u=>(S.filter (C.Adj u)).card=3)
  let near (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (u:Fin 23):Finset (Fin 23):=
    (thirds C S).filter (C.Adj u)
  let obstruction (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 3↪Fin 23):Prop :=
    (C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 1) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 2) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
    (C.Adj (x 0) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 1) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 1) v ∧ C.Adj (x 2) v)) ∨
    (C.Adj (x 1) (x 2) ∧ ¬C.Adj (x 0) (x 1) ∧ ¬C.Adj (x 0) (x 2) ∧
      (∃ u∈S,C.Adj (x 0) u ∧ C.Adj (x 1) u) ∧ (∃ v∈S,C.Adj (x 0) v ∧ C.Adj (x 2) v))
  classical
  intro h1 h2 m hm C ht hα he hlow hbad hex hsum
  change targetGraph m ⊑ Cᶜ
  by_contra hNo
  have hloc (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23))) (u:Fin 23) (hu:u∈S):
      (near C S u).card≤(if m.val=0 then 2 else 4) := by
    have hm':m=0∨m=1:=by fin_cases m <;> simp_all
    rcases hm' with rfl|rfl
    · simpa using packed_bound_zero C ht S hS hi u hu hNo
    · simpa using packed_bound_one C ht hα S hS hi u hu hNo
  have htotal (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23))):
      (thirds C S).card≤(if m.val=0 then 6 else 12):=by
    have hh:=packed_count_thirds C S hS (if m.val=0 then 2 else 4) (hloc S hS hi)
    change 3*(thirds C S).card≤9*(if m.val=0 then 2 else 4) at hh
    by_cases h:m.val=0 <;> simp [h] at hh ⊢ <;> omega
  have hcommon (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (x:Fin 3↪Fin 23) (hx:∀ i,x i∉S) (hd:∀ i,(S.filter (C.Adj (x i))).card=3)
      (u:Fin 23) (hu:u∈S) (hcu:∀ i,C.Adj (x i) u):
      m.val=1 ∧ ((∀ i:Fin 3,S.filter (C.Adj (x i))=S.filter (C.Adj (x 0))) ∨
        (∀ i j:Fin 3,i≠j→∀ v∈S,C.Adj (x i) v→C.Adj (x j) v→v=u)) :=
    (packed_common_three m hm C ht S hS hi x hx hd u hu hcu).resolve_left hNo
  have hmix (S:Finset (Fin 23)) (hS:S.card=9) (hi:C.IsIndepSet (S:Set (Fin 23))) (x:Fin 3↪Fin 23)
      (hx:∀ i,x i∉S) (h0:(S.filter (C.Adj (x 0))).card≤2) (h1:(S.filter (C.Adj (x 1))).card≤2)
      (h2:(S.filter (C.Adj (x 2))).card≤3):obstruction C S x := by
    by_cases h:(S.filter (C.Adj (x 2))).card≤2
    · exact hbad S hS hi x hx (by intro i;fin_cases i <;> assumption)
    · exact packed_mixed_obstruction m hm C ht S hS hi x hx h0 h1 (by omega) hNo
  let A (S:Finset (Fin 23)) (u:Fin 23):=S.filter (C.Adj u)
  let L (S:Finset (Fin 23)):=(univ\S).filter (fun u=>(A S u).card≤2)
  let T (S:Finset (Fin 23)):=(univ\S).filter (fun u=>(A S u).card=3)
  let I (S:Finset (Fin 23)):=S.card=9 ∧ C.IsIndepSet (S:Set (Fin 23))
  have hL (S:Finset (Fin 23)) (v:Fin 23) (hv:v∈L S):v∉S ∧ (A S v).card≤2:=
    ⟨(mem_sdiff.mp (mem_filter.mp hv).1).2,(mem_filter.mp hv).2⟩
  have hT (S:Finset (Fin 23)) (v:Fin 23) (hv:v∈T S):v∉S ∧ (A S v).card=3:=
    ⟨(mem_sdiff.mp (mem_filter.mp hv).1).2,(mem_filter.mp hv).2⟩
  have hLT (S:Finset (Fin 23)) (v:Fin 23) (hv:v∈L S∪T S):v∉S ∧ (A S v).card≤3:=by
    rcases mem_union.mp hv with h|h
    · exact ⟨(hL S v h).1,le_trans (hL S v h).2 (by decide)⟩
    · exact ⟨(hT S v h).1,le_of_eq (hT S v h).2⟩
  have hloc' (S:Finset (Fin 23)) (hI:I S) (u:Fin 23) (hu:u∈S):
      ((T S).filter (C.Adj u)).card≤(if m.val=0 then 2 else 4):=hloc S hI.1 hI.2 u hu
  have hmix' (S:Finset (Fin 23)) (hI:I S) (x:Fin 3↪Fin 23)
      (h0:x 0∈L S) (h1:x 1∈L S) (h2:x 2∈L S∪T S):
      ∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ C.Adj (x i) (x j) ∧
        (A S (x i)∩A S (x k)).Nonempty ∧ (A S (x j)∩A S (x k)).Nonempty:=by
    have hx (i:Fin 3):x i∉S:=by
      fin_cases i
      · exact (hL S _ h0).1
      · exact (hL S _ h1).1
      · exact (hLT S _ h2).1
    have hb:=hmix S hI.1 hI.2 x hx (hL S _ h0).2 (hL S _ h1).2 (hLT S _ h2).2
    have share (i j:Fin 3) (h:∃ u∈S,C.Adj (x i) u ∧ C.Adj (x j) u):
        (A S (x i)∩A S (x j)).Nonempty:=by
      obtain ⟨u,hu,hi,hj⟩:=h
      exact ⟨u,mem_inter.mpr ⟨mem_filter.mpr ⟨hu,hi⟩,mem_filter.mpr ⟨hu,hj⟩⟩⟩
    rcases hb with ⟨ha,_,_,hb,hc⟩|⟨ha,_,_,hb,hc⟩|⟨ha,_,_,hb,hc⟩
    · exact ⟨0,1,2,by decide,by decide,by decide,ha,share 0 2 hb,share 1 2 hc⟩
    · exact ⟨0,2,1,by decide,by decide,by decide,ha,share 0 1 hb,by simpa [inter_comm] using share 1 2 hc⟩
    · exact ⟨1,2,0,by decide,by decide,by decide,ha,by simpa [inter_comm] using share 0 1 hb,by simpa [inter_comm] using share 0 2 hc⟩
  have hc' (S:Finset (Fin 23)) (hI:I S) (x:Fin 3↪Fin 23) (hx:∀ i,x i∈T S)
      (u:Fin 23) (hu:u∈S) (hcu:∀ i,C.Adj (x i) u):
      m.val=1 ∧ ((∀ i,A S (x i)=A S (x 0))∨(∀ i j,i≠j→A S (x i)∩A S (x j)={u})):=by
    have hb:=hcommon S hI.1 hI.2 x (fun i=>(hT S _ (hx i)).1) (fun i=>(hT S _ (hx i)).2) u hu hcu
    refine ⟨hb.1,?_⟩
    rcases hb.2 with he|hp
    · exact Or.inl he
    · right
      intro i j hij
      ext v
      constructor
      · intro hv
        obtain ⟨hvi,hvj⟩:=mem_inter.mp hv
        exact mem_singleton.mpr (hp i j hij v (mem_filter.mp hvi).1 (mem_filter.mp hvi).2 (mem_filter.mp hvj).2)
      · intro hv
        obtain rfl:=mem_singleton.mp hv
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨hu,hcu i⟩,mem_filter.mpr ⟨hu,hcu j⟩⟩
  by_cases hSmall:∀ S:Finset (Fin 23),I S→(L S).card≤2
  · apply hNo
    apply h1 m hm C ht hα
    · obtain ⟨S,hS,hi,hg⟩:=hex
      exact ⟨S,⟨hS,hi⟩,hg⟩
    · intro S hI
      exact ⟨hSmall S hI,hsum S hI.1 hI.2⟩
    · exact hloc'
    · exact hmix'
    · exact hc'
  · push Not at hSmall
    obtain ⟨S,hI,hgt⟩:=hSmall
    apply hNo
    have hgt' : 3≤(L S).card:=by omega
    apply h2 m hm C ht hα ⟨S,hI,hgt'⟩
    · intro W hW
      exact ⟨hlow W hW.1 hW.2,hsum W hW.1 hW.2⟩
    · exact hloc'
    · exact hmix'
    · exact hc'
    · intro W hW x hx hd
      have hxo (i:Fin 4):x i∉W:=by
        by_cases h:i.val<3
        · exact (hL W _ (hx i h)).1
        · have he:i=3:=Fin.ext (by omega)
          subst i;exact (hLT W _ hd).1
      exact packed_four_structure C W x hxo (fun i h=>(hL W _ (hx i h)).2) (hLT W _ hd).2 (hmix W hW.1 hW.2)
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
