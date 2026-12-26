import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Two singleton and two double attachments to a maximum independent
eight-set give a finite local embedding test. The last two masks never
obstruct it; for the first masks, pairwise disjoint attachments also
suffice except for the indicated cross-complete configuration. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1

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
      rw [tag_bit (fun k=>decide (C.Adj (x k) l[i.val])) ⟨j.val-8,by omega⟩]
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
theorem packed_gen2_complete :
  let weight (l:List Nat) (i:Nat):Nat:=(l.filter fun a=>a.testBit i).length
  let cap2 (l:List Nat):Bool :=
    (List.range 4).all fun i=>decide (weight l i ≤ (if i<2 then 1 else 2))
  let gen2 : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 16).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap2)
  ∀ (l:List Nat) (lo:Nat)
    (hs:l.Pairwise (·≤·)) (hr:∀ a∈l,lo≤a ∧ a<16) (hw:cap2 l=true), l∈gen2 l.length lo := by
  intro weight cap2 gen2
  have gen2_complete (l:List Nat) (lo:Nat)
      (hs:l.Pairwise (·≤·)) (hr:∀ a∈l,lo≤a ∧ a<16) (hw:cap2 l=true):l∈gen2 l.length lo:=by
    induction l generalizing lo with
    | nil => simp [gen2]
    | cons a l ih =>
      have ha:=hr a (by simp)
      have hs':=List.pairwise_cons.mp hs
      have hw':cap2 l=true:=by
        unfold cap2 weight at hw ⊢
        apply List.all_eq_true.mpr
        intro i hi
        have h:=List.all_eq_true.mp hw i hi
        simp only [decide_eq_true_eq] at h ⊢
        simp only [List.filter_cons] at h
        split at h <;> simp_all <;> omega
      have hL:l∈gen2 l.length a:=ih a hs'.2 (fun b hb=>⟨hs'.1 b hb,(hr b (by simp [hb])).2⟩) hw'
      simp only [List.length_cons,gen2,List.mem_flatMap,List.mem_filter,List.mem_map]
      exact ⟨a,⟨List.mem_range.mpr ha.2,decide_eq_true ha.1⟩,⟨l,hL,rfl⟩,hw⟩
  exact @gen2_complete

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_tags2_complete :
  let weight (l:List Nat) (i:Nat):Nat:=(l.filter fun a=>a.testBit i).length
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let cap2 (l:List Nat):Bool :=
    (List.range 4).all fun i=>decide (weight l i ≤ (if i<2 then 1 else 2))
  let gen2 : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 16).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap2)
  let adm2 (l:List Nat):Bool :=
    decide (weight l 0=1 ∧ weight l 1=1 ∧ weight l 2=2 ∧ weight l 3=2) && !(shared l 0 1)
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∀ (l:List Nat) (hl:l∈gen2 8 0) (ht:adm2 l=true), ∃ a:Fin 26,tags2 a=l := by
  intro weight shared cap2 gen2 adm2 tags2
  have tags2_complete (l:List Nat) (hl:l∈gen2 8 0) (ht:adm2 l=true):∃ a:Fin 26,tags2 a=l:=by
    have h:(gen2 8 0).all (fun l=> !(adm2 l) || decide (∃ a:Fin 26,tags2 a=l))=true:=by decide
    have hh:=List.all_eq_true.mp h l hl
    simpa [ht] using hh
  exact @tags2_complete

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 0) e) || decide (bad2 0 (tags2 0) e) || valid 0 (tags2 0) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked0_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 0) e) || decide (bad2 0 (tags2 0) e) || valid 0 (tags2 0) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked0_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 0) e) || decide (bad2 1 (tags2 0) e) || valid 1 (tags2 0) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked0_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 0) e) || decide (bad2 1 (tags2 0) e) || valid 1 (tags2 0) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked0_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 0) e) || decide (bad2 2 (tags2 0) e) || valid 2 (tags2 0) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked0_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 0) e) || decide (bad2 2 (tags2 0) e) || valid 2 (tags2 0) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 92574003526566), (1, 92574005754246)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked0_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 0) e) || decide (bad2 3 (tags2 0) e) || valid 3 (tags2 0) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked0_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 0) e) || decide (bad2 3 (tags2 0) e) || valid 3 (tags2 0) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 162943828786086), (1, 92576260229286)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked0_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 1) e) || decide (bad2 0 (tags2 1) e) || valid 0 (tags2 1) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked1_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 1) e) || decide (bad2 0 (tags2 1) e) || valid 0 (tags2 1) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked1_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 1) e) || decide (bad2 1 (tags2 1) e) || valid 1 (tags2 1) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked1_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 1) e) || decide (bad2 1 (tags2 1) e) || valid 1 (tags2 1) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked1_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 1) e) || decide (bad2 2 (tags2 1) e) || valid 2 (tags2 1) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked1_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 1) e) || decide (bad2 2 (tags2 1) e) || valid 2 (tags2 1) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 55071156492711), (1, 55079740336791), (2, 36654387103911), (3, 55071156308391), (4, 36654386055351), (5, 55071155259831), (6, 55071156569511), (7, 55071156304296)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked1_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 1) e) || decide (bad2 3 (tags2 1) e) || valid 3 (tags2 1) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked1_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 1) e) || decide (bad2 3 (tags2 1) e) || valid 3 (tags2 1) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 55079818849191), (1, 55066984409751), (2, 55066984278951), (3, 91402279815591), (4, 55066984278711), (5, 91402279750071), (6, 91402279815591), (7, 73809106810506)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked1_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 2) e) || decide (bad2 0 (tags2 2) e) || valid 0 (tags2 2) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked2_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 2) e) || decide (bad2 0 (tags2 2) e) || valid 0 (tags2 2) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked2_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 2) e) || decide (bad2 1 (tags2 2) e) || valid 1 (tags2 2) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked2_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 2) e) || decide (bad2 1 (tags2 2) e) || valid 1 (tags2 2) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked2_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 2) e) || decide (bad2 2 (tags2 2) e) || valid 2 (tags2 2) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked2_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 2) e) || decide (bad2 2 (tags2 2) e) || valid 2 (tags2 2) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 55071156557991), (1, 55084035304071), (8, 36654387038631), (9, 55071156312231), (16, 36654385990071), (17, 55071155263671), (24, 55071156508071), (25, 55071156304041)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked2_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 2) e) || decide (bad2 3 (tags2 2) e) || valid 3 (tags2 2) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked2_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 2) e) || decide (bad2 3 (tags2 2) e) || valid 3 (tags2 2) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 55084113750951), (1, 55067001186951), (8, 55067000990631), (9, 91402279819431), (16, 55067000990391), (17, 91402279753911), (24, 91402279819431), (25, 73809105761946)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked2_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 3) e) || decide (bad2 0 (tags2 3) e) || valid 0 (tags2 3) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked3_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 3) e) || decide (bad2 0 (tags2 3) e) || valid 0 (tags2 3) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked3_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 3) e) || decide (bad2 1 (tags2 3) e) || valid 1 (tags2 3) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked3_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 3) e) || decide (bad2 1 (tags2 3) e) || valid 1 (tags2 3) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked3_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 3) e) || decide (bad2 2 (tags2 3) e) || valid 2 (tags2 3) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked3_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 3) e) || decide (bad2 2 (tags2 3) e) || valid 2 (tags2 3) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 55066859432871), (1, 36662971927191), (2, 55081150645671), (3, 55066861406631)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked3_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 3) e) || decide (bad2 3 (tags2 3) e) || valid 3 (tags2 3) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked3_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 3) e) || decide (bad2 3 (tags2 3) e) || valid 3 (tags2 3) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 144178836761511), (1, 73810758491031), (2, 73810758425511), (3, 73810758425511)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked3_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked4_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 4) e) || decide (bad2 0 (tags2 4) e) || valid 0 (tags2 4) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked4_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 4) e) || decide (bad2 0 (tags2 4) e) || valid 0 (tags2 4) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked4_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked4_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 4) e) || decide (bad2 1 (tags2 4) e) || valid 1 (tags2 4) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked4_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 4) e) || decide (bad2 1 (tags2 4) e) || valid 1 (tags2 4) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked4_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked4_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 4) e) || decide (bad2 2 (tags2 4) e) || valid 2 (tags2 4) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked4_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 4) e) || decide (bad2 2 (tags2 4) e) || valid 2 (tags2 4) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 55066859432871), (1, 36667266894471), (8, 55085177177511), (9, 55066861410471)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked4_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked4_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 4) e) || decide (bad2 3 (tags2 4) e) || valid 3 (tags2 4) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked4_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 4) e) || decide (bad2 3 (tags2 4) e) || valid 3 (tags2 4) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 161771022740391), (1, 73810775268231), (8, 73810775137191), (9, 73810775137191)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked4_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 5) e) || decide (bad2 0 (tags2 5) e) || valid 0 (tags2 5) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked5_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 5) e) || decide (bad2 0 (tags2 5) e) || valid 0 (tags2 5) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked5_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 5) e) || decide (bad2 1 (tags2 5) e) || valid 1 (tags2 5) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked5_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 5) e) || decide (bad2 1 (tags2 5) e) || valid 1 (tags2 5) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked5_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 5) e) || decide (bad2 2 (tags2 5) e) || valid 2 (tags2 5) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked5_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 5) e) || decide (bad2 2 (tags2 5) e) || valid 2 (tags2 5) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36718808468391), (1, 36731690290071), (4, 55081149531831), (5, 55071155259831)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked5_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 5) e) || decide (bad2 3 (tags2 5) e) || valid 3 (tags2 5) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked5_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 5) e) || decide (bad2 3 (tags2 5) e) || valid 3 (tags2 5) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 55079818849191), (1, 73810490124951), (4, 73810489993911), (5, 73810489993911)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked5_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 6) e) || decide (bad2 0 (tags2 6) e) || valid 0 (tags2 6) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked6_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 6) e) || decide (bad2 0 (tags2 6) e) || valid 0 (tags2 6) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked6_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 6) e) || decide (bad2 1 (tags2 6) e) || valid 1 (tags2 6) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked6_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 6) e) || decide (bad2 1 (tags2 6) e) || valid 1 (tags2 6) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked6_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 6) e) || decide (bad2 2 (tags2 6) e) || valid 2 (tags2 6) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked6_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 6) e) || decide (bad2 2 (tags2 6) e) || valid 2 (tags2 6) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 55075451529381), (1, 55084036356741), (4, 55084038072171), (5, 55071154218936), (8, 55079744223066), (9, 55066858272681), (12, 55079746365786), (13, 55071156446616)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked6_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 6) e) || decide (bad2 3 (tags2 6) e) || valid 3 (tags2 6) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked6_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 6) e) || decide (bad2 3 (tags2 6) e) || valid 3 (tags2 6) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 55084130728101), (1, 73811077012101), (4, 73811781785451), (5, 73811815392696), (8, 73812067059546), (9, 73812083758761), (12, 73810775137191), (13, 73811060157336)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked6_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked7_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 7) e) || decide (bad2 0 (tags2 7) e) || valid 0 (tags2 7) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked7_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 7) e) || decide (bad2 0 (tags2 7) e) || valid 0 (tags2 7) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked7_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked7_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 7) e) || decide (bad2 1 (tags2 7) e) || valid 1 (tags2 7) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked7_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 7) e) || decide (bad2 1 (tags2 7) e) || valid 1 (tags2 7) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked7_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked7_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 7) e) || decide (bad2 2 (tags2 7) e) || valid 2 (tags2 7) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked7_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 7) e) || decide (bad2 2 (tags2 7) e) || valid 2 (tags2 7) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36718809451431), (1, 36735985257351), (16, 55085176063671), (17, 55071155263671)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked7_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked7_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 7) e) || decide (bad2 3 (tags2 7) e) || valid 3 (tags2 7) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked7_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 7) e) || decide (bad2 3 (tags2 7) e) || valid 3 (tags2 7) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 55084113750951), (1, 73810506902151), (16, 73810506705591), (17, 73810506705591)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked7_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked8_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 8) e) || decide (bad2 0 (tags2 8) e) || valid 0 (tags2 8) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked8_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 8) e) || decide (bad2 0 (tags2 8) e) || valid 0 (tags2 8) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked8_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked8_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 8) e) || decide (bad2 1 (tags2 8) e) || valid 1 (tags2 8) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked8_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 8) e) || decide (bad2 1 (tags2 8) e) || valid 1 (tags2 8) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked8_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked8_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 8) e) || decide (bad2 2 (tags2 8) e) || valid 2 (tags2 8) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked8_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 8) e) || decide (bad2 2 (tags2 8) e) || valid 2 (tags2 8) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 55075451529381), (1, 55079741389461), (2, 55084038141786), (3, 55066859321256), (16, 55079744153451), (17, 55071153170361), (18, 55084041332826), (19, 55066860435096)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked8_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked8_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 8) e) || decide (bad2 3 (tags2 8) e) || valid 3 (tags2 8) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked8_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 8) e) || decide (bad2 3 (tags2 8) e) || valid 3 (tags2 8) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 55079835761061), (1, 73811077008021), (2, 73812066998106), (3, 73812083824296), (16, 73811781846891), (17, 73811815327161), (18, 73810758425511), (19, 73811076995736)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked8_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked9_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 9) e) || decide (bad2 0 (tags2 9) e) || valid 0 (tags2 9) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked9_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 9) e) || decide (bad2 0 (tags2 9) e) || valid 0 (tags2 9) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked9_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked9_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 9) e) || decide (bad2 1 (tags2 9) e) || valid 1 (tags2 9) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked9_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 9) e) || decide (bad2 1 (tags2 9) e) || valid 1 (tags2 9) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked9_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked9_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 9) e) || decide (bad2 2 (tags2 9) e) || valid 2 (tags2 9) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked9_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 9) e) || decide (bad2 2 (tags2 9) e) || valid 2 (tags2 9) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 18172857636006), (1, 17897979484326), (2, 17915155404906), (3, 17962403920296), (4, 17910860437611), (5, 17962402871736), (6, 36312165086376), (7, 17962403920296), (8, 17983874812266), (9, 17893684508841), (10, 17915155404906), (12, 55046805436266), (13, 36306293123736), (14, 36301962720906), (16, 17979579844971), (17, 17893683460281), (18, 55046805436266), (19, 36306292075416), (20, 17910860437611), (22, 36301962716811), (24, 36311879873961), (25, 17893684508841), (26, 36306239862426), (28, 36306239858331), (30, 17953809938826)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked9_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked9_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 9) e) || decide (bad2 3 (tags2 9) e) || valid 3 (tags2 9) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked9_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 9) e) || decide (bad2 3 (tags2 9) e) || valid 3 (tags2 9) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36323436297126), (1, 36306319604646), (2, 36323432380266), (3, 36306319554186), (4, 36323432376171), (5, 36306319550091), (6, 36323435701416), (7, 36306319554186), (8, 36319121749866), (9, 36302008858266), (10, 36306323536806), (12, 17902416124266), (13, 90230740130436), (14, 36306322941096), (16, 36319121745771), (17, 36302008854171), (18, 17975430563946), (19, 90230723353476), (20, 36306323536566), (22, 36306322875576), (24, 36319123957161), (25, 36302008858266), (26, 36302011196841), (28, 36302011131321), (30, 90229602751656)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked9_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked10_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 10) e) || decide (bad2 0 (tags2 10) e) || valid 0 (tags2 10) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked10_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 10) e) || decide (bad2 0 (tags2 10) e) || valid 0 (tags2 10) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked10_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked10_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 10) e) || decide (bad2 1 (tags2 10) e) || valid 1 (tags2 10) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked10_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 10) e) || decide (bad2 1 (tags2 10) e) || valid 1 (tags2 10) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked10_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked10_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 10) e) || decide (bad2 2 (tags2 10) e) || valid 2 (tags2 10) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked10_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 10) e) || decide (bad2 2 (tags2 10) e) || valid 2 (tags2 10) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 18026825599911), (1, 17970986969751), (2, 36320714646951), (3, 36306489674151), (4, 36320714577591), (5, 36310783527351), (6, 18026826337191), (7, 18026821417896)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked10_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked10_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 10) e) || decide (bad2 3 (tags2 10) e) || valid 3 (tags2 10) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked10_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 10) e) || decide (bad2 3 (tags2 10) e) || valid 3 (tags2 10) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36319121730471), (1, 36302010145431), (2, 36302008970151), (3, 72637398878631), (4, 36302010014391), (5, 72637398813111), (6, 72638153722791), (7, 107821741356426)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked10_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked11_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 11) e) || decide (bad2 0 (tags2 11) e) || valid 0 (tags2 11) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked11_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 11) e) || decide (bad2 0 (tags2 11) e) || valid 0 (tags2 11) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked11_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked11_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 11) e) || decide (bad2 1 (tags2 11) e) || valid 1 (tags2 11) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked11_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 11) e) || decide (bad2 1 (tags2 11) e) || valid 1 (tags2 11) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked11_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked11_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 11) e) || decide (bad2 2 (tags2 11) e) || valid 2 (tags2 11) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked11_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 11) e) || decide (bad2 2 (tags2 11) e) || valid 2 (tags2 11) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36316173785526), (1, 36321016118166), (2, 17915154110586), (3, 36315084711336), (4, 36323935692651), (5, 36311055771576), (6, 36316426560936), (7, 36315084711336), (8, 36333333071226), (9, 17897979533481), (10, 36607405656186), (12, 55045782072186), (13, 17962403920536), (14, 36302465972106)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked11_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked11_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 11) e) || decide (bad2 3 (tags2 11) e) || valid 3 (tags2 11) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked11_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 11) e) || decide (bad2 3 (tags2 11) e) || valid 3 (tags2 11) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36319121799606), (1, 36302009039766), (2, 18237423437946), (3, 55046369090181), (4, 90229634017131), (5, 17979658234296), (6, 55046068009896), (7, 55046369090181), (8, 143007029741946), (9, 55047376881321), (10, 72637385968551), (12, 36594919999866), (13, 36307408808856), (14, 55046068009896)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked11_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked12_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 12) e) || decide (bad2 0 (tags2 12) e) || valid 0 (tags2 12) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked12_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 12) e) || decide (bad2 0 (tags2 12) e) || valid 0 (tags2 12) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked12_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked12_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 12) e) || decide (bad2 1 (tags2 12) e) || valid 1 (tags2 12) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked12_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 12) e) || decide (bad2 1 (tags2 12) e) || valid 1 (tags2 12) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked12_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked12_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 12) e) || decide (bad2 2 (tags2 12) e) || valid 2 (tags2 12) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked12_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 12) e) || decide (bad2 2 (tags2 12) e) || valid 2 (tags2 12) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36316174838181), (1, 36321301330581), (2, 36324204132186), (3, 36307029243816), (4, 17910858160251), (5, 36315083658936), (6, 18026826333096), (7, 18026826333096), (16, 36329037055611), (17, 17897978423481), (18, 17906569537626), (19, 18026827381656), (20, 36603378075771), (22, 36302734337931)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked12_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked12_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 12) e) || decide (bad2 3 (tags2 12) e) || valid 3 (tags2 12) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked12_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 12) e) || decide (bad2 3 (tags2 12) e) || valid 3 (tags2 12) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36319122913701), (1, 36302010153621), (2, 107821820065626), (3, 18052672674216), (4, 18233111758971), (5, 55046352247686), (6, 36324236360616), (7, 36310648067466), (16, 143006744594811), (17, 55047109494201), (18, 36312257676666), (19, 36311720549016), (20, 72637402679991), (22, 55045800622776)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked12_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked13_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 13) e) || decide (bad2 0 (tags2 13) e) || valid 0 (tags2 13) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked13_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 13) e) || decide (bad2 0 (tags2 13) e) || valid 0 (tags2 13) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked13_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked13_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 13) e) || decide (bad2 1 (tags2 13) e) || valid 1 (tags2 13) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked13_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 13) e) || decide (bad2 1 (tags2 13) e) || valid 1 (tags2 13) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked13_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked13_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 13) e) || decide (bad2 2 (tags2 13) e) || valid 2 (tags2 13) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked13_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 13) e) || decide (bad2 2 (tags2 13) e) || valid 2 (tags2 13) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 18026826582951), (1, 17975281937031), (8, 36324741178791), (9, 36306489677991), (16, 36324741109431), (17, 36310783531191), (24, 18026825292711), (25, 18026821352361)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked13_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked13_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 13) e) || decide (bad2 3 (tags2 13) e) || valid 3 (tags2 13) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked13_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 13) e) || decide (bad2 3 (tags2 13) e) || valid 3 (tags2 13) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36323416632231), (1, 36302026922631), (8, 36302025681831), (9, 72637398882471), (16, 36302026726071), (17, 72637398816951), (24, 72638153661351), (25, 107821740307866)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked13_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked14_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 14) e) || decide (bad2 0 (tags2 14) e) || valid 0 (tags2 14) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked14_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 14) e) || decide (bad2 0 (tags2 14) e) || valid 0 (tags2 14) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked14_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked14_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 14) e) || decide (bad2 1 (tags2 14) e) || valid 1 (tags2 14) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked14_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 14) e) || decide (bad2 1 (tags2 14) e) || valid 1 (tags2 14) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked14_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked14_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 14) e) || decide (bad2 2 (tags2 14) e) || valid 2 (tags2 14) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked14_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 14) e) || decide (bad2 2 (tags2 14) e) || valid 2 (tags2 14) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36316442220726), (1, 36325311085446), (2, 36333601441146), (3, 17897979533736), (8, 17915154106746), (9, 36315084645801), (10, 36607405590906), (16, 36319640790891), (17, 36311054723001), (18, 55045798783866), (19, 36301963769496), (24, 36316158125481), (25, 36315084645801), (26, 36302464923546)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked14_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked14_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 14) e) || decide (bad2 3 (tags2 14) e) || valid 3 (tags2 14) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked14_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 14) e) || decide (bad2 3 (tags2 14) e) || valid 3 (tags2 14) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36323416766646), (1, 36302025816966), (2, 160599215786106), (3, 55047376946856), (8, 18168703961466), (9, 55046369086101), (10, 36302025558951), (16, 90229617305451), (17, 17979658234041), (18, 36599214966906), (19, 55046369073816), (24, 55046051232681), (25, 55046369086101), (26, 55046051232681)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked14_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked15_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 15) e) || decide (bad2 0 (tags2 15) e) || valid 0 (tags2 15) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked15_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 15) e) || decide (bad2 0 (tags2 15) e) || valid 0 (tags2 15) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked15_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked15_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 15) e) || decide (bad2 1 (tags2 15) e) || valid 1 (tags2 15) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked15_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 15) e) || decide (bad2 1 (tags2 15) e) || valid 1 (tags2 15) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked15_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked15_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 15) e) || decide (bad2 2 (tags2 15) e) || valid 2 (tags2 15) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked15_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 15) e) || decide (bad2 2 (tags2 15) e) || valid 2 (tags2 15) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36316443273381), (1, 36325596297861), (4, 36329305425531), (5, 17897978423736), (8, 36319909230426), (9, 36307028195241), (12, 17902274570586), (13, 36301981590936), (16, 17910858156411), (17, 36315083593401), (20, 36603378010491), (24, 18026825284521), (25, 18026825284521), (28, 36302733289371)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked15_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked15_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 15) e) || decide (bad2 3 (tags2 15) e) || valid 3 (tags2 15) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked15_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 15) e) || decide (bad2 3 (tags2 15) e) || valid 3 (tags2 15) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36323417880741), (1, 36302026930821), (4, 160598930638971), (5, 55047109559736), (8, 107821803353946), (9, 18052672673961), (12, 36311989306746), (13, 55046352235416), (16, 18164392282491), (17, 55046352243606), (20, 36302026541751), (24, 36319941393321), (25, 36310648063386), (28, 55045783845561)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked15_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked16_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 16) e) || decide (bad2 0 (tags2 16) e) || valid 0 (tags2 16) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked16_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 16) e) || decide (bad2 0 (tags2 16) e) || valid 0 (tags2 16) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked16_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked16_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 16) e) || decide (bad2 1 (tags2 16) e) || valid 1 (tags2 16) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked16_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 16) e) || decide (bad2 1 (tags2 16) e) || valid 1 (tags2 16) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked16_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked16_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 16) e) || decide (bad2 2 (tags2 16) e) || valid 2 (tags2 16) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked16_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 16) e) || decide (bad2 2 (tags2 16) e) || valid 2 (tags2 16) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36315350739126), (1, 17906565601926), (2, 36312131662986), (3, 36303541794216), (8, 36316158190746), (9, 36303273420201), (10, 36311057856906), (32, 36929529972666), (33, 36311054718906), (34, 36929529972666), (35, 36311057856906), (40, 36311054711226), (41, 36315352819866), (42, 36311054711226)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked16_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked16_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 16) e) || decide (bad2 3 (tags2 16) e) || valid 3 (tags2 16) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked16_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 16) e) || decide (bad2 3 (tags2 16) e) || valid 3 (tags2 16) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 160598311205046), (1, 17910905412486), (2, 36934222415946), (3, 55047376946856), (8, 36861476407626), (9, 55047360104361), (10, 55046370118056), (32, 141876579886266), (33, 55046605063851), (34, 55046805292971), (35, 55046370118056), (40, 55046536926891), (41, 55046101747881), (42, 55046336564136)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked16_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked17_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 17) e) || decide (bad2 0 (tags2 17) e) || valid 0 (tags2 17) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked17_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 17) e) || decide (bad2 0 (tags2 17) e) || valid 0 (tags2 17) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked17_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked17_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 17) e) || decide (bad2 1 (tags2 17) e) || valid 1 (tags2 17) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked17_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 17) e) || decide (bad2 1 (tags2 17) e) || valid 1 (tags2 17) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked17_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked17_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 17) e) || decide (bad2 2 (tags2 17) e) || valid 2 (tags2 17) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked17_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 17) e) || decide (bad2 2 (tags2 17) e) || valid 2 (tags2 17) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36303536879781), (1, 17906565298821), (4, 36324204238971), (5, 36315082368696), (8, 36319374571866), (9, 36307028391081), (12, 36319379487066), (13, 36315084531096), (32, 36315082360506), (33, 36315082360506), (36, 36307028382891), (37, 36307030284171), (40, 36315082360506), (41, 36315084522906), (44, 36315082360506), (45, 36315082360506)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked17_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked17_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 17) e) || decide (bad2 3 (tags2 17) e) || valid 3 (tags2 17) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked17_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 17) e) || decide (bad2 3 (tags2 17) e) || valid 3 (tags2 17) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36310653290661), (1, 36310915455621), (4, 36302577113211), (5, 72637400851896), (8, 36311720560986), (9, 107821737228201), (12, 55046335654821), (13, 36302845475736), (32, 36323467756986), (33, 55046335654821), (36, 36323467756986), (37, 72637400851896), (40, 36319137273771), (41, 107821737228201), (44, 55046335654821), (45, 55046335650726)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked17_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked18_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 18) e) || decide (bad2 0 (tags2 18) e) || valid 0 (tags2 18) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked18_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 18) e) || decide (bad2 0 (tags2 18) e) || valid 0 (tags2 18) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked18_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked18_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 18) e) || decide (bad2 1 (tags2 18) e) || valid 1 (tags2 18) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked18_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 18) e) || decide (bad2 1 (tags2 18) e) || valid 1 (tags2 18) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked18_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked18_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 18) e) || decide (bad2 2 (tags2 18) e) || valid 2 (tags2 18) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked18_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 18) e) || decide (bad2 2 (tags2 18) e) || valid 2 (tags2 18) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36303268444581), (1, 17902270331541), (2, 36323669538906), (3, 36307029439656), (16, 36319909271931), (17, 36315081320121), (18, 36323674454106), (19, 36307030292376), (32, 36315081316026), (33, 36315081316026), (34, 36315081316026), (35, 36315084526986), (48, 36307029427371), (49, 36307030280091), (50, 36315081316026), (51, 36315081316026)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked18_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked18_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 18) e) || decide (bad2 3 (tags2 18) e) || valid 3 (tags2 18) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked18_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 18) e) || decide (bad2 3 (tags2 18) e) || valid 3 (tags2 18) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36310652242341), (1, 36310915451541), (2, 36311720564826), (3, 107821737293736), (16, 36302577109371), (17, 72637400786361), (18, 55046318943141), (19, 36310915439256), (32, 36319172793786), (33, 55046318943141), (34, 36323432236971), (35, 107821737293736), (48, 36319172793786), (49, 72637400786361), (50, 55046318943141), (51, 55046318939046)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked18_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked19_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 19) e) || decide (bad2 0 (tags2 19) e) || valid 0 (tags2 19) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked19_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 19) e) || decide (bad2 0 (tags2 19) e) || valid 0 (tags2 19) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked19_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked19_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 19) e) || decide (bad2 1 (tags2 19) e) || valid 1 (tags2 19) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked19_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 19) e) || decide (bad2 1 (tags2 19) e) || valid 1 (tags2 19) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked19_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked19_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 19) e) || decide (bad2 2 (tags2 19) e) || valid 2 (tags2 19) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked19_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 19) e) || decide (bad2 2 (tags2 19) e) || valid 2 (tags2 19) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36307297810596), (1, 18044002401156), (4, 36303540803211), (5, 36312130541496), (16, 36307567330971), (17, 36311862167481), (20, 36303003867531), (32, 36310615361466), (33, 36311054718906), (36, 36921477039531), (37, 36303003867531), (48, 36303001770411), (49, 36307298830491), (52, 36303001770411)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked19_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked19_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 19) e) || decide (bad2 3 (tags2 19) e) || valid 3 (tags2 19) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked19_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 19) e) || decide (bad2 3 (tags2 19) e) || valid 3 (tags2 19) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 160598346913956), (1, 18052672756356), (4, 36925078964331), (5, 55047077061816), (16, 36852332956011), (17, 55047060219321), (20, 55045818444216), (32, 55046607037626), (33, 55046607037626), (36, 55046840812986), (37, 55045818444216), (48, 55046572446906), (49, 55045550074041), (52, 55045801667256)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked19_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked20_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 20) e) || decide (bad2 0 (tags2 20) e) || valid 0 (tags2 20) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked20_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 20) e) || decide (bad2 0 (tags2 20) e) || valid 0 (tags2 20) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked20_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked20_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 20) e) || decide (bad2 1 (tags2 20) e) || valid 1 (tags2 20) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked20_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 20) e) || decide (bad2 1 (tags2 20) e) || valid 1 (tags2 20) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked20_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked20_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 20) e) || decide (bad2 2 (tags2 20) e) || valid 2 (tags2 20) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked20_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 20) e) || decide (bad2 2 (tags2 20) e) || valid 2 (tags2 20) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 18026670341031), (1, 18026821421991), (2, 17848045226106), (3, 36314866599336), (4, 17843749275771), (5, 36314848773816), (6, 36316443272616), (7, 36314866599336), (8, 17916496263546), (9, 36315134965161), (10, 17846971746426), (12, 18023068175226), (13, 17953809201816), (14, 36298456151946), (16, 17912200313211), (17, 36315117139641), (18, 18018772228986), (19, 18022527564696), (20, 17842944166011), (22, 36298456147851), (24, 36316158125481), (25, 36315134965161), (26, 36302733293466), (28, 36302733289371), (30, 17881598769546)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked20_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked20_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 20) e) || decide (bad2 3 (tags2 20) e) || valid 3 (tags2 20) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked20_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 20) e) || decide (bad2 3 (tags2 20) e) || valid 3 (tags2 20) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 9432336849831), (1, 4639254010791), (2, 7233447737466), (3, 18052407314856), (4, 6133919398011), (5, 17979393919416), (6, 36324221615016), (7, 106670499149706), (8, 7160433297786), (9, 18052407376041), (10, 55046005099431), (12, 6838310750586), (13, 36307409791896), (14, 36302830664616), (16, 6060904958331), (17, 17979393980601), (18, 6911325190266), (19, 36311721532056), (20, 55045753440951), (22, 36302563277496), (24, 36319909936041), (25, 106666188453786), (26, 36298518985641), (28, 36298251598521), (30, 72637398882471)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked20_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked21_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 21) e) || decide (bad2 0 (tags2 21) e) || valid 0 (tags2 21) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked21_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 21) e) || decide (bad2 0 (tags2 21) e) || valid 0 (tags2 21) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked21_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked21_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 21) e) || decide (bad2 1 (tags2 21) e) || valid 1 (tags2 21) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked21_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 21) e) || decide (bad2 1 (tags2 21) e) || valid 1 (tags2 21) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked21_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked21_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 21) e) || decide (bad2 2 (tags2 21) e) || valid 2 (tags2 21) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked21_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 21) e) || decide (bad2 2 (tags2 21) e) || valid 2 (tags2 21) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36311856884151), (1, 18040241826711), (2, 36299297092746), (3, 36301981709736), (4, 17838379542651), (5, 36316726380216), (6, 36302027974056), (7, 36301981709736), (8, 36316158190746), (9, 36302733424041), (10, 36298223286666), (12, 36315403158426), (13, 17897761237656), (14, 18018768354186), (32, 36316156093626), (33, 36315434607546), (34, 17829794703546), (35, 36298223286666), (36, 36302733415851), (37, 36325314413451), (40, 36316156093626), (41, 17829796800666), (42, 17829794703546), (44, 17829794703546), (45, 36697669929786)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked21_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked21_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 21) e) || decide (bad2 3 (tags2 21) e) || valid 3 (tags2 21) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked21_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 21) e) || decide (bad2 3 (tags2 21) e) || valid 3 (tags2 21) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 18155452393911), (1, 53095007947671), (2, 7246332638346), (3, 36311722576296), (4, 17910644226171), (5, 17910640900536), (6, 160599116053416), (7, 107822261451396), (8, 141197705557146), (9, 107821752891561), (10, 36311722576296), (12, 6839653964106), (13, 23108704762776), (14, 107821752891561), (32, 159464139617466), (33, 17834736708426), (34, 55046805292971), (35, 36311722576296), (36, 159442748667066), (37, 23107635214776), (40, 18155452143531), (41, 107821752891561), (42, 55046000053161), (44, 55046000053161), (45, 107821752891561)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked21_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked22_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 22) e) || decide (bad2 0 (tags2 22) e) || valid 0 (tags2 22) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked22_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 22) e) || decide (bad2 0 (tags2 22) e) || valid 0 (tags2 22) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked22_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked22_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 22) e) || decide (bad2 1 (tags2 22) e) || valid 1 (tags2 22) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked22_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 22) e) || decide (bad2 1 (tags2 22) e) || valid 1 (tags2 22) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked22_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked22_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 22) e) || decide (bad2 2 (tags2 22) e) || valid 2 (tags2 22) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked22_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 22) e) || decide (bad2 2 (tags2 22) e) || valid 2 (tags2 22) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36303269181861), (1, 17903339879061), (2, 17838918383706), (3, 36308438443176), (4, 36299262613131), (5, 36310537033656), (6, 36308438443176), (7, 36308438443176), (16, 36307567330971), (17, 36310786353081), (18, 17837665314906), (19, 18026642754456), (20, 36298725677451), (22, 17881868360331), (32, 36311855896506), (33, 36310786348986), (34, 36310786348986), (35, 36325614183306), (36, 17821741762731), (37, 36298725677451), (48, 36307566282411), (49, 17821742811291), (50, 36324741772986), (51, 36310786348986), (52, 17821741762731)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked22_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked22_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 22) e) || decide (bad2 3 (tags2 22) e) || valid 3 (tags2 22) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked22_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 22) e) || decide (bad2 3 (tags2 22) e) || valid 3 (tags2 22) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 18155488102821), (1, 53236775291541), (2, 18052411570266), (3, 18052406270376), (4, 5038702802571), (5, 36302581098936), (6, 36324505775016), (7, 25315262109066), (16, 141055938213531), (17, 72637416319161), (18, 25317140084106), (19, 25315797850776), (20, 36302581098936), (22, 72637416319161), (32, 18155487663546), (33, 36299326383546), (34, 159442746693291), (35, 25315263076776), (36, 55046840812986), (37, 36302581098936), (48, 18155487663546), (49, 72637416319161), (50, 36298786696101), (51, 55046252891046), (52, 55045498702521)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked22_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked23_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 23) e) || decide (bad2 0 (tags2 23) e) || valid 0 (tags2 23) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked23_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 23) e) || decide (bad2 0 (tags2 23) e) || valid 0 (tags2 23) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked23_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked23_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 23) e) || decide (bad2 1 (tags2 23) e) || valid 1 (tags2 23) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked23_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 23) e) || decide (bad2 1 (tags2 23) e) || valid 1 (tags2 23) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked23_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked23_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 23) e) || decide (bad2 2 (tags2 23) e) || valid 2 (tags2 23) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked23_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 23) e) || decide (bad2 2 (tags2 23) e) || valid 2 (tags2 23) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36312125319351), (1, 18044536793991), (2, 36316426626186), (3, 36302734472616), (8, 36299028657306), (9, 36301981644201), (10, 17829796800906), (16, 17834084575611), (17, 36316725331641), (18, 36315403162506), (19, 17880576408216), (24, 36302011196841), (25, 36301981644201), (26, 18018768288666), (32, 36316423480506), (33, 36315450336186), (34, 36316423480506), (35, 17829796800906), (40, 17829793655226), (41, 36298223286426), (42, 17829793655226), (48, 36302734460331), (49, 36321019446171), (50, 17829793655226), (51, 36697668885306)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked23_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked23_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 23) e) || decide (bad2 3 (tags2 23) e) || valid 3 (tags2 23) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked23_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 23) e) || decide (bad2 3 (tags2 23) e) || valid 3 (tags2 23) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 18224171870391), (1, 53095007951751), (2, 158789891601546), (3, 107821752891816), (8, 7177613161626), (9, 36311722576041), (10, 107821752891816), (16, 17910643177851), (17, 17910640900281), (18, 6843948931146), (19, 36311183870616), (24, 143006930009001), (25, 107822260402836), (26, 107821752891816), (32, 141876248540346), (33, 17839014898506), (34, 18224171616171), (35, 107821752891816), (40, 55046536861611), (41, 36311722576041), (42, 55046000057256), (48, 141850579399866), (49, 23107635214521), (50, 55046000057256), (51, 107821752891816)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked23_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked24_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 24) e) || decide (bad2 0 (tags2 24) e) || valid 0 (tags2 24) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked24_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 24) e) || decide (bad2 0 (tags2 24) e) || valid 0 (tags2 24) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked24_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked24_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 24) e) || decide (bad2 1 (tags2 24) e) || valid 1 (tags2 24) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked24_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 24) e) || decide (bad2 1 (tags2 24) e) || valid 1 (tags2 24) e (row e))=true:=by
    let rs:List (Nat×Nat):=[]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked24_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked24_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 24) e) || decide (bad2 2 (tags2 24) e) || valid 2 (tags2 24) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked24_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 24) e) || decide (bad2 2 (tags2 24) e) || valid 2 (tags2 24) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 36303537617061), (1, 17907634846341), (4, 36307835766411), (5, 36310787401656), (8, 17834623416666), (9, 36308437394601), (12, 17833370347866), (13, 18018046684056), (16, 36298994177691), (17, 36310536968121), (20, 17821742811531), (24, 36308437394601), (25, 36308437394601), (28, 17881868294811), (32, 36312124327866), (33, 36310787393466), (36, 36307833669291), (37, 17821742811531), (40, 36310787393466), (41, 36321319216026), (44, 36320715241146), (45, 36310787393466), (48, 17821740714411), (49, 36298725677211), (52, 17821740714411)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked24_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked24_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 24) e) || decide (bad2 3 (tags2 24) e) || valid 3 (tags2 24) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked24_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 24) e) || decide (bad2 3 (tags2 24) e) || valid 3 (tags2 24) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 18224207579301), (1, 53236775295621), (4, 158648124257931), (5, 72637416319416), (8, 18052410521946), (9, 18052406270121), (12, 25316871648666), (13, 36303113907096), (16, 4969983325851), (17, 36302581098681), (20, 72637416319416), (24, 36320210807721), (25, 25315262104986), (28, 72637416319416), (32, 18224207136186), (33, 36299074725306), (36, 18224207136186), (37, 72637416319416), (40, 141850577426091), (41, 25315263076521), (44, 36298803407781), (45, 55046252829606), (48, 55046572381626), (49, 36302581098681), (52, 55045498706616)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked24_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked25_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 25) e) || decide (bad2 0 (tags2 25) e) || valid 0 (tags2 25) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked25_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 25) e) || decide (bad2 0 (tags2 25) e) || valid 0 (tags2 25) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 114364534381386), (1, 4907828126616), (2, 3808316441226), (3, 18101997769896), (4, 3662021223051), (5, 17955700577976), (6, 94573325666946), (7, 53286339250506), (8, 2708804748186), (9, 18101982037161), (10, 70878525364866), (12, 18101987259561), (13, 17955700577976), (14, 70878525295251), (16, 2562509530011), (17, 17955684845241), (18, 18102005081256), (19, 18101997769896), (20, 105916602227586), (22, 105916602157971), (24, 94568762264211), (25, 35694153275466), (26, 70878525364866), (28, 105916602227586), (30, 88470715599426), (32, 26403702748746), (33, 124260157057956), (34, 71483595918006), (35, 73737984129666), (36, 106667969973156), (37, 108921787886466), (40, 71479049296566), (41, 72638472436371), (42, 38553043708011), (44, 72638472436371), (45, 72638472436371), (48, 106663423351716), (49, 107822276193171), (50, 73737984129666), (51, 73737984129666), (52, 38553612040266)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked25_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked25_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 25) e) || decide (bad2 1 (tags2 25) e) || valid 1 (tags2 25) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked25_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 25) e) || decide (bad2 1 (tags2 25) e) || valid 1 (tags2 25) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 8124224396106), (1, 23366614000536), (2, 17745118062756), (3, 23366613482121), (4, 17745099311286), (5, 25702504217481), (6, 5787761732226), (7, 6955992844866), (8, 17809274136996), (9, 23366613543576), (10, 22610699311746), (12, 17827108325796), (13, 24396831631746), (14, 5801182923411), (16, 17809255385526), (17, 25702504278936), (18, 17758405630116), (19, 22198376642946), (20, 24809151101826), (22, 8128784665491), (24, 5783198329491), (25, 6951429446211), (26, 5801182993026), (28, 8128784735106), (32, 8124334680996), (33, 25701775674276), (34, 5787771964086), (35, 22198376577666), (36, 8124234042276), (37, 24396831501186), (40, 5783225342646), (41, 22129657035411), (42, 23365470882486), (44, 22610693044776), (45, 22129657035411), (48, 8119687420836), (49, 24328111958931), (50, 22198376577666), (51, 22198376577666), (52, 25701932960676)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked25_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked25_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 25) e) || decide (bad2 2 (tags2 25) e) || valid 2 (tags2 25) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked25_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 25) e) || decide (bad2 2 (tags2 25) e) || valid 2 (tags2 25) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 18015567838026), (1, 17882018896536), (2, 18015564626826), (3, 17817594386856), (4, 17878127893131), (5, 17825628584376), (6, 18022346742696), (7, 18022340844456), (8, 18019574381466), (9, 17748874975401), (10, 17810010171786), (12, 18018047658906), (13, 17880577698456), (14, 18014557256586), (16, 17882137647771), (17, 17756909172921), (18, 18014021131146), (19, 18018048035736), (20, 17809710401931), (22, 17877623716491), (24, 18022614064041), (25, 18022608165801), (26, 18018852154266), (28, 17881918614171), (30, 17893734980136), (32, 17757866588346), (33, 17756356638906), (34, 17757866588346), (35, 18044620647306), (36, 17749278873771), (37, 17907685141131), (40, 17826300852666), (41, 18040324635546), (42, 17756797040826), (44, 17756797040826), (45, 18087554485146), (48, 17817713138091), (49, 17903389129371), (50, 17825498692026), (51, 18083259587466), (52, 17748744100011)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked25_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked25_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 25) e) || decide (bad2 3 (tags2 25) e) || valid 3 (tags2 25) e (row e))=true := by
  intro targetMask shared pairBit eadj triFree feasible adjB decode valid overlap bad2 tags2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  have checked25_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 25) e) || decide (bad2 3 (tags2 25) e) || valid 3 (tags2 25) e (row e))=true:=by
    let rs:List (Nat×Nat):=[(0, 114980871976266), (1, 70828695069336), (2, 7230494942346), (3, 18052675684776), (4, 5030918170251), (5, 17910910314936), (6, 18225513524136), (7, 60499364779146), (8, 7157480502426), (9, 18052407314601), (10, 18052675684776), (12, 6770933445786), (13, 23108974177176), (14, 106666206410916), (16, 4957903730331), (17, 17910641944761), (18, 6843947885706), (19, 25316067265176), (20, 17910910314936), (22, 71481836284086), (24, 18152499145641), (25, 42907179779226), (26, 106662163102116), (28, 71477792975286), (30, 25316067723906), (32, 9427762898106), (33, 3470760699066), (34, 35816089290411), (35, 25315532491176), (36, 35816124810426), (37, 23107904629176), (40, 53335260894891), (41, 25315264121001), (42, 36298804333476), (44, 36298804333476), (45, 25315532884386), (48, 53335296414906), (49, 23107636259001), (50, 53886678637476), (51, 25315264514211), (52, 36298269428406)]
    let row (e:Nat):Nat:=((rs.find? (fun p=>p.1==e)).getD (0,0)).2
    exact ⟨row,by decide⟩
  exact @checked25_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_cover2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let weight (l:List Nat) (i:Nat):Nat:=(l.filter fun a=>a.testBit i).length
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let cap2 (l:List Nat):Bool :=
    (List.range 4).all fun i=>decide (weight l i ≤ (if i<2 then 1 else 2))
  let gen2 : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 16).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap2)
  let adm2 (l:List Nat):Bool :=
    decide (weight l 0=1 ∧ weight l 1=1 ∧ weight l 2=2 ∧ weight l 3=2) && !(shared l 0 1)
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  ∀ (k:Fin 4) (l:List Nat) (e:Fin 64) (hl:l∈gen2 8 0) (ht:adm2 l=true)
    (htri:triFree e.val=true) (hf:feasible l e.val=true), (∃ n,valid k l e.val n=true)∨bad2 k l e.val := by
  intro targetMask weight shared pairBit eadj triFree feasible adjB decode valid cap2 gen2 adm2 overlap bad2
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
  let tags2 : Fin 26 → List Nat := ![[0, 0, 0, 0, 0, 0, 13, 14],[0, 0, 0, 0, 0, 1, 12, 14],[0, 0, 0, 0, 0, 2, 12, 13],[0, 0, 0, 0, 0, 4, 9, 14],[0, 0, 0, 0, 0, 4, 10, 13],[0, 0, 0, 0, 0, 5, 8, 14],[0, 0, 0, 0, 0, 5, 10, 12],[0, 0, 0, 0, 0, 6, 8, 13],[0, 0, 0, 0, 0, 6, 9, 12],[0, 0, 0, 0, 1, 2, 12, 12],[0, 0, 0, 0, 1, 4, 8, 14],[0, 0, 0, 0, 1, 4, 10, 12],[0, 0, 0, 0, 1, 6, 8, 12],[0, 0, 0, 0, 2, 4, 8, 13],[0, 0, 0, 0, 2, 4, 9, 12],[0, 0, 0, 0, 2, 5, 8, 12],[0, 0, 0, 0, 4, 4, 9, 10],[0, 0, 0, 0, 4, 5, 8, 10],[0, 0, 0, 0, 4, 6, 8, 9],[0, 0, 0, 0, 5, 6, 8, 8],[0, 0, 0, 1, 2, 4, 8, 12],[0, 0, 0, 1, 4, 4, 8, 10],[0, 0, 0, 1, 4, 6, 8, 8],[0, 0, 0, 2, 4, 4, 8, 9],[0, 0, 0, 2, 4, 5, 8, 8],[0, 0, 1, 2, 4, 4, 8, 8]]
  have tags2_complete : ∀ (l:List Nat) (hl:l∈gen2 8 0) (ht:adm2 l=true), ∃ a:Fin 26,tags2 a=l := @packed_tags2_complete
  have checked0_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 0) e) || decide (bad2 0 (tags2 0) e) || valid 0 (tags2 0) e (row e))=true := @packed_checked0_0
  have checked0_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 0) e) || decide (bad2 1 (tags2 0) e) || valid 1 (tags2 0) e (row e))=true := @packed_checked0_1
  have checked0_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 0) e) || decide (bad2 2 (tags2 0) e) || valid 2 (tags2 0) e (row e))=true := @packed_checked0_2
  have checked0_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 0) e) || decide (bad2 3 (tags2 0) e) || valid 3 (tags2 0) e (row e))=true := @packed_checked0_3
  have checked1_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 1) e) || decide (bad2 0 (tags2 1) e) || valid 0 (tags2 1) e (row e))=true := @packed_checked1_0
  have checked1_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 1) e) || decide (bad2 1 (tags2 1) e) || valid 1 (tags2 1) e (row e))=true := @packed_checked1_1
  have checked1_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 1) e) || decide (bad2 2 (tags2 1) e) || valid 2 (tags2 1) e (row e))=true := @packed_checked1_2
  have checked1_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 1) e) || decide (bad2 3 (tags2 1) e) || valid 3 (tags2 1) e (row e))=true := @packed_checked1_3
  have checked2_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 2) e) || decide (bad2 0 (tags2 2) e) || valid 0 (tags2 2) e (row e))=true := @packed_checked2_0
  have checked2_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 2) e) || decide (bad2 1 (tags2 2) e) || valid 1 (tags2 2) e (row e))=true := @packed_checked2_1
  have checked2_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 2) e) || decide (bad2 2 (tags2 2) e) || valid 2 (tags2 2) e (row e))=true := @packed_checked2_2
  have checked2_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 2) e) || decide (bad2 3 (tags2 2) e) || valid 3 (tags2 2) e (row e))=true := @packed_checked2_3
  have checked3_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 3) e) || decide (bad2 0 (tags2 3) e) || valid 0 (tags2 3) e (row e))=true := @packed_checked3_0
  have checked3_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 3) e) || decide (bad2 1 (tags2 3) e) || valid 1 (tags2 3) e (row e))=true := @packed_checked3_1
  have checked3_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 3) e) || decide (bad2 2 (tags2 3) e) || valid 2 (tags2 3) e (row e))=true := @packed_checked3_2
  have checked3_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 3) e) || decide (bad2 3 (tags2 3) e) || valid 3 (tags2 3) e (row e))=true := @packed_checked3_3
  have checked4_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 4) e) || decide (bad2 0 (tags2 4) e) || valid 0 (tags2 4) e (row e))=true := @packed_checked4_0
  have checked4_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 4) e) || decide (bad2 1 (tags2 4) e) || valid 1 (tags2 4) e (row e))=true := @packed_checked4_1
  have checked4_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 4) e) || decide (bad2 2 (tags2 4) e) || valid 2 (tags2 4) e (row e))=true := @packed_checked4_2
  have checked4_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 4) e) || decide (bad2 3 (tags2 4) e) || valid 3 (tags2 4) e (row e))=true := @packed_checked4_3
  have checked5_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 5) e) || decide (bad2 0 (tags2 5) e) || valid 0 (tags2 5) e (row e))=true := @packed_checked5_0
  have checked5_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 5) e) || decide (bad2 1 (tags2 5) e) || valid 1 (tags2 5) e (row e))=true := @packed_checked5_1
  have checked5_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 5) e) || decide (bad2 2 (tags2 5) e) || valid 2 (tags2 5) e (row e))=true := @packed_checked5_2
  have checked5_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 5) e) || decide (bad2 3 (tags2 5) e) || valid 3 (tags2 5) e (row e))=true := @packed_checked5_3
  have checked6_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 6) e) || decide (bad2 0 (tags2 6) e) || valid 0 (tags2 6) e (row e))=true := @packed_checked6_0
  have checked6_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 6) e) || decide (bad2 1 (tags2 6) e) || valid 1 (tags2 6) e (row e))=true := @packed_checked6_1
  have checked6_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 6) e) || decide (bad2 2 (tags2 6) e) || valid 2 (tags2 6) e (row e))=true := @packed_checked6_2
  have checked6_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 6) e) || decide (bad2 3 (tags2 6) e) || valid 3 (tags2 6) e (row e))=true := @packed_checked6_3
  have checked7_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 7) e) || decide (bad2 0 (tags2 7) e) || valid 0 (tags2 7) e (row e))=true := @packed_checked7_0
  have checked7_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 7) e) || decide (bad2 1 (tags2 7) e) || valid 1 (tags2 7) e (row e))=true := @packed_checked7_1
  have checked7_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 7) e) || decide (bad2 2 (tags2 7) e) || valid 2 (tags2 7) e (row e))=true := @packed_checked7_2
  have checked7_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 7) e) || decide (bad2 3 (tags2 7) e) || valid 3 (tags2 7) e (row e))=true := @packed_checked7_3
  have checked8_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 8) e) || decide (bad2 0 (tags2 8) e) || valid 0 (tags2 8) e (row e))=true := @packed_checked8_0
  have checked8_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 8) e) || decide (bad2 1 (tags2 8) e) || valid 1 (tags2 8) e (row e))=true := @packed_checked8_1
  have checked8_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 8) e) || decide (bad2 2 (tags2 8) e) || valid 2 (tags2 8) e (row e))=true := @packed_checked8_2
  have checked8_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 8) e) || decide (bad2 3 (tags2 8) e) || valid 3 (tags2 8) e (row e))=true := @packed_checked8_3
  have checked9_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 9) e) || decide (bad2 0 (tags2 9) e) || valid 0 (tags2 9) e (row e))=true := @packed_checked9_0
  have checked9_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 9) e) || decide (bad2 1 (tags2 9) e) || valid 1 (tags2 9) e (row e))=true := @packed_checked9_1
  have checked9_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 9) e) || decide (bad2 2 (tags2 9) e) || valid 2 (tags2 9) e (row e))=true := @packed_checked9_2
  have checked9_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 9) e) || decide (bad2 3 (tags2 9) e) || valid 3 (tags2 9) e (row e))=true := @packed_checked9_3
  have checked10_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 10) e) || decide (bad2 0 (tags2 10) e) || valid 0 (tags2 10) e (row e))=true := @packed_checked10_0
  have checked10_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 10) e) || decide (bad2 1 (tags2 10) e) || valid 1 (tags2 10) e (row e))=true := @packed_checked10_1
  have checked10_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 10) e) || decide (bad2 2 (tags2 10) e) || valid 2 (tags2 10) e (row e))=true := @packed_checked10_2
  have checked10_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 10) e) || decide (bad2 3 (tags2 10) e) || valid 3 (tags2 10) e (row e))=true := @packed_checked10_3
  have checked11_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 11) e) || decide (bad2 0 (tags2 11) e) || valid 0 (tags2 11) e (row e))=true := @packed_checked11_0
  have checked11_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 11) e) || decide (bad2 1 (tags2 11) e) || valid 1 (tags2 11) e (row e))=true := @packed_checked11_1
  have checked11_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 11) e) || decide (bad2 2 (tags2 11) e) || valid 2 (tags2 11) e (row e))=true := @packed_checked11_2
  have checked11_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 11) e) || decide (bad2 3 (tags2 11) e) || valid 3 (tags2 11) e (row e))=true := @packed_checked11_3
  have checked12_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 12) e) || decide (bad2 0 (tags2 12) e) || valid 0 (tags2 12) e (row e))=true := @packed_checked12_0
  have checked12_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 12) e) || decide (bad2 1 (tags2 12) e) || valid 1 (tags2 12) e (row e))=true := @packed_checked12_1
  have checked12_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 12) e) || decide (bad2 2 (tags2 12) e) || valid 2 (tags2 12) e (row e))=true := @packed_checked12_2
  have checked12_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 12) e) || decide (bad2 3 (tags2 12) e) || valid 3 (tags2 12) e (row e))=true := @packed_checked12_3
  have checked13_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 13) e) || decide (bad2 0 (tags2 13) e) || valid 0 (tags2 13) e (row e))=true := @packed_checked13_0
  have checked13_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 13) e) || decide (bad2 1 (tags2 13) e) || valid 1 (tags2 13) e (row e))=true := @packed_checked13_1
  have checked13_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 13) e) || decide (bad2 2 (tags2 13) e) || valid 2 (tags2 13) e (row e))=true := @packed_checked13_2
  have checked13_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 13) e) || decide (bad2 3 (tags2 13) e) || valid 3 (tags2 13) e (row e))=true := @packed_checked13_3
  have checked14_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 14) e) || decide (bad2 0 (tags2 14) e) || valid 0 (tags2 14) e (row e))=true := @packed_checked14_0
  have checked14_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 14) e) || decide (bad2 1 (tags2 14) e) || valid 1 (tags2 14) e (row e))=true := @packed_checked14_1
  have checked14_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 14) e) || decide (bad2 2 (tags2 14) e) || valid 2 (tags2 14) e (row e))=true := @packed_checked14_2
  have checked14_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 14) e) || decide (bad2 3 (tags2 14) e) || valid 3 (tags2 14) e (row e))=true := @packed_checked14_3
  have checked15_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 15) e) || decide (bad2 0 (tags2 15) e) || valid 0 (tags2 15) e (row e))=true := @packed_checked15_0
  have checked15_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 15) e) || decide (bad2 1 (tags2 15) e) || valid 1 (tags2 15) e (row e))=true := @packed_checked15_1
  have checked15_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 15) e) || decide (bad2 2 (tags2 15) e) || valid 2 (tags2 15) e (row e))=true := @packed_checked15_2
  have checked15_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 15) e) || decide (bad2 3 (tags2 15) e) || valid 3 (tags2 15) e (row e))=true := @packed_checked15_3
  have checked16_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 16) e) || decide (bad2 0 (tags2 16) e) || valid 0 (tags2 16) e (row e))=true := @packed_checked16_0
  have checked16_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 16) e) || decide (bad2 1 (tags2 16) e) || valid 1 (tags2 16) e (row e))=true := @packed_checked16_1
  have checked16_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 16) e) || decide (bad2 2 (tags2 16) e) || valid 2 (tags2 16) e (row e))=true := @packed_checked16_2
  have checked16_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 16) e) || decide (bad2 3 (tags2 16) e) || valid 3 (tags2 16) e (row e))=true := @packed_checked16_3
  have checked17_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 17) e) || decide (bad2 0 (tags2 17) e) || valid 0 (tags2 17) e (row e))=true := @packed_checked17_0
  have checked17_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 17) e) || decide (bad2 1 (tags2 17) e) || valid 1 (tags2 17) e (row e))=true := @packed_checked17_1
  have checked17_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 17) e) || decide (bad2 2 (tags2 17) e) || valid 2 (tags2 17) e (row e))=true := @packed_checked17_2
  have checked17_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 17) e) || decide (bad2 3 (tags2 17) e) || valid 3 (tags2 17) e (row e))=true := @packed_checked17_3
  have checked18_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 18) e) || decide (bad2 0 (tags2 18) e) || valid 0 (tags2 18) e (row e))=true := @packed_checked18_0
  have checked18_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 18) e) || decide (bad2 1 (tags2 18) e) || valid 1 (tags2 18) e (row e))=true := @packed_checked18_1
  have checked18_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 18) e) || decide (bad2 2 (tags2 18) e) || valid 2 (tags2 18) e (row e))=true := @packed_checked18_2
  have checked18_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 18) e) || decide (bad2 3 (tags2 18) e) || valid 3 (tags2 18) e (row e))=true := @packed_checked18_3
  have checked19_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 19) e) || decide (bad2 0 (tags2 19) e) || valid 0 (tags2 19) e (row e))=true := @packed_checked19_0
  have checked19_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 19) e) || decide (bad2 1 (tags2 19) e) || valid 1 (tags2 19) e (row e))=true := @packed_checked19_1
  have checked19_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 19) e) || decide (bad2 2 (tags2 19) e) || valid 2 (tags2 19) e (row e))=true := @packed_checked19_2
  have checked19_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 19) e) || decide (bad2 3 (tags2 19) e) || valid 3 (tags2 19) e (row e))=true := @packed_checked19_3
  have checked20_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 20) e) || decide (bad2 0 (tags2 20) e) || valid 0 (tags2 20) e (row e))=true := @packed_checked20_0
  have checked20_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 20) e) || decide (bad2 1 (tags2 20) e) || valid 1 (tags2 20) e (row e))=true := @packed_checked20_1
  have checked20_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 20) e) || decide (bad2 2 (tags2 20) e) || valid 2 (tags2 20) e (row e))=true := @packed_checked20_2
  have checked20_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 20) e) || decide (bad2 3 (tags2 20) e) || valid 3 (tags2 20) e (row e))=true := @packed_checked20_3
  have checked21_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 21) e) || decide (bad2 0 (tags2 21) e) || valid 0 (tags2 21) e (row e))=true := @packed_checked21_0
  have checked21_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 21) e) || decide (bad2 1 (tags2 21) e) || valid 1 (tags2 21) e (row e))=true := @packed_checked21_1
  have checked21_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 21) e) || decide (bad2 2 (tags2 21) e) || valid 2 (tags2 21) e (row e))=true := @packed_checked21_2
  have checked21_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 21) e) || decide (bad2 3 (tags2 21) e) || valid 3 (tags2 21) e (row e))=true := @packed_checked21_3
  have checked22_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 22) e) || decide (bad2 0 (tags2 22) e) || valid 0 (tags2 22) e (row e))=true := @packed_checked22_0
  have checked22_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 22) e) || decide (bad2 1 (tags2 22) e) || valid 1 (tags2 22) e (row e))=true := @packed_checked22_1
  have checked22_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 22) e) || decide (bad2 2 (tags2 22) e) || valid 2 (tags2 22) e (row e))=true := @packed_checked22_2
  have checked22_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 22) e) || decide (bad2 3 (tags2 22) e) || valid 3 (tags2 22) e (row e))=true := @packed_checked22_3
  have checked23_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 23) e) || decide (bad2 0 (tags2 23) e) || valid 0 (tags2 23) e (row e))=true := @packed_checked23_0
  have checked23_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 23) e) || decide (bad2 1 (tags2 23) e) || valid 1 (tags2 23) e (row e))=true := @packed_checked23_1
  have checked23_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 23) e) || decide (bad2 2 (tags2 23) e) || valid 2 (tags2 23) e (row e))=true := @packed_checked23_2
  have checked23_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 23) e) || decide (bad2 3 (tags2 23) e) || valid 3 (tags2 23) e (row e))=true := @packed_checked23_3
  have checked24_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 24) e) || decide (bad2 0 (tags2 24) e) || valid 0 (tags2 24) e (row e))=true := @packed_checked24_0
  have checked24_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 24) e) || decide (bad2 1 (tags2 24) e) || valid 1 (tags2 24) e (row e))=true := @packed_checked24_1
  have checked24_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 24) e) || decide (bad2 2 (tags2 24) e) || valid 2 (tags2 24) e (row e))=true := @packed_checked24_2
  have checked24_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 24) e) || decide (bad2 3 (tags2 24) e) || valid 3 (tags2 24) e (row e))=true := @packed_checked24_3
  have checked25_0 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 25) e) || decide (bad2 0 (tags2 25) e) || valid 0 (tags2 25) e (row e))=true := @packed_checked25_0
  have checked25_1 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 25) e) || decide (bad2 1 (tags2 25) e) || valid 1 (tags2 25) e (row e))=true := @packed_checked25_1
  have checked25_2 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 25) e) || decide (bad2 2 (tags2 25) e) || valid 2 (tags2 25) e (row e))=true := @packed_checked25_2
  have checked25_3 : ∃ row:Nat→Nat, (List.range 64).all (fun e=> !(triFree e && feasible (tags2 25) e) || decide (bad2 3 (tags2 25) e) || valid 3 (tags2 25) e (row e))=true := @packed_checked25_3
  have cover2 (k:Fin 4) (l:List Nat) (e:Fin 64) (hl:l∈gen2 8 0) (ht:adm2 l=true)
      (htri:triFree e.val=true) (hf:feasible l e.val=true): (∃ n,valid k l e.val n=true)∨bad2 k l e.val:=by
    obtain ⟨a,ha⟩:=tags2_complete l hl ht
    subst l
    have hh:∃ row:Nat→Nat,(List.range 64).all (fun e=> !(triFree e && feasible (tags2 a) e) || decide (bad2 k (tags2 a) e) || valid k (tags2 a) e (row e))=true:=by
      fin_cases a <;> fin_cases k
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
      · exact checked8_0
      · exact checked8_1
      · exact checked8_2
      · exact checked8_3
      · exact checked9_0
      · exact checked9_1
      · exact checked9_2
      · exact checked9_3
      · exact checked10_0
      · exact checked10_1
      · exact checked10_2
      · exact checked10_3
      · exact checked11_0
      · exact checked11_1
      · exact checked11_2
      · exact checked11_3
      · exact checked12_0
      · exact checked12_1
      · exact checked12_2
      · exact checked12_3
      · exact checked13_0
      · exact checked13_1
      · exact checked13_2
      · exact checked13_3
      · exact checked14_0
      · exact checked14_1
      · exact checked14_2
      · exact checked14_3
      · exact checked15_0
      · exact checked15_1
      · exact checked15_2
      · exact checked15_3
      · exact checked16_0
      · exact checked16_1
      · exact checked16_2
      · exact checked16_3
      · exact checked17_0
      · exact checked17_1
      · exact checked17_2
      · exact checked17_3
      · exact checked18_0
      · exact checked18_1
      · exact checked18_2
      · exact checked18_3
      · exact checked19_0
      · exact checked19_1
      · exact checked19_2
      · exact checked19_3
      · exact checked20_0
      · exact checked20_1
      · exact checked20_2
      · exact checked20_3
      · exact checked21_0
      · exact checked21_1
      · exact checked21_2
      · exact checked21_3
      · exact checked22_0
      · exact checked22_1
      · exact checked22_2
      · exact checked22_3
      · exact checked23_0
      · exact checked23_1
      · exact checked23_2
      · exact checked23_3
      · exact checked24_0
      · exact checked24_1
      · exact checked24_2
      · exact checked24_3
      · exact checked25_0
      · exact checked25_1
      · exact checked25_2
      · exact checked25_3
    obtain ⟨row,hr⟩:=hh
    have h:=List.all_eq_true.mp hr e.val (List.mem_range.mpr e.isLt)
    by_cases hb:bad2 k (tags2 a) e.val
    · exact Or.inr hb
    · exact Or.inl ⟨_,by simpa [htri,hf,hb] using h⟩
  exact @cover2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_two_two :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let tag6 (p:Fin 6→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
  let edge (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23):Nat:=
    tag6 ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 2) (x 3))]
  let low2 (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 4↪Fin 23):Prop :=
    (∀ i,x i∉S) ∧ ∀ i:Fin 4,(S.filter (C.Adj (x i))).card=(if i.val<2 then 1 else 2)
  let obstruction (k:Fin 4) (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 4↪Fin 23):Prop :=
    k.val<2 ∧ ((∃ i j:Fin 4,i≠j ∧ ∃ u∈S,C.Adj (x i) u ∧ C.Adj (x j) u) ∨
      (k.val=1 ∧ edge C x=30))
  ∀ (k:Fin 4) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤8)
    (S:Finset (Fin 23)) (hS:S.card=8) (hi:C.IsIndepSet (S:Set (Fin 23)))
    (x:Fin 4↪Fin 23) (hlo:low2 C S x), targetGraph k ⊑ Cᶜ ∨ obstruction k C S x := by
  intro targetMask targetGraph tag6 edge low2 obstruction
  let weight (l:List Nat) (i:Nat):Nat:=(l.filter fun a=>a.testBit i).length
  let shared (l:List Nat) (i j:Nat):Bool:=l.any fun a=>a.testBit i && a.testBit j
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let triFree (e:Nat):Bool:=!(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) && !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) && !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3)
  let feasible (l:List Nat) (e:Nat):Bool:=(List.range 4).all fun i=>(List.range 4).all fun j=>
    !(decide (i<j) && eadj e i j) || !(shared l i j)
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
  let code (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23) (u:Fin 23):Nat:=tag fun i=>decide (C.Adj (x i) u)
  let cap2 (l:List Nat):Bool :=
    (List.range 4).all fun i=>decide (weight l i ≤ (if i<2 then 1 else 2))
  let gen2 : Nat → Nat → List (List Nat) :=
    Nat.rec (motive:=fun _=>Nat→List (List Nat)) (fun _=>[[]])
      (fun _ prev lo=>((List.range 16).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((prev a).map (List.cons a)).filter cap2)
  let adm2 (l:List Nat):Bool :=
    decide (weight l 0=1 ∧ weight l 1=1 ∧ weight l 2=2 ∧ weight l 3=2) && !(shared l 0 1)
  let overlap (l:List Nat):Bool :=
    (List.range 4).any fun i => (List.range 4).any fun j=>decide (i<j) && shared l i j
  let bad2 (k:Fin 4) (l:List Nat) (e:Nat):Prop :=
    k.val<2 ∧ (overlap l=true ∨ (k.val=1 ∧ e=30))
  letI inst_bad2 (k:Fin 4) (l:List Nat) (e:Nat):Decidable (bad2 k l e):=by unfold bad2;infer_instance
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
  have gen2_complete : ∀ (l:List Nat) (lo:Nat)
      (hs:l.Pairwise (·≤·)) (hr:∀ a∈l,lo≤a ∧ a<16) (hw:cap2 l=true), l∈gen2 l.length lo := @packed_gen2_complete
  have cover2 : ∀ (k:Fin 4) (l:List Nat) (e:Fin 64) (hl:l∈gen2 8 0) (ht:adm2 l=true)
      (htri:triFree e.val=true) (hf:feasible l e.val=true), (∃ n,valid k l e.val n=true)∨bad2 k l e.val := @packed_cover2
  have two_two (k:Fin 4) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤8)
      (S:Finset (Fin 23)) (hS:S.card=8) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (x:Fin 4↪Fin 23) (hlo:low2 C S x):
      targetGraph k ⊑ Cᶜ ∨ obstruction k C S x := by
    classical
    obtain ⟨hx,hd⟩:=hlo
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
    have hrow (j:Fin 4):weight m j.val≤(if j.val<2 then 1 else 2):=by rw [hw,hd j]
    have hcap:cap2 m=true:=by
      unfold cap2
      apply List.all_eq_true.mpr
      intro i hi'
      exact decide_eq_true (hrow ⟨i,List.mem_range.mp hi'⟩)
    have hgen:=gen2_complete m 0 hms hmr hcap
    rw [hml] at hgen
    have shared_iff (i j:Fin 4):shared m i.val j.val=true ↔ ∃ u∈S,C.Adj (x i) u ∧ C.Adj (x j) u:=by
      unfold shared
      rw [List.any_eq_true]
      constructor
      · rintro ⟨a,ha,hb⟩
        obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ha
        simp only [Bool.and_eq_true] at hb
        have hh:=hb
        exact ⟨u,(hs u).mp hu,of_decide_eq_true ((tag_bit (fun q=>decide (C.Adj (x q) u)) i).symm.trans hh.1),of_decide_eq_true ((tag_bit (fun q=>decide (C.Adj (x q) u)) j).symm.trans hh.2)⟩
      · rintro ⟨u,hu,ha,hb⟩
        refine ⟨code C x u,List.mem_map.mpr ⟨u,(hs u).mpr hu,rfl⟩,?_⟩
        simp only [Bool.and_eq_true]
        exact ⟨(tag_bit (fun q=>decide (C.Adj (x q) u)) i).trans (decide_eq_true ha),(tag_bit (fun q=>decide (C.Adj (x q) u)) j).trans (decide_eq_true hb)⟩
    have hdis (i j:Fin 4) (hne:i≠j) (hdi:(S.filter (C.Adj (x i))).card=1) (hdj:(S.filter (C.Adj (x j))).card=1): shared m i.val j.val=false:=by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨u,hu,ha,hb⟩:=(shared_iff i j).mp h
      obtain ⟨v,hv⟩:=card_eq_one.mp hdi
      obtain ⟨w,hw'⟩:=card_eq_one.mp hdj
      have hvu:u=v:=by have h':u∈S.filter (C.Adj (x i)):=mem_filter.mpr ⟨hu,ha⟩;simpa [hv] using h'
      have hwu:u=w:=by have h':u∈S.filter (C.Adj (x j)):=mem_filter.mpr ⟨hu,hb⟩;simpa [hw'] using h'
      exact (singleton_distinct C ht hα S hS hi (x i) (x j) v w (hx i) (hx j) (x.injective.ne hne) hv hw') (hvu.symm.trans hwu)
    have htags:adm2 m=true:=by
      unfold adm2
      have h0:weight m 0=1:=(hw 0).trans (hd 0)
      have h1:weight m 1=1:=(hw 1).trans (hd 1)
      have h2:weight m 2=2:=(hw 2).trans (hd 2)
      have h3:weight m 3=2:=(hw 3).trans (hd 3)
      have h01:=hdis 0 1 (by decide) (hd 0) (hd 1)
      change shared m 0 1=false at h01
      simp [h0,h1,h2,h3,h01]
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
    rcases cover2 k m e hgen htags htri hfeas with ⟨n,hf⟩|hb
    · exact Or.inl (valid_graph k C S hi x hx l hl hn (fun u hu=>(hs u).mp hu) m rfl n hf)
    · right
      refine ⟨hb.1,?_⟩
      rcases hb.2 with h|h
      · left
        unfold overlap at h
        obtain ⟨i,hi',hj⟩:=List.any_eq_true.mp h
        obtain ⟨j,hj',hh⟩:=List.any_eq_true.mp hj
        simp only [Bool.and_eq_true] at hh
        obtain ⟨hij,hsh⟩:=hh
        let a:Fin 4:=⟨i,List.mem_range.mp hi'⟩
        let b:Fin 4:=⟨j,List.mem_range.mp hj'⟩
        exact ⟨a,b,fun he=>ne_of_lt (of_decide_eq_true hij) (congrArg Fin.val he),(shared_iff a b).mp hsh⟩
      · exact Or.inr h
  exact @two_two
def H1 : Prop :=
  ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤8) →
    (∃ S : Finset (Fin 23), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 23))) →
    (∀ S : Finset (Fin 23), S.card=8 → C.IsIndepSet (S : Set (Fin 23)) → (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=1)).card≤3) →
    (∀ S : Finset (Fin 23), S.card=8 → C.IsIndepSet (S : Set (Fin 23)) →
      ∀ x : Fin 4 ↪ Fin 23, (∀ i,x i∉S) → (∀ i:Fin 4,i.val<3→(S.filter (C.Adj (x i))).card=1) → (S.filter (C.Adj (x 3))).card=2 →
      (let sh (i:Fin 3):Prop:=∃ u∈S,C.Adj (x (Fin.castAdd 1 i)) u ∧ C.Adj (x 3) u
       m.val<2 ∧ ((∃ i j:Fin 3,i≠j ∧ C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j)) ∧ sh i ∧ sh j)∨
         (∃ i j k:Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ C.Adj (x 3) (x (Fin.castAdd 1 i)) ∧ C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j)) ∧ C.Adj (x (Fin.castAdd 1 j)) (x (Fin.castAdd 1 k)) ∧ sh k)))) →
    (∀ S : Finset (Fin 23), S.card=8 → C.IsIndepSet (S : Set (Fin 23)) →
      ∀ x : Fin 4 ↪ Fin 23, (∀ i,x i∉S) → (∀ i : Fin 4,(S.filter (C.Adj (x i))).card=(if i.val<2 then 1 else 2)) → False) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

/-- Some such set exists; all four-attachment profiles must retain the local obstruction. -/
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
    (∃ S : Finset (Fin 23), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      ∃ x : Fin 4 ↪ Fin 23,(∀ i,x i∉S) ∧ (∀ i : Fin 4,(S.filter (C.Adj (x i))).card=(if i.val<2 then 1 else 2))) →
    (∀ S : Finset (Fin 23), S.card=8 → C.IsIndepSet (S : Set (Fin 23)) →
      ∀ x : Fin 4 ↪ Fin 23, (∀ i,x i∉S) → (∀ i : Fin 4,(S.filter (C.Adj (x i))).card=(if i.val<2 then 1 else 2)) → m.val<2 ∧ ((∃ i j : Fin 4,i≠j ∧ ∃ u∈S,C.Adj (x i) u ∧ C.Adj (x j) u) ∨
      (m.val=1 ∧ C.Adj (x 0) (x 2) ∧ C.Adj (x 0) (x 3) ∧ C.Adj (x 1) (x 2) ∧ C.Adj (x 1) (x 3)))) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let pairBit (i j:Nat):Nat:=if min i j=0 then max i j-1 else if min i j=1 then max i j+1 else 5
  let eadj (e i j:Nat):Bool:=e.testBit (pairBit i j)
  let tag6 (p:Fin 6→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)
  let edge (C:SimpleGraph (Fin 23)) (x:Fin 4↪Fin 23):Nat:=
    tag6 ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 2) (x 3))]
  let low2 (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 4↪Fin 23):Prop :=
    (∀ i,x i∉S) ∧ ∀ i:Fin 4,(S.filter (C.Adj (x i))).card=(if i.val<2 then 1 else 2)
  let obstruction (k:Fin 4) (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (x:Fin 4↪Fin 23):Prop :=
    k.val<2 ∧ ((∃ i j:Fin 4,i≠j ∧ ∃ u∈S,C.Adj (x i) u ∧ C.Adj (x j) u) ∨
      (k.val=1 ∧ edge C x=30))
  classical
  intro h1 h2 m C ht hα he hcount hbad
  change targetGraph m ⊑ Cᶜ
  by_contra hNo
  by_cases h : ∃ S : Finset (Fin 23), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      ∃ x : Fin 4 ↪ Fin 23, low2 C S x
  · apply hNo
    apply h2 m C ht hα he hcount hbad h
    intro S hS hi x hx hd
    have hb:= (packed_two_two m C ht hα S hS hi x ⟨hx,hd⟩).resolve_left hNo
    refine ⟨hb.1,?_⟩
    rcases hb.2 with ho|⟨hm,hedge⟩
    · exact Or.inl ho
    · right
      have adj (i j:Fin 4) (hn:i≠j) (h: eadj 30 i.val j.val=true):C.Adj (x i) (x j):= by
        have hh:=packed_edge_bit C x i j hn
        change eadj (edge C x) i.val j.val=decide (C.Adj (x i) (x j)) at hh
        change edge C x=30 at hedge
        rw [hedge,h] at hh
        exact of_decide_eq_true hh.symm
      exact ⟨hm,adj 0 2 (by decide) (by decide),adj 0 3 (by decide) (by decide),adj 1 2 (by decide) (by decide),adj 1 3 (by decide) (by decide)⟩
  · exact hNo (h1 m C ht hα he hcount hbad (fun S hS hi x hx hd=>h ⟨S,hS,hi,x,hx,hd⟩))
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
