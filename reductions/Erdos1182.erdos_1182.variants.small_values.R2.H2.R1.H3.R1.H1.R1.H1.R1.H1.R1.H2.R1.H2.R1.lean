import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Three low attachments in a hypothetical obstruction form a six-cycle.
Exchange its two independent sides. The other ten vertices must each
have at least three neighbors in the five common vertices, which forces
them to be independent, a contradiction. -/
open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

set_option maxHeartbeats 3000000 in
theorem cycle_form (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (hS : S.card=8) (hi : C.IsIndepSet (S : Set (Fin 21)))
    (x : Fin 3 ↪ Fin 21) (hx : ∀ i,x i∉S)
    (hd : ∀ i, (S.filter (C.Adj (x i))).card≤2)
    (hNo : ¬ ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ) :
    ∃ a : Fin 3 ↪ Fin 21, (∀ i,a i∈S) ∧
      (∀ i j,C.Adj (x i) (a j) ↔ i≠j) ∧
      (∀ i j,¬C.Adj (x i) (x j)) ∧
      (∀ u∈S, (∃ i,C.Adj (x i) u) → ∃ j,a j=u) := by
  classical
  let c := ((fun (C : SimpleGraph (Fin 21)) (x : Fin 3 ↪ Fin 21) (u : Fin 21) => (fun (p : Fin 3 → Bool) => (if p 0 then (1:Nat) else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)) fun i=>decide (C.Adj (x i) u)) C x)
  let l := S.toList.mergeSort (fun a b=>decide (c a≤c b))
  let m := l.map c
  have hp : l.Perm S.toList := List.mergeSort_perm _ _
  have hl : l.length=8 := hp.length_eq.trans (by simp [hS])
  have hn : l.Nodup := hp.nodup_iff.mpr S.nodup_toList
  have hs (u : Fin 21) : u∈l ↔ u∈S := hp.mem_iff.trans Finset.mem_toList
  have hml : m.length=8 := by simp [m,hl]
  have hms : m.Pairwise (·≤·) := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_mergeSort
      (le := fun a b : Fin 21=>decide (c a≤c b))
      (fun a b c hab hbc=>decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b=>by rcases le_total (c a) (c b) with h|h <;> simp [h]) _).imp
    exact fun h=>of_decide_eq_true h
  have hmr : ∀ a∈m, 0≤a ∧ a<8 := by
    intro a ha
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
    exact ⟨Nat.zero_le _,tag_bound (fun i=>decide (C.Adj (x i) v))⟩
  have hlow : (fun (l : List Nat) => (List.range 3).all fun i=>decide ((l.filter fun a=>a.testBit i).length≤2)) m=true := by
    dsimp only
    apply List.all_eq_true.mpr
    intro i hi
    have hil := List.mem_range.mp hi
    let j : Fin 3 := ⟨i,hil⟩
    apply decide_eq_true
    change (m.filter (fun a=>a.testBit j.val)).length≤2
    rw [show m=l.map c from rfl,List.filter_map,List.length_map]
    have he : (fun a=> ((fun (C : SimpleGraph (Fin 21)) (x : Fin 3 ↪ Fin 21) (u : Fin 21) => (fun (p : Fin 3 → Bool) => (if p 0 then (1:Nat) else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)) fun i=>decide (C.Adj (x i) u)) C x a).testBit j.val) = (fun a=>decide (C.Adj (x j) a)) := by
      funext a; exact tag_bit (fun i=>decide (C.Adj (x i) a)) j
    change (l.filter (fun a=> ((fun (C : SimpleGraph (Fin 21)) (x : Fin 3 ↪ Fin 21) (u : Fin 21) => (fun (p : Fin 3 → Bool) => (if p 0 then (1:Nat) else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)) fun i=>decide (C.Adj (x i) u)) C x a).testBit j.val)).length≤2
    rw [he,(hp.filter _).length_eq,list_card]
    exact hd j
  let e : Fin 7 := ⟨(fun (C : SimpleGraph (Fin 21)) (x : Fin 3 ↪ Fin 21) => (fun (p : Fin 3 → Bool) => (if p 0 then (1:Nat) else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)) ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 1) (x 2))]) C x,edge_bound C ht x⟩
  have heq : e.val=(fun (C : SimpleGraph (Fin 21)) (x : Fin 3 ↪ Fin 21) => (fun (p : Fin 3 → Bool) => (if p 0 then (1:Nat) else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)) ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 1) (x 2))]) C x := rfl
  have hfeas : (fun (l : List Nat) (e : Nat) => (List.range 3).all fun i=> (List.range 3).all fun j=> !(decide (i < j) && e.testBit ((fun (i j : Nat)=>max i j*(max i j-1)/2+min i j) i j)) || l.all (fun a=> !(a.testBit i && a.testBit j))) m e.val=true := by
    dsimp only
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    by_cases hij : i<j
    · by_cases hb : e.val.testBit ((fun (i j : Nat)=>max i j*(max i j-1)/2+min i j) i j)=true
      · simp only [hij,decide_true,Bool.true_and,hb,Bool.not_true,Bool.false_or]
        apply List.all_eq_true.mpr
        intro a ha
        obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ha
        let a : Fin 3 := ⟨i,List.mem_range.mp hi⟩
        let b : Fin 3 := ⟨j,List.mem_range.mp hj⟩
        have hne : a≠b := fun h=>Nat.ne_of_lt hij (congrArg Fin.val h)
        have hbit := edge_bit C x a b hne
        change e.val.testBit ((fun (i j : Nat)=>max i j*(max i j-1)/2+min i j) i j)=decide (C.Adj (x a) (x b)) at hbit
        have hab : C.Adj (x a) (x b) := of_decide_eq_true (hbit.symm.trans hb)
        have haBit : ((fun (C : SimpleGraph (Fin 21)) (x : Fin 3 ↪ Fin 21) (u : Fin 21) => (fun (p : Fin 3 → Bool) => (if p 0 then (1:Nat) else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)) fun i=>decide (C.Adj (x i) u)) C x u).testBit i=decide (C.Adj (x a) u) := tag_bit (fun i=>decide (C.Adj (x i) u)) a
        have hbBit : ((fun (C : SimpleGraph (Fin 21)) (x : Fin 3 ↪ Fin 21) (u : Fin 21) => (fun (p : Fin 3 → Bool) => (if p 0 then (1:Nat) else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)) fun i=>decide (C.Adj (x i) u)) C x u).testBit j=decide (C.Adj (x b) u) := tag_bit (fun i=>decide (C.Adj (x i) u)) b
        rw [haBit,hbBit]
        by_cases hA : C.Adj (x a) u
        · have hB : ¬ C.Adj (x b) u := fun hB=>(C.isIndepSet_neighborSet_of_triangleFree ht u)
            hA.symm hB.symm (x.injective.ne hne) hab
          simp [hB]
        · simp [hA]
      · have hbf : e.val.testBit ((fun (i j : Nat)=>max i j*(max i j-1)/2+min i j) i j)=false := Bool.eq_false_iff.mpr hb
        simp [hbf]
    · simp [hij]
  have hexc : (fun (l : List Nat) (e : Nat) => l=[0,0,0,0,0,3,5,6] ∧ e=0) m e.val := by
    by_contra hnex
    obtain ⟨f,hv⟩ := finite_cert m e hml hms hmr hlow hfeas hnex
    exact hNo (valid_graph C S hi x hx l hl hn (fun u hu=>(hs u).mp hu) m rfl f hv)
  have hm : m=[0,0,0,0,0,3,5,6]:=hexc.1
  let k (i:Fin 3):Fin 8 := ⟨7-i.val,by omega⟩
  let af (i:Fin 3):Fin 21 := l[(k i).val]'(by omega)
  have aki : Function.Injective af := by
    intro i j hh
    have hh' := hn.getElem_inj_iff.mp hh
    apply Fin.ext
    change 7-i.val=7-j.val at hh'
    omega
  let a:Fin 3 ↪ Fin 21:=⟨af,aki⟩
  have haS (i:Fin 3):a i∈S := (hs _).mp (List.getElem_mem _)
  have htag (j:Fin 3): c (a j)=([0,0,0,0,0,3,5,6]:List Nat)[(k j).val]! := by
    calc
      c (a j)=m[(k j).val]! := by
        rw [getElem!_pos _ _ (by omega)]
        change c (a j)=(l.map c)[(k j).val]'(by simp [hl])
        rw [List.getElem_map]
        rfl
      _ = _ := congrArg (fun z:List Nat=>z[(k j).val]!) hm
  have hcross (i j:Fin 3): C.Adj (x i) (a j) ↔ i≠j := by
    have hb := tag_bit (fun i=>decide (C.Adj (x i) (a j))) i
    change (c (a j)).testBit i.val=decide (C.Adj (x i) (a j)) at hb
    rw [htag] at hb
    have hall : ∀ i j:Fin 3, (([0,0,0,0,0,3,5,6]:List Nat)[7-j.val]!).testBit i.val=decide (i≠j) := by decide
    have hnum : (([0,0,0,0,0,3,5,6]:List Nat)[(k j).val]!).testBit i.val=decide (i≠j) := hall i j
    have he := hb.symm.trans hnum
    constructor
    · intro h; simp [h] at he; exact he
    · intro h; simp [h] at he; exact he
  have hxx (i j:Fin 3): ¬C.Adj (x i) (x j) := by
    by_cases hij:i=j
    · subst j;exact C.loopless.irrefl _
    · have hb := edge_bit C x i j hij
      change e.val.testBit _=decide (C.Adj (x i) (x j)) at hb
      rw [hexc.2] at hb
      exact of_decide_eq_false (by simpa using hb.symm)
  refine ⟨a,haS,hcross,hxx,?_⟩
  intro u hu ⟨i,hi'⟩
  obtain ⟨j,hj,he⟩:=List.mem_iff_getElem.mp ((hs u).mpr hu)
  have hcc : c u ≠0 := by
    intro hh
    have hb:=tag_bit (fun k=>decide (C.Adj (x k) u)) i
    change (c u).testBit i.val=decide (C.Adj (x i) u) at hb
    simp [hh,hi'] at hb
  have hmlj : j < m.length:=by omega
  have htj : m[j]! = c u := by
    rw [show m=l.map c from rfl,getElem!_pos _ _ (by simp [hl];omega),List.getElem_map,he]
  have hj5 : 5≤j := by
    by_contra! h
    have hj0: ([0,0,0,0,0,3,5,6]:List Nat)[j]! =0 := by interval_cases j <;> rfl
    have hh : m[j]! = ([0,0,0,0,0,3,5,6]:List Nat)[j]! := congrArg (fun z:List Nat=>z[j]!) hm
    rw [htj,hj0] at hh
    exact hcc hh
  refine ⟨⟨7-j,by omega⟩,?_⟩
  have hjk : (k ⟨7-j,by omega⟩).val=j := by dsimp [k]; omega
  change l[(k ⟨7-j,by omega⟩).val]'_=u
  have h1 : l[(k ⟨7-j,by omega⟩).val]! = l[j]! := congrArg (fun z:Nat=>l[z]!) hjk
  calc
    _ = l[(k ⟨7-j,by omega⟩).val]! := (getElem!_pos _ _ (by omega)).symm
    _ = l[j]! := h1
    _ = l[j] := getElem!_pos l j hj
    _ = u := he




set_option maxHeartbeats 3000000 in

theorem high_outside (C:SimpleGraph (Fin 21))
    (hlo:∀ S:Finset (Fin 21), S.card=8→ C.IsIndepSet (S:Set (Fin 21))→
      ((univ\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card≤3)
    (S:Finset (Fin 21)) (hS:S.card=8) (hI:C.IsIndepSet (S:Set (Fin 21)))
    (x:Fin 3 ↪ Fin 21) (hx:∀ i,x i∉S)
    (hxl:∀ i,(S.filter (C.Adj (x i))).card≤2)
    (w:Fin 21) (hw:w∉S) (hwn:∀ i,w≠x i) : 3≤(S.filter (C.Adj w)).card := by
  classical
  by_contra! h
  let L:Finset (Fin 21):=univ.image x
  have hL:L.card=3:=by simp [L,card_image_of_injective _ x.injective]
  have hnot:w∉L:=by
    intro hh
    obtain ⟨i,_,hi⟩:=mem_image.mp hh
    exact hwn i hi.symm
  have hsub:insert w L⊆(univ\S).filter (fun u=>(S.filter (C.Adj u)).card≤2):=by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hw⟩,by omega⟩
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hz
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx i⟩,hxl i⟩
  have hcard:=card_le_card hsub
  rw [card_insert_of_notMem hnot,hL] at hcard
  have hh:=hlo S hS hI
  omega

set_option maxHeartbeats 3000000 in
theorem cycle_swap_impossible (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (ha:∀ S:Finset (Fin 21), C.IsIndepSet (S:Set (Fin 21))→S.card≤8)
    (hlo:∀ S:Finset (Fin 21), S.card=8→ C.IsIndepSet (S:Set (Fin 21))→
      ((univ\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card≤3)
    (hgate:∀ (S:Finset (Fin 21)) (x:Fin 3 ↪ Fin 21), S.card=8→C.IsIndepSet (S:Set (Fin 21))→
      (∀ i,x i∉S)→
      (1≤(S.filter (C.Adj (x 0))).card ∧ (S.filter (C.Adj (x 0))).card≤2)→
      (1≤(S.filter (C.Adj (x 1))).card ∧ (S.filter (C.Adj (x 1))).card≤2)→
      (S.filter (C.Adj (x 2))).card=3→
      2≤(S.filter (fun u=>C.Adj (x 0) u∨C.Adj (x 1) u)).card→
      ¬(C.Adj (x 0) (x 2) ∧ C.Adj (x 1) (x 2))→
      ((S.filter (C.Adj (x 0))).card=1 ∨ (S.filter (C.Adj (x 1))).card=1 ∨
       (S.filter (fun u=>C.Adj (x 0) u∧C.Adj (x 1) u)).card=0 ∨
       2≤(S.filter (fun u=>C.Adj (x 2) u∧¬C.Adj (x 0) u∧¬C.Adj (x 1) u)).card)→False)
    (S:Finset (Fin 21)) (hS:S.card=8) (hI:C.IsIndepSet (S:Set (Fin 21)))
    (x a:Fin 3 ↪ Fin 21) (hx:∀ i,x i∉S) (haS:∀ i,a i∈S)
    (hcross:∀ i j,C.Adj (x i) (a j) ↔ i≠j)
    (hxx:∀ i j,¬C.Adj (x i) (x j))
    (hcover:∀ u∈S,(∃ i,C.Adj (x i) u)→∃ j,a j=u)
    (hxl:∀ i,(S.filter (C.Adj (x i))).card≤2) : False := by
  classical
  let A:Finset (Fin 21):=univ.image a
  let L:Finset (Fin 21):=univ.image x
  let B:=S\A
  let U:=B∪L
  let D:Finset (Fin 21):=univ\(S∪L)
  have hAc:A.card=3:=by simp [A,card_image_of_injective _ a.injective]
  have hLc:L.card=3:=by simp [L,card_image_of_injective _ x.injective]
  have hAS:A⊆S:=by
    intro v hv
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    exact haS i
  have hLS:Disjoint L S:=by
    apply Finset.disjoint_left.mpr
    intro v hv hs
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    exact hx i hs
  have hBc:B.card=5:=by rw [show B=S\A from rfl,card_sdiff_of_subset hAS,hS,hAc]
  have hBL:Disjoint B L:=hLS.symm.mono_left sdiff_subset
  have hUc:U.card=8:=by rw [show U=B∪L from rfl,card_union_of_disjoint hBL,hBc,hLc]
  have hDc:D.card=10:=by
    rw [show D=univ\(S∪L) from rfl,card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hLS.symm,hS,hLc]
    decide
  have hnoB (i:Fin 3) (w:Fin 21) (hw:w∈B):¬C.Adj (x i) w:=by
    intro hh
    obtain ⟨j,hj⟩:=hcover w (mem_sdiff.mp hw).1 ⟨i,hh⟩
    exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨j,mem_univ _,hj⟩)
  have hUI:C.IsIndepSet (U:Set (Fin 21)):=by
    intro u hu v hv hne had
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · exact hI (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 hne had
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hv
      exact hnoB i u hu had.symm
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      exact hnoB i v hv had
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      obtain ⟨j,_,rfl⟩:=mem_image.mp hv
      exact hxx i j had
  have haNot (i:Fin 3):a i∉U:=by
    intro hh
    rcases mem_union.mp hh with hh|hh
    · exact (mem_sdiff.mp hh).2 (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    · exact Finset.disjoint_left.mp hLS hh (haS i)
  have halow (i:Fin 3):(U.filter (C.Adj (a i))).card≤2:=by
    have hsub:U.filter (C.Adj (a i))⊆(univ.erase i).image x:=by
      intro v hv
      obtain ⟨hv,had⟩:=mem_filter.mp hv
      rcases mem_union.mp hv with hv|hv
      · exact (hI (haS i) (mem_sdiff.mp hv).1 had.ne had).elim
      · obtain ⟨j,_,rfl⟩:=mem_image.mp hv
        exact mem_image.mpr ⟨j,mem_erase.mpr ⟨(hcross j i).mp had.symm,mem_univ _⟩,rfl⟩
    have hh:=card_le_card hsub
    rw [card_image_of_injective _ x.injective,card_erase_of_mem (mem_univ _)] at hh
    simpa using hh
  have highB (w:Fin 21) (hw:w∈D) : 3≤(B.filter (C.Adj w)).card:=by
    have hwS:w∉S:=fun h=>(mem_sdiff.mp hw).2 (mem_union_left _ h)
    have hwL:w∉L:=fun h=>(mem_sdiff.mp hw).2 (mem_union_right _ h)
    have hwU:w∉U:=by
      intro h
      rcases mem_union.mp h with h|h
      · exact hwS (mem_sdiff.mp h).1
      · exact hwL h
    have hws:=high_outside C hlo S hS hI x hx hxl w hwS
      (fun i h=>hwL (mem_image.mpr ⟨i,mem_univ _,h.symm⟩))
    have hwu:=high_outside C hlo U hUc hUI a haNot halow w hwU
      (fun i h=>hwS (h ▸ haS i))
    let b:=(B.filter (C.Adj w)).card
    let p:=(A.filter (C.Adj w)).card
    let q:=(L.filter (C.Adj w)).card
    have hSsplit:S.filter (C.Adj w)=(B.filter (C.Adj w))∪(A.filter (C.Adj w)):=by
      rw [←filter_union,show B∪A=S from sdiff_union_of_subset hAS]
    have hUsplit:U.filter (C.Adj w)=(B.filter (C.Adj w))∪(L.filter (C.Adj w)):=by
      rw [←filter_union]
    have hBA:Disjoint B A:=sdiff_disjoint
    rw [hSsplit,card_union_of_disjoint (hBA.mono (filter_subset _ _) (filter_subset _ _))] at hws
    rw [hUsplit,card_union_of_disjoint (hBL.mono (filter_subset _ _) (filter_subset _ _))] at hwu
    change 3≤b+p at hws
    change 3≤b+q at hwu
    by_contra! hb
    change b<3 at hb
    obtain ⟨v,hv⟩:=card_pos.mp (show 0<p by omega)
    obtain ⟨u,hu⟩:=card_pos.mp (show 0<q by omega)
    obtain ⟨j,_,rfl⟩:=mem_image.mp (mem_filter.mp hv).1
    obtain ⟨i,_,rfl⟩:=mem_image.mp (mem_filter.mp hu).1
    have hmatch (i j:Fin 3) (hwi:C.Adj w (x i)) (hwj:C.Adj w (a j)):i=j:=by
      by_contra hn
      exact (C.isIndepSet_neighborSet_of_triangleFree ht w) hwi hwj
        (fun hh=>hx i (hh ▸ haS j)) ((hcross i j).mpr hn)
    have hp1:p≤1:=by
      have hsub:A.filter (C.Adj w)⊆{a i}:=by
        intro z hz
        obtain ⟨k,_,rfl⟩:=mem_image.mp (mem_filter.mp hz).1
        have hh:=hmatch i k (mem_filter.mp hu).2 (mem_filter.mp hz).2
        simp [←hh]
      exact (card_le_card hsub).trans (by simp)
    have hq1:q≤1:=by
      have hsub:L.filter (C.Adj w)⊆{x j}:=by
        intro z hz
        obtain ⟨k,_,rfl⟩:=mem_image.mp (mem_filter.mp hz).1
        have hh:=hmatch k j (mem_filter.mp hz).2 (mem_filter.mp hv).2
        simp [hh]
      exact (card_le_card hsub).trans (by simp)
    have hb2:b=2:=by omega
    have hw3:(S.filter (C.Adj w)).card=3:=by
      rw [hSsplit,card_union_of_disjoint (hBA.mono (filter_subset _ _) (filter_subset _ _))]
      change b+p=3
      omega
    let f:Fin 3→Fin 21:=![x 0,x 1,w]
    have fw0:w≠x 0:=fun h=>hwL (mem_image.mpr ⟨0,mem_univ _,h.symm⟩)
    have fw1:w≠x 1:=fun h=>hwL (mem_image.mpr ⟨1,mem_univ _,h.symm⟩)
    have fx01:x 0≠x 1:=x.injective.ne (by decide)
    have fi:Function.Injective f:=by
      intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (fx01 h).elim
      · exact (fw0 h.symm).elim
      · exact (fx01 h.symm).elim
      · rfl
      · exact (fw1 h.symm).elim
      · exact (fw0 h).elim
      · exact (fw1 h).elim
      · rfl
    let g:Fin 3 ↪ Fin 21:=⟨f,fi⟩
    have hgo:∀ i,g i∉S:=by intro i;fin_cases i <;> simp [g,f,hx,hwS]
    have pos (i:Fin 3):1≤(S.filter (C.Adj (x i))).card:=
      OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.nonempty_eight_attachment C ha S hS hI (x i) (hx i)
    have hpair:2≤(S.filter (fun u=>C.Adj (x 0) u∨C.Adj (x 1) u)).card:=by
      have hh:A⊆S.filter (fun u=>C.Adj (x 0) u∨C.Adj (x 1) u):=by
        intro z hz
        obtain ⟨k,_,rfl⟩:=mem_image.mp hz
        refine mem_filter.mpr ⟨haS k,?_⟩
        by_cases h:k=0
        · exact Or.inr ((hcross 1 k).mpr (by simpa [h]))
        · exact Or.inl ((hcross 0 k).mpr (Ne.symm h))
      have hc:=card_le_card hh
      rw [hAc] at hc;omega
    have hnon:¬(C.Adj (x 0) w∧C.Adj (x 1) w):=by
      intro hh
      have hsub:{x 0,x 1}⊆L.filter (C.Adj w):=by
        simp only [insert_subset_iff,singleton_subset_iff,mem_filter]
        exact ⟨⟨mem_image.mpr ⟨0,mem_univ _,rfl⟩,hh.1.symm⟩,⟨mem_image.mpr ⟨1,mem_univ _,rfl⟩,hh.2.symm⟩⟩
      have hc:=card_le_card hsub
      rw [card_pair fx01] at hc
      change 2≤q at hc;omega
    have hnew:2≤(S.filter (fun u=>C.Adj w u∧¬C.Adj (x 0) u∧¬C.Adj (x 1) u)).card:=by
      have hh:B.filter (C.Adj w)⊆S.filter (fun u=>C.Adj w u∧¬C.Adj (x 0) u∧¬C.Adj (x 1) u):=by
        intro z hz
        obtain ⟨hz,had⟩:=mem_filter.mp hz
        exact mem_filter.mpr ⟨(mem_sdiff.mp hz).1,had,hnoB 0 z hz,hnoB 1 z hz⟩
      have hc:=card_le_card hh
      change b≤_ at hc;omega
    exact hgate S g hS hI hgo ⟨pos 0,hxl 0⟩ ⟨pos 1,hxl 1⟩ hw3 hpair hnon (Or.inr (Or.inr (Or.inr hnew)))
  have hDI:C.IsIndepSet (D:Set (Fin 21)):=by
    intro u hu v hv hn had
    have dis:Disjoint (B.filter (C.Adj u)) (B.filter (C.Adj v)):=by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact (C.isIndepSet_neighborSet_of_triangleFree ht z) (mem_filter.mp hz).2.symm (mem_filter.mp hz').2.symm hn had
    have hc:=card_le_card (union_subset (filter_subset (C.Adj u) B) (filter_subset (C.Adj v) B))
    rw [card_union_of_disjoint dis,hBc] at hc
    have hu':=highB u hu
    have hv':=highB v hv
    omega
  have hh:=ha D hDI
  rw [hDc] at hh
  omega


def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤8) →
    (∃ S : Finset (Fin 21), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∀ S : Finset (Fin 21), S.card=8 → C.IsIndepSet (S : Set (Fin 21)) → ((univ \ S).filter (fun x=>(S.filter (C.Adj x)).card≤2)).card≤2) →
    (∃ S : Finset (Fin 21), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧ 2≤((univ \ S).filter (fun x=>(S.filter (C.Adj x)).card≤2)).card) →
    (∀ (S : Finset (Fin 21)) (x : Fin 3 ↪ Fin 21), S.card=8 → C.IsIndepSet (S : Set (Fin 21)) →
      (∀ i, x i∉S) →
      (1≤(S.filter (C.Adj (x 0))).card ∧ (S.filter (C.Adj (x 0))).card≤2) →
      (1≤(S.filter (C.Adj (x 1))).card ∧ (S.filter (C.Adj (x 1))).card≤2) →
      (S.filter (C.Adj (x 2))).card=3 →
      2≤(S.filter (fun u=>C.Adj (x 0) u ∨ C.Adj (x 1) u)).card →
      ¬(C.Adj (x 0) (x 2) ∧ C.Adj (x 1) (x 2)) →
      ((S.filter (C.Adj (x 0))).card=1 ∨ (S.filter (C.Adj (x 1))).card=1 ∨
       (S.filter (fun u=>C.Adj (x 0) u ∧ C.Adj (x 1) u)).card=0 ∨
       2≤(S.filter (fun u=>C.Adj (x 2) u ∧ ¬C.Adj (x 0) u ∧ ¬C.Adj (x 1) u)).card) → False) →
    (∃ (S:Finset (Fin 21)) (u v:Fin 21), S.card=8 ∧ C.IsIndepSet (S:Set (Fin 21)) ∧
      u∉S ∧ v∉S ∧ u≠v ∧ (S.filter (C.Adj u)).card≤2 ∧ (S.filter (C.Adj v)).card≤2 ∧
      Disjoint (S.filter (C.Adj u)) (S.filter (C.Adj v))) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤8) →
    (∃ S : Finset (Fin 21), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∀ S : Finset (Fin 21), S.card=8 → C.IsIndepSet (S : Set (Fin 21)) → ((univ \ S).filter (fun x=>(S.filter (C.Adj x)).card≤2)).card≤2) →
    (∃ S : Finset (Fin 21), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧ 2≤((univ \ S).filter (fun x=>(S.filter (C.Adj x)).card≤2)).card) →
    (∀ (S : Finset (Fin 21)) (x : Fin 3 ↪ Fin 21), S.card=8 → C.IsIndepSet (S : Set (Fin 21)) →
      (∀ i, x i∉S) →
      (1≤(S.filter (C.Adj (x 0))).card ∧ (S.filter (C.Adj (x 0))).card≤2) →
      (1≤(S.filter (C.Adj (x 1))).card ∧ (S.filter (C.Adj (x 1))).card≤2) →
      (S.filter (C.Adj (x 2))).card=3 →
      2≤(S.filter (fun u=>C.Adj (x 0) u ∨ C.Adj (x 1) u)).card →
      ¬(C.Adj (x 0) (x 2) ∧ C.Adj (x 1) (x 2)) →
      ((S.filter (C.Adj (x 0))).card=1 ∨ (S.filter (C.Adj (x 1))).card=1 ∨
       (S.filter (fun u=>C.Adj (x 0) u ∧ C.Adj (x 1) u)).card=0 ∨
       2≤(S.filter (fun u=>C.Adj (x 2) u ∧ ¬C.Adj (x 0) u ∧ ¬C.Adj (x 1) u)).card) → False) →
    ¬(∃ (S:Finset (Fin 21)) (u v:Fin 21), S.card=8 ∧ C.IsIndepSet (S:Set (Fin 21)) ∧
      u∉S ∧ v∉S ∧ u≠v ∧ (S.filter (C.Adj u)).card≤2 ∧ (S.filter (C.Adj v)).card≤2 ∧
      Disjoint (S.filter (C.Adj u)) (S.filter (C.Adj v))) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 C ht hd ha he hlo hex hg
  by_contra hno
  have htwo : ∀ S:Finset (Fin 21),S.card=8→C.IsIndepSet (S:Set (Fin 21))→
      ((univ\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)).card≤2 := by
    intro S hS hI
    by_contra! h
    let L:Finset (Fin 21):=(univ\S).filter (fun u=>(S.filter (C.Adj u)).card≤2)
    change 2<L.card at h
    have hL:3≤L.card:=by omega
    obtain ⟨V,hVL,hV⟩:=exists_subset_card_eq hL
    let e:Fin 3≃V:=Fintype.equivOfCardEq (by simp [hV])
    let x:Fin 3 ↪ Fin 21:=⟨fun i=>(e i).val,fun i j h=>e.injective (Subtype.ext h)⟩
    have hx (i:Fin 3):x i∉S:=(mem_sdiff.mp (mem_filter.mp (hVL (e i).property)).1).2
    have hxl (i:Fin 3):(S.filter (C.Adj (x i))).card≤2:=(mem_filter.mp (hVL (e i).property)).2
    obtain ⟨a,haS,hcross,hxx,hcov⟩:=cycle_form C ht S hS hI x hx hxl hno
    exact cycle_swap_impossible C ht ha hlo hg S hS hI x a hx haS hcross hxx hcov hxl
  by_cases hp : (∃ (S:Finset (Fin 21)) (u v:Fin 21), S.card=8 ∧ C.IsIndepSet (S:Set (Fin 21)) ∧
      u∉S ∧ v∉S ∧ u≠v ∧ (S.filter (C.Adj u)).card≤2 ∧ (S.filter (C.Adj v)).card≤2 ∧
      Disjoint (S.filter (C.Adj u)) (S.filter (C.Adj v)))
  · exact hno (h1 C ht hd ha he htwo hex hg hp)
  · exact hno (h2 C ht hd ha he htwo hex hg hp)
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
