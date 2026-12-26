import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Four exterior branches on thirteen vertices: seven triangle-free cores,
private leaves, and disjoint edges. A finite certificate covers all four
masks, except cases repaired by an independent-ten-set neighbour or by
exchanging that ten-set in a balanced three-arm star. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_no_branch :
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a b c : Fin 23)
    (hn : ¬branch C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c), b=c := by
  intro branch
  have no_branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a b c : Fin 23)
      (hn : ¬branch C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c) : b=c := by
    by_contra h
    exact hn ⟨b,hb,c,hc,h,hab,hac⟩
  exact @no_branch

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_exact_pair_order :
  ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
    (hm : ∀ x y z, x∈T → y∈T → z∈T → C.Adj x y → C.Adj x z → y=z), ∃ (l : List (Fin 23)) (q:Nat), l.Nodup ∧ l.toFinset=T ∧ 2*q≤l.length ∧
      ∀ i j : Nat, (hi : i < l.length) → (hj : j < l.length) →
        (C.Adj l[i] l[j] ↔ i≠j ∧ i<2*q ∧ j<2*q ∧ i/2=j/2) := by
  have exact_pair_order (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
      (hm : ∀ x y z, x∈T → y∈T → z∈T → C.Adj x y → C.Adj x z → y=z) :
      ∃ (l : List (Fin 23)) (q:Nat), l.Nodup ∧ l.toFinset=T ∧ 2*q≤l.length ∧
        ∀ i j : Nat, (hi : i < l.length) → (hj : j < l.length) →
          (C.Adj l[i] l[j] ↔ i≠j ∧ i<2*q ∧ j<2*q ∧ i/2=j/2) := by
    classical
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases hE : ∃ x∈T, ∃ y∈T, C.Adj x y
      · obtain ⟨x,hx,y,hy,hxy⟩ := hE
        let U := (T.erase x).erase y
        have hus : U⊂T := by
          apply Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
        have hu : U⊆T := hus.subset
        obtain ⟨l,q,hn,hl,hq,hord⟩ := ih U hus (fun a b c ha hb hc hab hac =>
          hm a b c (hu ha) (hu hb) (hu hc) hab hac)
        have hxn : x∉l := by
          intro h
          have h' : x∈U := hl ▸ List.mem_toFinset.mpr h
          simp [U] at h'
        have hyn : y∉l := by
          intro h
          have h' : y∈U := hl ▸ List.mem_toFinset.mpr h
          simp [U] at h'
        refine ⟨x::y::l,q+1, by simp [hxn,hyn,hxy.ne,hn], ?_,by simp <;> omega,?_⟩
        · rw [List.toFinset_cons,List.toFinset_cons,hl]
          ext a
          simp only [mem_insert,U,mem_erase]
          by_cases hax : a=x <;> by_cases hay : a=y <;> simp_all
        · intro i j hi hj
          have hlen : (x::y::l).length=l.length+2 := by simp
          have hmember (i : Nat) (hi : i < l.length) : l[i]∈U := by
            rw [←hl]
            simp
          have hnotx (i : Nat) (hi : i < l.length) : l[i]≠x := by
            have hh := hmember i hi
            simp [U] at hh
            exact hh.2.1
          have hnoty (i : Nat) (hi : i < l.length) : l[i]≠y := by
            have hh := hmember i hi
            simp [U] at hh
            exact hh.1
          have hnoX (i:Nat) (hi:i<l.length):¬C.Adj x l[i]:=fun h=>
            hnoty i hi (hm x y l[i] hx hy (hu (hmember i hi)) hxy h).symm
          have hnoY (i:Nat) (hi:i<l.length):¬C.Adj y l[i]:=fun h=>
            hnotx i hi (hm y x l[i] hy hx (hu (hmember i hi)) hxy.symm h).symm
          have splitNat (n : Nat) : n=0 ∨ n=1 ∨ ∃ k, n=k+2 := by
            by_cases h : n < 2
            · omega
            · exact Or.inr (Or.inr ⟨n-2,by omega⟩)
          obtain rfl | rfl | ⟨i,rfl⟩ := splitNat i
          · obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
            · simp
            · simp [hxy] <;> omega
            · have hj' : j < l.length := by omega
              simp [hnoX j hj'] <;> omega
          · obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
            · simp [hxy.symm] <;> omega
            · simp
            · have hj' : j < l.length := by omega
              simp [hnoY j hj'] <;> omega
          · have hi' : i < l.length := by omega
            obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
            · have h:¬C.Adj l[i] x:=fun h=>hnoX i hi' h.symm
              simp [h] <;> omega
            · have h:¬C.Adj l[i] y:=fun h=>hnoY i hi' h.symm
              simp [h] <;> omega
            · have hj' : j < l.length := by omega
              simp only [List.getElem_cons_succ]
              rw [hord i j hi' hj']
              omega
      · refine ⟨T.toList,0,T.nodup_toList,by simp,by simp,?_⟩
        intro i j hi hj
        have h:¬C.Adj T.toList[i] T.toList[j]:=fun ha=>
          hE ⟨_,Finset.mem_toList.mp (List.getElem_mem hi),_,Finset.mem_toList.mp (List.getElem_mem hj),ha⟩
        simp [h]
  exact @exact_pair_order

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_lift_mask :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  ∀ {k:Nat} (m:Fin 4) (C:SimpleGraph (Fin 23)) (x:Fin k ↪ Fin 23)
    (ed:Fin k→Fin k→Bool) (f:Fin 12→Fin k) (hf:Function.Injective f)
    (hm:∀ i j:Fin 12,ed (f i) (f j)=true→(targetMask m).testBit ((min i j).val*12+(max i j).val)=true)
    (he:∀ i j,C.Adj (x i) (x j)→ed i j=true), targetGraph m ⊑ Cᶜ := by
  intro targetMask targetGraph
  have lift_mask {k:Nat} (m:Fin 4) (C:SimpleGraph (Fin 23)) (x:Fin k ↪ Fin 23)
      (ed:Fin k→Fin k→Bool) (f:Fin 12→Fin k) (hf:Function.Injective f)
      (hm:∀ i j:Fin 12,ed (f i) (f j)=true→(targetMask m).testBit ((min i j).val*12+(max i j).val)=true)
      (he:∀ i j,C.Adj (x i) (x j)→ed i j=true):targetGraph m ⊑ Cᶜ := by
    let g:Fin 12 ↪ Fin 23:=⟨x ∘ f,x.injective.comp hf⟩
    refine ⟨⟨⟨g,?_⟩,g.injective⟩⟩
    intro i j h
    obtain ⟨hne,hbit⟩:=h
    change g i≠g j ∧ ¬C.Adj (g i) (g j)
    exact ⟨g.injective.ne hne,fun hc=>Bool.noConfusion (hbit.symm.trans (hm i j (he _ _ hc)))⟩
  exact @lift_mask

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_lift_good :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat)
    (h:good m e a b c d q n) (C:SimpleGraph (Fin 23)) (x:Fin 13 ↪ Fin 23)
    (he:∀ i j,C.Adj (x i) (x j)→edge e a b c d q i j=true), targetGraph m ⊑ Cᶜ := by
  intro targetMask targetGraph code pairBit core edge decode good
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  have lift_mask : ∀ {k:Nat} (m:Fin 4) (C:SimpleGraph (Fin 23)) (x:Fin k ↪ Fin 23)
      (ed:Fin k→Fin k→Bool) (f:Fin 12→Fin k) (hf:Function.Injective f)
      (hm:∀ i j:Fin 12,ed (f i) (f j)=true→(targetMask m).testBit ((min i j).val*12+(max i j).val)=true)
      (he:∀ i j,C.Adj (x i) (x j)→ed i j=true), targetGraph m ⊑ Cᶜ := @packed_lift_mask
  have lift_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat)
      (h:good m e a b c d q n) (C:SimpleGraph (Fin 23)) (x:Fin 13 ↪ Fin 23)
      (he:∀ i j,C.Adj (x i) (x j)→edge e a b c d q i j=true):targetGraph m ⊑ Cᶜ :=
    lift_mask m C x _ _ h.1 h.2 he
  exact @lift_good

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_perm_inj :
  let rawPerm (p:Fin 24):Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]] p
  ∀ (p:Fin 24), Function.Injective (rawPerm p) := by
  intro rawPerm
  have perm_inj (p:Fin 24):Function.Injective (rawPerm p):=by revert p;decide
  exact @perm_inj

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_raw_cover :
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let rawPerm (p:Fin 24):Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]] p
  let rawKind (r:Fin 64):Fin 8 := ![0,1,1,2,1,2,2,3,1,2,2,7,4,5,5,7,1,2,4,5,2,7,5,7,2,3,5,7,5,7,6,7,1,4,2,5,2,5,7,7,2,5,3,7,5,6,7,7,2,5,5,6,3,7,7,7,7,7,7,7,7,7,7,7] r
  let rawIndex (r:Fin 64):Fin 24 := ![0,0,2,0,4,1,3,0,8,6,12,0,0,0,2,0,10,7,1,1,18,1,4,1,9,6,8,0,10,1,0,0,16,3,13,3,19,5,3,3,15,9,12,0,16,2,3,0,21,11,17,4,18,1,3,1,9,9,9,0,9,1,3,0] r
  let rawCore (r:Fin 64) (i j:Fin 4):Bool:=if i=j then false else r.val.testBit (pairBit i j)
  ∀ (r:Fin 64), if (rawKind r).val<7 then
    ∀ i j, rawCore r (rawPerm (rawIndex r) i) (rawPerm (rawIndex r) j)=core (Fin.ofNat 7 (rawKind r).val) i j
  else rawCore r (rawPerm (rawIndex r) 0) (rawPerm (rawIndex r) 1)=true ∧
    rawCore r (rawPerm (rawIndex r) 0) (rawPerm (rawIndex r) 2)=true ∧
    rawCore r (rawPerm (rawIndex r) 1) (rawPerm (rawIndex r) 2)=true := by
  intro code pairBit core rawPerm rawKind rawIndex rawCore
  have raw_cover (r:Fin 64): if (rawKind r).val<7 then
      ∀ i j, rawCore r (rawPerm (rawIndex r) i) (rawPerm (rawIndex r) j)=core (Fin.ofNat 7 (rawKind r).val) i j
    else rawCore r (rawPerm (rawIndex r) 0) (rawPerm (rawIndex r) 1)=true ∧
      rawCore r (rawPerm (rawIndex r) 0) (rawPerm (rawIndex r) 2)=true ∧
      rawCore r (rawPerm (rawIndex r) 1) (rawPerm (rawIndex r) 2)=true := by
    revert r
    decide
  exact @raw_cover

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_auto_spec :
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let rawPerm (p:Fin 24):Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]] p
  let auto (e:Fin 7) (p:Fin 24):Bool :=
    (List.finRange 4).all fun i=>(List.finRange 4).all fun j=>core e (rawPerm p i) (rawPerm p j)==core e i j
  ∀ (e:Fin 7) (p:Fin 24), auto e p=true↔∀ i j,core e (rawPerm p i) (rawPerm p j)=core e i j := by
  intro code pairBit core rawPerm auto
  have auto_spec (e:Fin 7) (p:Fin 24):auto e p=true↔∀ i j,core e (rawPerm p i) (rawPerm p j)=core e i j:=by
    simp [auto,List.all_eq_true]
  exact @auto_spec

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_auto_id :
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let rawPerm (p:Fin 24):Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]] p
  let auto (e:Fin 7) (p:Fin 24):Bool :=
    (List.finRange 4).all fun i=>(List.finRange 4).all fun j=>core e (rawPerm p i) (rawPerm p j)==core e i j
  ∀ (e:Fin 7), auto e 0=true := by
  intro code pairBit core rawPerm auto
  have auto_id (e:Fin 7):auto e 0=true:=by revert e;decide
  exact @auto_id

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_comp_spec :
  let rawPerm (p:Fin 24):Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]] p
  let compIndex (p q:Fin 24):Fin 24 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],![1,0,4,5,2,3,7,6,10,11,8,9,18,19,20,21,22,23,12,13,14,15,16,17],![2,3,0,1,5,4,12,13,14,15,16,17,6,7,8,9,10,11,19,18,22,23,20,21],![3,2,5,4,0,1,13,12,16,17,14,15,19,18,22,23,20,21,6,7,8,9,10,11],![4,5,1,0,3,2,18,19,20,21,22,23,7,6,10,11,8,9,13,12,16,17,14,15],![5,4,3,2,1,0,19,18,22,23,20,21,13,12,16,17,14,15,7,6,10,11,8,9],![6,7,8,9,10,11,0,1,2,3,4,5,14,15,12,13,17,16,20,21,18,19,23,22],![7,6,10,11,8,9,1,0,4,5,2,3,20,21,18,19,23,22,14,15,12,13,17,16],![8,9,6,7,11,10,14,15,12,13,17,16,0,1,2,3,4,5,21,20,23,22,18,19],![9,8,11,10,6,7,15,14,17,16,12,13,21,20,23,22,18,19,0,1,2,3,4,5],![10,11,7,6,9,8,20,21,18,19,23,22,1,0,4,5,2,3,15,14,17,16,12,13],![11,10,9,8,7,6,21,20,23,22,18,19,15,14,17,16,12,13,1,0,4,5,2,3],![12,13,14,15,16,17,2,3,0,1,5,4,8,9,6,7,11,10,22,23,19,18,21,20],![13,12,16,17,14,15,3,2,5,4,0,1,22,23,19,18,21,20,8,9,6,7,11,10],![14,15,12,13,17,16,8,9,6,7,11,10,2,3,0,1,5,4,23,22,21,20,19,18],![15,14,17,16,12,13,9,8,11,10,6,7,23,22,21,20,19,18,2,3,0,1,5,4],![16,17,13,12,15,14,22,23,19,18,21,20,3,2,5,4,0,1,9,8,11,10,6,7],![17,16,15,14,13,12,23,22,21,20,19,18,9,8,11,10,6,7,3,2,5,4,0,1],![18,19,20,21,22,23,4,5,1,0,3,2,10,11,7,6,9,8,16,17,13,12,15,14],![19,18,22,23,20,21,5,4,3,2,1,0,16,17,13,12,15,14,10,11,7,6,9,8],![20,21,18,19,23,22,10,11,7,6,9,8,4,5,1,0,3,2,17,16,15,14,13,12],![21,20,23,22,18,19,11,10,9,8,7,6,17,16,15,14,13,12,4,5,1,0,3,2],![22,23,19,18,21,20,16,17,13,12,15,14,5,4,3,2,1,0,11,10,9,8,7,6],![23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]] p q
  ∀ (p q:Fin 24) (i:Fin 4), rawPerm (compIndex p q) i=rawPerm p (rawPerm q i) := by
  intro rawPerm compIndex
  have comp_spec (p q:Fin 24) (i:Fin 4):rawPerm (compIndex p q) i=rawPerm p (rawPerm q i):=by
    fin_cases p <;> revert q i <;> decide
  exact @comp_spec

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_auto_comp :
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let rawPerm (p:Fin 24):Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]] p
  let auto (e:Fin 7) (p:Fin 24):Bool :=
    (List.finRange 4).all fun i=>(List.finRange 4).all fun j=>core e (rawPerm p i) (rawPerm p j)==core e i j
  let compIndex (p q:Fin 24):Fin 24 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],![1,0,4,5,2,3,7,6,10,11,8,9,18,19,20,21,22,23,12,13,14,15,16,17],![2,3,0,1,5,4,12,13,14,15,16,17,6,7,8,9,10,11,19,18,22,23,20,21],![3,2,5,4,0,1,13,12,16,17,14,15,19,18,22,23,20,21,6,7,8,9,10,11],![4,5,1,0,3,2,18,19,20,21,22,23,7,6,10,11,8,9,13,12,16,17,14,15],![5,4,3,2,1,0,19,18,22,23,20,21,13,12,16,17,14,15,7,6,10,11,8,9],![6,7,8,9,10,11,0,1,2,3,4,5,14,15,12,13,17,16,20,21,18,19,23,22],![7,6,10,11,8,9,1,0,4,5,2,3,20,21,18,19,23,22,14,15,12,13,17,16],![8,9,6,7,11,10,14,15,12,13,17,16,0,1,2,3,4,5,21,20,23,22,18,19],![9,8,11,10,6,7,15,14,17,16,12,13,21,20,23,22,18,19,0,1,2,3,4,5],![10,11,7,6,9,8,20,21,18,19,23,22,1,0,4,5,2,3,15,14,17,16,12,13],![11,10,9,8,7,6,21,20,23,22,18,19,15,14,17,16,12,13,1,0,4,5,2,3],![12,13,14,15,16,17,2,3,0,1,5,4,8,9,6,7,11,10,22,23,19,18,21,20],![13,12,16,17,14,15,3,2,5,4,0,1,22,23,19,18,21,20,8,9,6,7,11,10],![14,15,12,13,17,16,8,9,6,7,11,10,2,3,0,1,5,4,23,22,21,20,19,18],![15,14,17,16,12,13,9,8,11,10,6,7,23,22,21,20,19,18,2,3,0,1,5,4],![16,17,13,12,15,14,22,23,19,18,21,20,3,2,5,4,0,1,9,8,11,10,6,7],![17,16,15,14,13,12,23,22,21,20,19,18,9,8,11,10,6,7,3,2,5,4,0,1],![18,19,20,21,22,23,4,5,1,0,3,2,10,11,7,6,9,8,16,17,13,12,15,14],![19,18,22,23,20,21,5,4,3,2,1,0,16,17,13,12,15,14,10,11,7,6,9,8],![20,21,18,19,23,22,10,11,7,6,9,8,4,5,1,0,3,2,17,16,15,14,13,12],![21,20,23,22,18,19,11,10,9,8,7,6,17,16,15,14,13,12,4,5,1,0,3,2],![22,23,19,18,21,20,16,17,13,12,15,14,5,4,3,2,1,0,11,10,9,8,7,6],![23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]] p q
  ∀ (e:Fin 7) (p q:Fin 24) (hp:auto e p=true) (hq:auto e q=true), auto e (compIndex p q)=true := by
  intro code pairBit core rawPerm auto compIndex
  have auto_spec : ∀ (e:Fin 7) (p:Fin 24), auto e p=true↔∀ i j,core e (rawPerm p i) (rawPerm p j)=core e i j := @packed_auto_spec
  have comp_spec : ∀ (p q:Fin 24) (i:Fin 4), rawPerm (compIndex p q) i=rawPerm p (rawPerm q i) := @packed_comp_spec
  have auto_comp (e:Fin 7) (p q:Fin 24) (hp:auto e p=true) (hq:auto e q=true):auto e (compIndex p q)=true:=by
    apply (auto_spec _ _).mpr
    intro i j;rw [comp_spec,comp_spec,(auto_spec _ _).mp hp,(auto_spec _ _).mp hq]
  exact @auto_comp

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_tag_bound :
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  ∀ {k:Nat} (p:Fin k→Bool), tag p<2^k := by
  intro tag
  have tag_bound {k:Nat} (p:Fin k→Bool):tag p<2^k := by
    unfold tag
    simpa using (BitVec.toNat_lt_twoPow_of_le (x:=BitVec.ofBoolListLE (List.ofFn p)) (n:=k) (by simp))
  exact @tag_bound

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_tag_bit :
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  ∀ {k:Nat} (p:Fin k→Bool) (i:Fin k), (tag p).testBit i.val=p i := by
  intro tag
  have tag_bit {k:Nat} (p:Fin k→Bool) (i:Fin k):(tag p).testBit i.val=p i := by
    unfold tag
    rw [BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE]
    rw [List.getD_eq_getElem (List.ofFn p) false (by simpa using i.isLt),List.getElem_ofFn]
  exact @tag_bit

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_choose_four :
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  ∀ (C:SimpleGraph (Fin 23)) (T:Finset (Fin 23)) (ht:C.CliqueFree 3)
    (hB:(T.filter (branch C T)).card=4), ∃ (x:Fin 4 ↪ Fin 23) (e:Fin 7),
      (∀ i,x i∈T ∧ branch C T (x i)) ∧
      (∀ w∈T,(∀ i,w≠x i)→¬branch C T w) ∧
      ∀ i j,core e i j=true↔C.Adj (x i) (x j) := by
  intro branch code pairBit core
  let rawPerm (p:Fin 24):Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]] p
  let rawKind (r:Fin 64):Fin 8 := ![0,1,1,2,1,2,2,3,1,2,2,7,4,5,5,7,1,2,4,5,2,7,5,7,2,3,5,7,5,7,6,7,1,4,2,5,2,5,7,7,2,5,3,7,5,6,7,7,2,5,5,6,3,7,7,7,7,7,7,7,7,7,7,7] r
  let rawIndex (r:Fin 64):Fin 24 := ![0,0,2,0,4,1,3,0,8,6,12,0,0,0,2,0,10,7,1,1,18,1,4,1,9,6,8,0,10,1,0,0,16,3,13,3,19,5,3,3,15,9,12,0,16,2,3,0,21,11,17,4,18,1,3,1,9,9,9,0,9,1,3,0] r
  let rawCore (r:Fin 64) (i j:Fin 4):Bool:=if i=j then false else r.val.testBit (pairBit i j)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  have perm_inj : ∀ (p:Fin 24), Function.Injective (rawPerm p) := @packed_perm_inj
  have raw_cover : ∀ (r:Fin 64), if (rawKind r).val<7 then
      ∀ i j, rawCore r (rawPerm (rawIndex r) i) (rawPerm (rawIndex r) j)=core (Fin.ofNat 7 (rawKind r).val) i j
    else rawCore r (rawPerm (rawIndex r) 0) (rawPerm (rawIndex r) 1)=true ∧
      rawCore r (rawPerm (rawIndex r) 0) (rawPerm (rawIndex r) 2)=true ∧
      rawCore r (rawPerm (rawIndex r) 1) (rawPerm (rawIndex r) 2)=true := @packed_raw_cover
  have tag_bound : ∀ {k:Nat} (p:Fin k→Bool), tag p<2^k := @packed_tag_bound
  have tag_bit : ∀ {k:Nat} (p:Fin k→Bool) (i:Fin k), (tag p).testBit i.val=p i := @packed_tag_bit
  have choose_four (C:SimpleGraph (Fin 23)) (T:Finset (Fin 23)) (ht:C.CliqueFree 3)
      (hB:(T.filter (branch C T)).card=4):
      ∃ (x:Fin 4 ↪ Fin 23) (e:Fin 7),
        (∀ i,x i∈T ∧ branch C T (x i)) ∧
        (∀ w∈T,(∀ i,w≠x i)→¬branch C T w) ∧
        ∀ i j,core e i j=true↔C.Adj (x i) (x j) := by
    classical
    let B:=T.filter (branch C T)
    let E:Fin 4 ≃ B:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe];exact hB.symm)
    let y:Fin 4 ↪ Fin 23:=E.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    let bits:Fin 6→Bool:=![decide (C.Adj (y 0) (y 1)),decide (C.Adj (y 0) (y 2)),decide (C.Adj (y 0) (y 3)),
      decide (C.Adj (y 1) (y 2)),decide (C.Adj (y 1) (y 3)),decide (C.Adj (y 2) (y 3))]
    let r:Fin 64:=⟨tag bits,tag_bound bits⟩
    have hbit (j:Fin 6):r.val.testBit j.val=bits j:=tag_bit bits j
    have hr:∀ i j,rawCore r i j=true↔C.Adj (y i) (y j):=by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [rawCore,pairBit,show r.val.testBit 0=bits 0 from hbit 0,show r.val.testBit 1=bits 1 from hbit 1,
          show r.val.testBit 2=bits 2 from hbit 2,show r.val.testBit 3=bits 3 from hbit 3,show r.val.testBit 4=bits 4 from hbit 4,
          show r.val.testBit 5=bits 5 from hbit 5,bits] <;> exact adj_comm C _ _
    let p:=rawPerm (rawIndex r)
    have hp:Function.Injective p:=perm_inj _
    have hh:=raw_cover r
    have hk:(rawKind r).val<7:=by
      by_contra h
      rw [if_neg h] at hh
      exact (C.isIndepSet_neighborSet_of_triangleFree ht (y (p 0))) ((hr _ _).mp hh.1) ((hr _ _).mp hh.2.1) (y.injective.ne (hp.ne (by decide))) ((hr _ _).mp hh.2.2)
    rw [if_pos hk] at hh
    let x:Fin 4 ↪ Fin 23:=⟨y ∘ p,y.injective.comp hp⟩
    refine ⟨x,Fin.ofNat 7 (rawKind r).val,?_,?_,?_⟩
    · intro i;exact mem_filter.mp (E (p i)).property
    · intro w hw hne hb
      let v:B:=⟨w,mem_filter.mpr ⟨hw,hb⟩⟩
      obtain ⟨i,hi⟩:=Finite.surjective_of_injective hp (E.symm v)
      apply hne i
      change w=y (p i)
      rw [hi]
      exact (congrArg Subtype.val (E.apply_symm_apply v)).symm
    · intro i j;rw [←hh i j];exact hr _ _
  exact @choose_four

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_min_leaf_order :
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let rawPerm (p:Fin 24):Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]] p
  let auto (e:Fin 7) (p:Fin 24):Bool :=
    (List.finRange 4).all fun i=>(List.finRange 4).all fun j=>core e (rawPerm p i) (rawPerm p j)==core e i j
  let key (L:Fin 4→Nat):Nat:=1000*L 0+100*L 1+10*L 2+L 3
  ∀ (e:Fin 7) (L:Fin 4→Nat), ∃ p:Fin 24,auto e p=true ∧
      ∀ q:Fin 24,auto e q=true→key (L ∘ rawPerm p)≤key ((L ∘ rawPerm p) ∘ rawPerm q) := by
  intro code pairBit core rawPerm auto key
  let compIndex (p q:Fin 24):Fin 24 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],![1,0,4,5,2,3,7,6,10,11,8,9,18,19,20,21,22,23,12,13,14,15,16,17],![2,3,0,1,5,4,12,13,14,15,16,17,6,7,8,9,10,11,19,18,22,23,20,21],![3,2,5,4,0,1,13,12,16,17,14,15,19,18,22,23,20,21,6,7,8,9,10,11],![4,5,1,0,3,2,18,19,20,21,22,23,7,6,10,11,8,9,13,12,16,17,14,15],![5,4,3,2,1,0,19,18,22,23,20,21,13,12,16,17,14,15,7,6,10,11,8,9],![6,7,8,9,10,11,0,1,2,3,4,5,14,15,12,13,17,16,20,21,18,19,23,22],![7,6,10,11,8,9,1,0,4,5,2,3,20,21,18,19,23,22,14,15,12,13,17,16],![8,9,6,7,11,10,14,15,12,13,17,16,0,1,2,3,4,5,21,20,23,22,18,19],![9,8,11,10,6,7,15,14,17,16,12,13,21,20,23,22,18,19,0,1,2,3,4,5],![10,11,7,6,9,8,20,21,18,19,23,22,1,0,4,5,2,3,15,14,17,16,12,13],![11,10,9,8,7,6,21,20,23,22,18,19,15,14,17,16,12,13,1,0,4,5,2,3],![12,13,14,15,16,17,2,3,0,1,5,4,8,9,6,7,11,10,22,23,19,18,21,20],![13,12,16,17,14,15,3,2,5,4,0,1,22,23,19,18,21,20,8,9,6,7,11,10],![14,15,12,13,17,16,8,9,6,7,11,10,2,3,0,1,5,4,23,22,21,20,19,18],![15,14,17,16,12,13,9,8,11,10,6,7,23,22,21,20,19,18,2,3,0,1,5,4],![16,17,13,12,15,14,22,23,19,18,21,20,3,2,5,4,0,1,9,8,11,10,6,7],![17,16,15,14,13,12,23,22,21,20,19,18,9,8,11,10,6,7,3,2,5,4,0,1],![18,19,20,21,22,23,4,5,1,0,3,2,10,11,7,6,9,8,16,17,13,12,15,14],![19,18,22,23,20,21,5,4,3,2,1,0,16,17,13,12,15,14,10,11,7,6,9,8],![20,21,18,19,23,22,10,11,7,6,9,8,4,5,1,0,3,2,17,16,15,14,13,12],![21,20,23,22,18,19,11,10,9,8,7,6,17,16,15,14,13,12,4,5,1,0,3,2],![22,23,19,18,21,20,16,17,13,12,15,14,5,4,3,2,1,0,11,10,9,8,7,6],![23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]] p q
  have auto_id : ∀ (e:Fin 7), auto e 0=true := @packed_auto_id
  have comp_spec : ∀ (p q:Fin 24) (i:Fin 4), rawPerm (compIndex p q) i=rawPerm p (rawPerm q i) := @packed_comp_spec
  have auto_comp : ∀ (e:Fin 7) (p q:Fin 24) (hp:auto e p=true) (hq:auto e q=true), auto e (compIndex p q)=true := @packed_auto_comp
  have min_leaf_order (e:Fin 7) (L:Fin 4→Nat):
      ∃ p:Fin 24,auto e p=true ∧
        ∀ q:Fin 24,auto e q=true→key (L ∘ rawPerm p)≤key ((L ∘ rawPerm p) ∘ rawPerm q) := by
    classical
    let A:Finset (Fin 24):=univ.filter (fun p=>auto e p=true)
    have hn:A.Nonempty:=⟨0,mem_filter.mpr ⟨mem_univ _,auto_id e⟩⟩
    obtain ⟨p,hp,hmin⟩:=Finset.exists_min_image A (fun p=>key (L ∘ rawPerm p)) hn
    refine ⟨p,(mem_filter.mp hp).2,?_⟩
    intro q hq
    have hm:=hmin (compIndex p q) (mem_filter.mpr ⟨mem_univ _,auto_comp e p q (mem_filter.mp hp).2 hq⟩)
    have he:L ∘ rawPerm (compIndex p q)=(L ∘ rawPerm p) ∘ rawPerm q:=by
      funext i;simp only [Function.comp_apply,comp_spec]
    rw [he] at hm
    exact hm
  exact @min_leaf_order

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_choose_four_ordered :
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let rawPerm (p:Fin 24):Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]] p
  let auto (e:Fin 7) (p:Fin 24):Bool :=
    (List.finRange 4).all fun i=>(List.finRange 4).all fun j=>core e (rawPerm p i) (rawPerm p j)==core e i j
  let key (L:Fin 4→Nat):Nat:=1000*L 0+100*L 1+10*L 2+L 3
  ∀ (C:SimpleGraph (Fin 23)) (T:Finset (Fin 23)) (ht:C.CliqueFree 3)
    (hB:(T.filter (branch C T)).card=4), ∃ (x:Fin 4 ↪ Fin 23) (e:Fin 7),
      (∀ i,x i∈T ∧ branch C T (x i)) ∧
      (∀ w∈T,(∀ i,w≠x i)→¬branch C T w) ∧
      (∀ i j,core e i j=true↔C.Adj (x i) (x j)) ∧
      (let L:=fun i:Fin 4=>((T\univ.image x).filter (C.Adj (x i))).card
       ∀ q:Fin 24,auto e q=true→key L≤key (L ∘ rawPerm q)) := by
  intro branch code pairBit core rawPerm auto key
  have perm_inj : ∀ (p:Fin 24), Function.Injective (rawPerm p) := @packed_perm_inj
  have auto_spec : ∀ (e:Fin 7) (p:Fin 24), auto e p=true↔∀ i j,core e (rawPerm p i) (rawPerm p j)=core e i j := @packed_auto_spec
  have choose_four : ∀ (C:SimpleGraph (Fin 23)) (T:Finset (Fin 23)) (ht:C.CliqueFree 3)
      (hB:(T.filter (branch C T)).card=4), ∃ (x:Fin 4 ↪ Fin 23) (e:Fin 7),
        (∀ i,x i∈T ∧ branch C T (x i)) ∧
        (∀ w∈T,(∀ i,w≠x i)→¬branch C T w) ∧
        ∀ i j,core e i j=true↔C.Adj (x i) (x j) := @packed_choose_four
  have min_leaf_order : ∀ (e:Fin 7) (L:Fin 4→Nat), ∃ p:Fin 24,auto e p=true ∧
        ∀ q:Fin 24,auto e q=true→key (L ∘ rawPerm p)≤key ((L ∘ rawPerm p) ∘ rawPerm q) := @packed_min_leaf_order
  have choose_four_ordered (C:SimpleGraph (Fin 23)) (T:Finset (Fin 23)) (ht:C.CliqueFree 3)
      (hB:(T.filter (branch C T)).card=4):
      ∃ (x:Fin 4 ↪ Fin 23) (e:Fin 7),
        (∀ i,x i∈T ∧ branch C T (x i)) ∧
        (∀ w∈T,(∀ i,w≠x i)→¬branch C T w) ∧
        (∀ i j,core e i j=true↔C.Adj (x i) (x j)) ∧
        (let L:=fun i:Fin 4=>((T\univ.image x).filter (C.Adj (x i))).card
         ∀ q:Fin 24,auto e q=true→key L≤key (L ∘ rawPerm q)) := by
    classical
    obtain ⟨y,e,hy,hn,hc⟩:=choose_four C T ht hB
    let L (i:Fin 4):Nat:=((T\univ.image y).filter (C.Adj (y i))).card
    obtain ⟨p,hp,hm⟩:=min_leaf_order e L
    let x:Fin 4 ↪ Fin 23:=⟨y ∘ rawPerm p,y.injective.comp (perm_inj p)⟩
    have hsurj:=Finite.surjective_of_injective (perm_inj p)
    have hBxy:univ.image x=univ.image y:=by
      ext w
      constructor
      · intro hw
        obtain ⟨i,_,rfl⟩:=mem_image.mp hw
        exact mem_image.mpr ⟨rawPerm p i,mem_univ _,rfl⟩
      · intro hw
        obtain ⟨i,_,rfl⟩:=mem_image.mp hw
        obtain ⟨j,hj⟩:=hsurj i
        exact mem_image.mpr ⟨j,mem_univ _,congrArg y hj⟩
    refine ⟨x,e,fun i=>hy (rawPerm p i),?_,?_,?_⟩
    · intro w hw hne
      apply hn w hw
      intro i hh
      obtain ⟨j,hj⟩:=hsurj i
      apply hne j
      change w=y (rawPerm p j)
      rw [hj];exact hh
    · intro i j
      rw [←(auto_spec e p).mp hp i j]
      exact hc _ _
    · dsimp
      rw [hBxy]
      exact hm

  -- An efficient equivalent explicit sorting gate; checked only on bound ten.
  exact @choose_four_ordered

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_sorted_of_canonical :
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let rawPerm (p:Fin 24):Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]] p
  let auto (e:Fin 7) (p:Fin 24):Bool :=
    (List.finRange 4).all fun i=>(List.finRange 4).all fun j=>core e (rawPerm p i) (rawPerm p j)==core e i j
  let key (L:Fin 4→Nat):Nat:=1000*L 0+100*L 1+10*L 2+L 3
  let canonical (e:Fin 7) (a b c d:Fin 10):Prop :=
    ∀ p:Fin 24,auto e p=true→key ![a.val,b.val,c.val,d.val]≤key (![a.val,b.val,c.val,d.val] ∘ rawPerm p)
  letI inst_canonical (e:Fin 7) (a b c d:Fin 10):Decidable (canonical e a b c d):=by unfold canonical;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  ∀ (e:Fin 7) (a b c d:Fin 10) (h:canonical e a b c d), sorted e a b c d := by
  intro code pairBit core rawPerm auto key canonical sorted
  letI inst_canonical (e:Fin 7) (a b c d:Fin 10):Decidable (canonical e a b c d):=by unfold canonical;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  have sorted_of_canonical (e:Fin 7) (a b c d:Fin 10) (h:canonical e a b c d):sorted e a b c d := by
    unfold canonical at h
    fin_cases e
    · have ha:=h 6 (by decide)
      have hb:=h 2 (by decide)
      have hc:=h 1 (by decide)
      change a≤b ∧ b≤c ∧ c≤d
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*b.val+100*a.val+10*c.val+d.val at ha
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*a.val+100*c.val+10*b.val+d.val at hb
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*a.val+100*b.val+10*d.val+c.val at hc
      omega
    · have ha:=h 6 (by decide)
      have hc:=h 1 (by decide)
      change a≤b ∧ c≤d
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*b.val+100*a.val+10*c.val+d.val at ha
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*a.val+100*b.val+10*d.val+c.val at hc
      omega
    · have hb:=h 2 (by decide)
      change b≤c
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*a.val+100*c.val+10*b.val+d.val at hb
      omega
    · have hb:=h 2 (by decide)
      have hc:=h 1 (by decide)
      change b≤c ∧ c≤d
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*a.val+100*c.val+10*b.val+d.val at hb
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*a.val+100*b.val+10*d.val+c.val at hc
      omega
    · have ha:=h 21 (by decide)
      have hb:=h 2 (by decide)
      have hc:=h 7 (by decide)
      change a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*d.val+100*b.val+10*c.val+a.val at ha
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*a.val+100*c.val+10*b.val+d.val at hb
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*b.val+100*a.val+10*d.val+c.val at hc
      omega
    · have ha:=h 7 (by decide)
      change a<b ∨ a=b ∧ c≤d
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*b.val+100*a.val+10*d.val+c.val at ha
      omega
    · have ha:=h 6 (by decide)
      have hb:=h 1 (by decide)
      have hc:=h 16 (by decide)
      change a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*b.val+100*a.val+10*c.val+d.val at ha
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*a.val+100*b.val+10*d.val+c.val at hb
      change 1000*a.val+100*b.val+10*c.val+d.val≤1000*c.val+100*d.val+10*a.val+b.val at hc
      omega
  exact @sorted_of_canonical

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_partition :
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
    (x : Fin 4 ↪ Fin 23)
    (hx : ∀ i, x i∈T)
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w), let B := univ.image x
    let U := T\B
    let L := fun i : Fin 4 => U.filter (C.Adj (x i))
    let R := U\(L 0∪L 1∪L 2∪L 3)
    (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
    (∀ w∈L 0∪L 1∪L 2∪L 3, ∀ v∈U, ¬C.Adj w v) ∧
    (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
    (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
  intro branch
  have no_branch : ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a b c : Fin 23)
      (hn : ¬branch C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c), b=c := @packed_no_branch
  have partition (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
      (x : Fin 4 ↪ Fin 23)
      (hx : ∀ i, x i∈T)
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w) :
      let B := univ.image x
      let U := T\B
      let L := fun i : Fin 4 => U.filter (C.Adj (x i))
      let R := U\(L 0∪L 1∪L 2∪L 3)
      (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
      (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
    classical
    dsimp
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 4 => U.filter (C.Adj (x i))
    let R := U\(L 0∪L 1∪L 2∪L 3)
    have hU (w : Fin 23) (hw : w∈U) : w∈T ∧ ∀ i, w≠x i := by
      refine ⟨(mem_sdiff.mp hw).1,?_⟩
      intro i h
      exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
    have hL (i : Fin 4) (w : Fin 23) (hw : w∈L i) :
        w∈U ∧ C.Adj (x i) w := mem_filter.mp hw
    change (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro w hwi hwj
      have hw := hU w (hL i w hwi).1
      exact (x.injective.ne hij) (no_branch C T w (x i) (x j) (hn w hw.1 hw.2)
        (hx i) (hx j) (hL i w hwi).2.symm (hL j w hwj).2.symm)
    · intro w hw v hv hadj
      have hex : ∃ i : Fin 4, w∈L i := by
        rcases mem_union.mp hw with h|h
        · rcases mem_union.mp h with h|h
          · rcases mem_union.mp h with h|h
            · exact ⟨0,h⟩
            · exact ⟨1,h⟩
          · exact ⟨2,h⟩
        · exact ⟨3,h⟩
      obtain ⟨i,hi⟩:=hex
      have hh := hU w (hL i w hi).1
      exact (hU v hv).2 i (no_branch C T w v (x i) (hn w hh.1 hh.2)
        (hU v hv).1 (hx i) hadj (hL i w hi).2.symm)
    · intro w hw i hadj
      have hh : w∈L i := mem_filter.mpr ⟨(mem_sdiff.mp hw).1,hadj⟩
      apply (mem_sdiff.mp hw).2
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hh))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hh))
      · exact mem_union_left _ (mem_union_right _ hh)
      · exact mem_union_right _ hh
    · intro w y z hw hy hz hwy hwz
      have hh := hU w (mem_sdiff.mp hw).1
      exact no_branch C T w y z (hn w hh.1 hh.2)
        (hU y (mem_sdiff.mp hy).1).1 (hU z (mem_sdiff.mp hz).1).1 hwy hwz
  exact @partition

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_indexed :
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let rawPerm (p:Fin 24):Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]] p
  let auto (e:Fin 7) (p:Fin 24):Bool :=
    (List.finRange 4).all fun i=>(List.finRange 4).all fun j=>core e (rawPerm p i) (rawPerm p j)==core e i j
  let key (L:Fin 4→Nat):Nat:=1000*L 0+100*L 1+10*L 2+L 3
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
    (x : Fin 4 ↪ Fin 23) (hx : ∀ i, x i∈T ∧ branch C T (x i))
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
    (e : Fin 7) (hc : ∀ i j : Fin 4, core e i j=true ↔ C.Adj (x i) (x j))
    (hOrd:let L:=fun i:Fin 4=>((T\univ.image x).filter (C.Adj (x i))).card
       ∀ q:Fin 24,auto e q=true→key L≤key (L ∘ rawPerm q)), ∃ (a b c d:Fin 10) (q:Fin 5), eligible e a b c d q ∧ sorted e a b c d ∧
      ∃ g:Fin 13 ↪ Fin 23,univ.image g=T ∧
        ∀ i j,edge e a b c d q i j=true↔C.Adj (g i) (g j) := by
  intro branch code pairBit core need eligible edge rawPerm auto key sorted
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let canonical (e:Fin 7) (a b c d:Fin 10):Prop :=
    ∀ p:Fin 24,auto e p=true→key ![a.val,b.val,c.val,d.val]≤key (![a.val,b.val,c.val,d.val] ∘ rawPerm p)
  letI inst_canonical (e:Fin 7) (a b c d:Fin 10):Decidable (canonical e a b c d):=by unfold canonical;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  have exact_pair_order : ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
      (hm : ∀ x y z, x∈T → y∈T → z∈T → C.Adj x y → C.Adj x z → y=z), ∃ (l : List (Fin 23)) (q:Nat), l.Nodup ∧ l.toFinset=T ∧ 2*q≤l.length ∧
        ∀ i j : Nat, (hi : i < l.length) → (hj : j < l.length) →
          (C.Adj l[i] l[j] ↔ i≠j ∧ i<2*q ∧ j<2*q ∧ i/2=j/2) := @packed_exact_pair_order
  have sorted_of_canonical : ∀ (e:Fin 7) (a b c d:Fin 10) (h:canonical e a b c d), sorted e a b c d := @packed_sorted_of_canonical
  have partition : ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
      (x : Fin 4 ↪ Fin 23)
      (hx : ∀ i, x i∈T)
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w), let B := univ.image x
      let U := T\B
      let L := fun i : Fin 4 => U.filter (C.Adj (x i))
      let R := U\(L 0∪L 1∪L 2∪L 3)
      (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
      (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := @packed_partition
  have indexed (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
      (x : Fin 4 ↪ Fin 23) (hx : ∀ i, x i∈T ∧ branch C T (x i))
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
      (e : Fin 7) (hc : ∀ i j : Fin 4, core e i j=true ↔ C.Adj (x i) (x j))
      (hOrd:let L:=fun i:Fin 4=>((T\univ.image x).filter (C.Adj (x i))).card
         ∀ q:Fin 24,auto e q=true→key L≤key (L ∘ rawPerm q)) :
      ∃ (a b c d:Fin 10) (q:Fin 5), eligible e a b c d q ∧ sorted e a b c d ∧
        ∃ g:Fin 13 ↪ Fin 23,univ.image g=T ∧
          ∀ i j,edge e a b c d q i j=true↔C.Adj (g i) (g j) := by
    classical
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 4 => U.filter (C.Adj (x i))
    let V := L 0∪L 1∪L 2∪L 3
    let R := U\V
    obtain ⟨hdis,hleaf,hres,hm⟩ := partition C T x (fun i=>(hx i).1) hn
    change (∀ i j, i≠j → Disjoint (L i) (L j)) at hdis
    change (∀ w∈V,∀ v∈U, ¬ C.Adj w v) at hleaf
    change (∀ w∈R, ∀ i, ¬ C.Adj (x i) w) at hres
    change (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) at hm
    have hB : B.card=4 := by simp [B,card_image_of_injective _ x.injective]
    have hBT : B⊆T := by
      intro u hu
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      exact (hx i).1
    have hU : U.card=9 := by rw [card_sdiff_of_subset hBT,hB,hT]
    have hLU (i : Fin 4) : L i⊆U := filter_subset _ _
    have hVU : V⊆U := union_subset (union_subset (union_subset (hLU 0) (hLU 1)) (hLU 2)) (hLU 3)
    have hV : V.card=(L 0).card+(L 1).card+(L 2).card+(L 3).card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 3 (by decide),hdis 1 3 (by decide)⟩,hdis 2 3 (by decide)⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis 0 2 (by decide),hdis 1 2 (by decide)⟩),
        card_union_of_disjoint (hdis 0 1 (by decide))]
    have hR : R.card=9-V.card := by rw [card_sdiff_of_subset hVU,hU]
    have hsum : (L 0).card+(L 1).card+(L 2).card+(L 3).card ≤ 9 := by
      have h:=card_le_card hVU
      omega
    let a : Fin 10 := ⟨(L 0).card,by omega⟩
    let b : Fin 10 := ⟨(L 1).card,by omega⟩
    let c : Fin 10 := ⟨(L 2).card,by omega⟩
    let d : Fin 10 := ⟨(L 3).card,by omega⟩
    have hdeg (i : Fin 4) :
        2 ≤ (L i).card+((univ : Finset (Fin 4)).filter (fun j=>core e i j=true)).card := by
      let D := (univ : Finset (Fin 4)).filter (fun j=>core e i j=true)
      have hsub : T.filter (C.Adj (x i))⊆L i∪D.image x := by
        intro u hu
        obtain ⟨huT,ha⟩:=mem_filter.mp hu
        by_cases h : u∈B
        · obtain ⟨j,_,rfl⟩:=mem_image.mp h
          exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hc i j).mpr ha⟩,rfl⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨huT,h⟩,ha⟩)
      obtain ⟨v,hv,w,hw,hn,hiav,hiaw⟩:=(hx i).2
      have hpair : ({v,w}:Finset (Fin 23))⊆T.filter (C.Adj (x i)) := by
        intro y hy
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl
        · exact mem_filter.mpr ⟨hv,hiav⟩
        · exact mem_filter.mpr ⟨hw,hiaw⟩
      have h2:=card_le_card hpair
      rw [card_insert_of_notMem (by simp [hn]),card_singleton] at h2
      have h3:=card_le_card hsub
      have h4:=card_union_le (L i) (D.image x)
      rw [card_image_of_injective _ x.injective] at h4
      exact h2.trans (h3.trans h4)
    have hcard : ∀ (e : Fin 7) (i : Fin 4) (n : Fin 10),
        2≤n.val+((univ : Finset (Fin 4)).filter (fun j=>core e i j=true)).card →
        need e i≤n.val := by decide
    obtain ⟨r,Q,hrn,hr,hQ,hord⟩:=exact_pair_order C R hm
    have hrl:r.length=R.card:=by rw [←List.toFinset_card_of_nodup hrn,hr]
    have hQ5:Q<5:=by omega
    let q:Fin 5:=⟨Q,hQ5⟩
    have hel:eligible e a b c d q := by
      refine ⟨?_,hcard e 0 a (hdeg 0),hcard e 1 b (hdeg 1),hcard e 2 c (hdeg 2),hcard e 3 d (hdeg 3)⟩
      change (L 0).card+(L 1).card+(L 2).card+(L 3).card+2*Q≤9
      omega
    have hsorted:sorted e a b c d:=by
      apply sorted_of_canonical
      have hLv : (![a.val,b.val,c.val,d.val]:Fin 4→Nat)=fun i=>(L i).card:=by
        funext i;fin_cases i <;> rfl
      intro p hp
      rw [hLv]
      exact hOrd p hp
    have hrmem (u : Fin 23) : u∈r ↔ u∈R := by rw [←hr,List.mem_toFinset]
    have hbmem (u : Fin 23) : u∈B ↔ ∃ i : Fin 4, x i=u := by simp [B]
    have hUB (u : Fin 23) (hu : u∈U) : u∉B := (mem_sdiff.mp hu).2
    have hLR (i : Fin 4) (u : Fin 23) (hu : u∈L i) : u∉R := by
      intro h
      apply (mem_sdiff.mp h).2
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hu))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hu))
      · exact mem_union_left _ (mem_union_right _ hu)
      · exact mem_union_right _ hu
    let p := [x 0,x 1,x 2,x 3]
    let p0 := p++(L 0).toList
    let p1 := p0++(L 1).toList
    let p2 := p1++(L 2).toList
    let p3 := p2++(L 3).toList
    let l := p3++r
    have hp : p.length=4 := rfl
    have hp0 : p0.length=4+a.val := by simp [p0,hp,a]
    have hp1 : p1.length=4+a.val+b.val := by simp [p1,hp0,b]
    have hp2 : p2.length=4+a.val+b.val+c.val := by simp [p2,hp1,c]
    have hp3 : p3.length=4+a.val+b.val+c.val+d.val := by simp [p3,hp2,d]
    have hl : l.length=13 := by
      simp only [l,List.length_append,hp3,hrl,hR,hV,a,b,c,d]
      omega
    have hpn : p.Nodup := by
      simp [p,x.injective.ne (show (0:Fin 4)≠1 by decide),
        x.injective.ne (show (0:Fin 4)≠2 by decide),x.injective.ne (show (1:Fin 4)≠2 by decide),x.injective.ne (show (0:Fin 4)≠3 by decide),x.injective.ne (show (1:Fin 4)≠3 by decide),x.injective.ne (show (2:Fin 4)≠3 by decide)]
    have hpmem (u:Fin 23):u∈p↔u∈B:=by
      simp only [p,B,List.mem_cons,List.not_mem_nil,or_false,mem_image,mem_univ,true_and]
      constructor
      · intro h;rcases h with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
      · rintro ⟨i,rfl⟩;fin_cases i <;> simp
    have pL (i : Fin 4) (u : Fin 23) (hu : u∈p) (v : Fin 23) (hv : v∈(L i).toList) : u≠v := by
      intro h
      exact hUB v (hLU i (mem_toList.mp hv)) (h ▸ (hpmem u).mp hu)
    have LL (i j : Fin 4) (hne : i≠j) (u : Fin 23) (hu : u∈(L i).toList)
        (v : Fin 23) (hv : v∈(L j).toList) : u≠v := by
      intro h
      exact Finset.disjoint_left.mp (hdis i j hne) (mem_toList.mp hu) (h.symm ▸ mem_toList.mp hv)
    have hp0n : p0.Nodup := List.nodup_append.mpr ⟨hpn,(L 0).nodup_toList,pL 0⟩
    have hp1n : p1.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp0n,(L 1).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · exact pL 1 u h v hv
      · exact LL 0 1 (by decide) u h v hv
    have hp2n : p2.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp1n,(L 2).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · exact pL 2 u h v hv
        · exact LL 0 2 (by decide) u h v hv
      · exact LL 1 2 (by decide) u h v hv
    have hp3n : p3.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp2n,(L 3).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · exact pL 3 u h v hv
          · exact LL 0 3 (by decide) u h v hv
        · exact LL 1 3 (by decide) u h v hv
      · exact LL 2 3 (by decide) u h v hv
    have hln : l.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp3n,hrn,?_⟩
      intro u hu v hv he
      have hvr: v∈R := (hrmem v).mp hv
      subst v
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · rcases List.mem_append.mp h with h|h
            · exact hUB u (mem_sdiff.mp hvr).1 ((hpmem u).mp h)
            · exact hLR 0 u (mem_toList.mp h) hvr
          · exact hLR 1 u (mem_toList.mp h) hvr
        · exact hLR 2 u (mem_toList.mp h) hvr
      · exact hLR 3 u (mem_toList.mp h) hvr
    let g : Fin 13 ↪ Fin 23 := ⟨fun i=>l[i.val]'(by omega),fun i j hh=>Fin.ext (hln.getElem_inj_iff.mp hh)⟩
    have g0 (i : Fin 13) (hi : i.val < 4) : g i=x ⟨i.val,hi⟩ := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),
        List.getElem_append_left (show i.val < p.length by omega)]
      interval_cases hv : i.val  <;> simp [p,hv]
    have gL0 (i : Fin 13) (h0 : 4 ≤ i.val) (h1 : i.val < 4+a.val) : g i∈L 0 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),
        List.getElem_append_right (show p.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL1 (i : Fin 13) (h0 : 4+a.val ≤ i.val) (h1 : i.val < 4+a.val+b.val) : g i∈L 1 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_right (show p0.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL2 (i : Fin 13) (h0 : 4+a.val+b.val ≤ i.val) (h1 : i.val < 4+a.val+b.val+c.val) : g i∈L 2 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_right (show p1.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL3 (i : Fin 13) (h0 : 4+a.val+b.val+c.val ≤ i.val) (h1 : i.val < 4+a.val+b.val+c.val+d.val) : g i∈L 3 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_right (show p2.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have hsuml : l.length=p3.length+r.length := List.length_append
    have hrl' : r.length=13-(4+a.val+b.val+c.val+d.val) := by omega
    have gR (i : Fin 13) (h0 : 4+a.val+b.val+c.val+d.val ≤ i.val) :
        g i=r[i.val-(4+a.val+b.val+c.val+d.val)]'(by omega) := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_right (show p3.length ≤ i.val by omega)]
      congr 1
      omega
    have gRm (i : Fin 13) (h0 : 4+a.val+b.val+c.val+d.val ≤ i.val) : g i∈R := by
      rw [gR i h0]
      exact (hrmem _).mp (List.getElem_mem _)
    have gU (i : Fin 13) (hi : 4 ≤ i.val) : g i∈U := by
      by_cases h0 : i.val < 4+a.val
      · exact hLU _ (gL0 i hi h0)
      by_cases h1 : i.val < 4+a.val+b.val
      · exact hLU _ (gL1 i (by omega) h1)
      by_cases h2 : i.val < 4+a.val+b.val+c.val
      · exact hLU _ (gL2 i (by omega) h2)
      by_cases h3 : i.val < 4+a.val+b.val+c.val+d.val
      · exact hLU _ (gL3 i (by omega) h3)
      exact (mem_sdiff.mp (gRm i (by omega))).1
    have hgT:univ.image g=T:=by
      ext u
      have hp':u∈p↔u∈B:=hpmem u
      have h1:u∈l↔u∈B∨u∈L 0∨u∈L 1∨u∈L 2∨u∈L 3∨u∈R:=by
        simp only [l,p3,p2,p1,p0,List.mem_append,mem_toList,hrmem,hp']
        simp only [or_assoc]
      constructor
      · intro hu
        obtain ⟨i,_,rfl⟩:=mem_image.mp hu
        by_cases hi:i.val<4
        · rw [g0 i hi];exact (hx _).1
        · exact (mem_sdiff.mp (gU i (by omega))).1
      · intro hu
        have hh:u∈l:=by
          apply h1.mpr
          by_cases h:u∈B
          · exact Or.inl h
          have huU:u∈U:=mem_sdiff.mpr ⟨hu,h⟩
          by_cases h:u∈V
          · simp only [V,mem_union] at h
            simp only [or_assoc] at h
            rcases h with h|h|h|h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨huU,h⟩)))))
        obtain ⟨i,hi⟩:=List.mem_iff_get.mp hh
        exact mem_image.mpr ⟨⟨i.val,by simpa only [hl] using i.isLt⟩,mem_univ _,hi⟩
    refine ⟨a,b,c,d,q,hel,hsorted,g,hgT,?_⟩
    have symm (i j:Fin 13):edge e a b c d q i j=edge e a b c d q j i:=by
      by_cases h:i=j
      · subst j;rfl
      · simp only [edge,if_neg h,if_neg (Ne.symm h)];rw [min_comm j i,max_comm j i]
    suffices hh:∀ i j:Fin 13,i<j→(edge e a b c d q i j=true↔C.Adj (g i) (g j)) by
      intro i j
      rcases lt_trichotomy i j with h|rfl|h
      · exact hh i j h
      · simp [edge]
      · rw [symm,adj_comm];exact hh j i h
    intro i j hij
    have hv:i.val<j.val:=hij
    simp only [edge,if_neg (ne_of_lt hij),min_eq_left (le_of_lt hij),max_eq_right (le_of_lt hij)]
    by_cases hj:j.val<4
    · have hi:i.val<4:=by omega
      rw [if_pos hj,g0 i hi,g0 j hj]
      have hfi:Fin.ofNat 4 i.val=(⟨i.val,hi⟩:Fin 4):=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt hi]
      have hfj:Fin.ofNat 4 j.val=(⟨j.val,hj⟩:Fin 4):=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt hj]
      rw [hfi,hfj];exact hc _ _
    rw [if_neg hj]
    have f0 (k u:Fin 4) (h:g j∈L k) (hu:g j∈L u):k=u:=by
      by_contra hn
      exact Finset.disjoint_left.mp (hdis k u hn) h hu
    by_cases hi:i.val<4
    · rw [g0 i hi]
      have hUj:=gU j (by omega)
      by_cases h0:j.val<4+a.val
      · have hm0:=gL0 j (by omega) h0
        have he:C.Adj (x ⟨i.val,hi⟩) (g j)↔i.val=0:=by
          constructor
          · intro had;exact congrArg Fin.val (f0 _ 0 (mem_filter.mpr ⟨hUj,had⟩) hm0)
          · intro h;have h':(⟨i.val,hi⟩:Fin 4)=0:=Fin.ext h
            rw [h'];exact (mem_filter.mp hm0).2
        rw [he];interval_cases hv0:i.val <;> simp [hv0,h0] <;> omega
      by_cases h1:j.val<4+a.val+b.val
      · have hm1:=gL1 j (by omega) h1
        have he:C.Adj (x ⟨i.val,hi⟩) (g j)↔i.val=1:=by
          constructor
          · intro had;exact congrArg Fin.val (f0 _ 1 (mem_filter.mpr ⟨hUj,had⟩) hm1)
          · intro h;have h':(⟨i.val,hi⟩:Fin 4)=1:=Fin.ext h
            rw [h'];exact (mem_filter.mp hm1).2
        rw [he];interval_cases hv0:i.val <;> simp [hv0,h0,h1] <;> omega
      by_cases h2:j.val<4+a.val+b.val+c.val
      · have hm2:=gL2 j (by omega) h2
        have he:C.Adj (x ⟨i.val,hi⟩) (g j)↔i.val=2:=by
          constructor
          · intro had;exact congrArg Fin.val (f0 _ 2 (mem_filter.mpr ⟨hUj,had⟩) hm2)
          · intro h;have h':(⟨i.val,hi⟩:Fin 4)=2:=Fin.ext h
            rw [h'];exact (mem_filter.mp hm2).2
        rw [he];interval_cases hv0:i.val <;> simp [hv0,h0,h1,h2] <;> omega
      by_cases h3:j.val<4+a.val+b.val+c.val+d.val
      · have hm3:=gL3 j (by omega) h3
        have he:C.Adj (x ⟨i.val,hi⟩) (g j)↔i.val=3:=by
          constructor
          · intro had;exact congrArg Fin.val (f0 _ 3 (mem_filter.mpr ⟨hUj,had⟩) hm3)
          · intro h;have h':(⟨i.val,hi⟩:Fin 4)=3:=Fin.ext h
            rw [h'];exact (mem_filter.mp hm3).2
        rw [he];interval_cases hv0:i.val <;> simp [hv0,h0,h1,h2,h3] <;> omega
      · have hh:=hres _ (gRm j (by omega)) (⟨i.val,hi⟩:Fin 4)
        rw [iff_false_intro hh]
        interval_cases hv0 : i.val <;> simp [hv0,h0,h1,h2,h3] <;> omega
    have hi3 : 4 ≤ i.val := by omega
    have hj3 : 4 ≤ j.val := by omega
    have hi0:i.val≠0:=by omega
    have hi1:i.val≠1:=by omega
    have hi2:i.val≠2:=by omega
    have hi3n:i.val≠3:=by omega
    simp only [if_neg hi0,if_neg hi1,if_neg hi2,if_neg hi3n,decide_eq_true_eq]
    by_cases hRi : 4+a.val+b.val+c.val+d.val ≤ i.val
    · have hRj : 4+a.val+b.val+c.val+d.val ≤ j.val := by omega
      rw [gR i hRi,gR j hRj,hord]
      change _ ↔ _ ∧ _ < 2*Q ∧ _ < 2*Q ∧ _
      have hq : q.val = Q := rfl
      simp only [hq]
      omega
    · have hno:¬C.Adj (g i) (g j):=by
        by_cases u:i.val<4+a.val
        · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (gL0 i hi3 u)))) _ (gU j hj3)
        by_cases v:i.val<4+a.val+b.val
        · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL1 i (by omega) v)))) _ (gU j hj3)
        by_cases w:i.val<4+a.val+b.val+c.val
        · exact hleaf _ (mem_union_left _ (mem_union_right _ (gL2 i (by omega) w))) _ (gU j hj3)
        · exact hleaf _ (mem_union_right _ (gL3 i (by omega) (by omega))) _ (gU j hj3)
      simp [hRi,hno]
  exact @indexed

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_mem_grid :
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (hel:eligible e a b c d q) (hs:sorted e a b c d), (b,c,d,q)∈grid e a := by
  intro need eligible sorted Key grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  have mem_grid (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (hel:eligible e a b c d q) (hs:sorted e a b c d):
      (b,c,d,q)∈grid e a := by
    unfold grid
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true ⟨hel,hs⟩⟩
    simp only [List.mem_flatMap,List.mem_range,List.mem_map]
    have h:=hel.1
    refine ⟨b.val,by omega,c.val,by omega,d.val,by omega,q.val,by omega,?_⟩
    have hb:Fin.ofNat 10 b.val=b:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt b.isLt]
    have hc:Fin.ofNat 10 c.val=c:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt c.isLt]
    have hd:Fin.ofNat 10 d.val=d:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt d.isLt]
    have hq:Fin.ofNat 5 q.val=q:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt q.isLt]
    rw [hb,hc,hd,hq]
  exact @mem_grid

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_patMask_bit :
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  ∀ (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13), (patMask a b c d q r s).testBit i.val=pat a b c d q r s i := by
  intro tag pat patMask
  have tag_bit : ∀ {k:Nat} (p:Fin k→Bool) (i:Fin k), (tag p).testBit i.val=p i := @packed_tag_bit
  have patMask_bit (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):
      (patMask a b c d q r s).testBit i.val=pat a b c d q r s i:=tag_bit _ _
  exact @patMask_bit

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_edge_leaf :
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i:Fin 13) (k:Fin 4)
    (hi: 4 ≤ i.val)
    (h:match k.val with
      | 0=>i.val < 4+a.val
      | 1=>4+a.val ≤ i.val ∧ i.val < 4+a.val+b.val
      | 2=>4+a.val+b.val ≤ i.val ∧ i.val < 4+a.val+b.val+c.val
      | _=>4+a.val+b.val+c.val ≤ i.val ∧ i.val < 4+a.val+b.val+c.val+d.val), edge e a b c d q (Fin.ofNat 13 k.val) i=true := by
  intro code pairBit core edge
  have edge_leaf (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i:Fin 13) (k:Fin 4)
      (hi: 4 ≤ i.val)
      (h:match k.val with
        | 0=>i.val < 4+a.val
        | 1=>4+a.val ≤ i.val ∧ i.val < 4+a.val+b.val
        | 2=>4+a.val+b.val ≤ i.val ∧ i.val < 4+a.val+b.val+c.val
        | _=>4+a.val+b.val+c.val ≤ i.val ∧ i.val < 4+a.val+b.val+c.val+d.val):
      edge e a b c d q (Fin.ofNat 13 k.val) i=true := by
    have hk: (Fin.ofNat 13 k.val).val=k.val:=Nat.mod_eq_of_lt (by omega)
    have hlt:Fin.ofNat 13 k.val < i:=by change (Fin.ofNat 13 k.val).val < i.val;omega
    simp only [edge,if_neg hlt.ne,min_eq_left hlt.le,max_eq_right hlt.le,hk,if_neg (show ¬i.val < 4 by omega)]
    fin_cases k <;> simp_all <;> omega
  exact @edge_leaf

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_edge_core :
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 4)
    (h:core e i j=true), edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)=true := by
  intro code pairBit core edge
  have edge_core (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 4)
      (h:core e i j=true):edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)=true := by
    have hi:(Fin.ofNat 13 i.val).val=i.val:=Nat.mod_eq_of_lt (by omega)
    have hj:(Fin.ofNat 13 j.val).val=j.val:=Nat.mod_eq_of_lt (by omega)
    by_cases hn:i=j
    · subst j;simp [core] at h
    have hne:Fin.ofNat 13 i.val≠Fin.ofNat 13 j.val:=by intro h';exact hn (Fin.ext (hi.symm.trans ((congrArg (fun z:Fin 13=>z.val) h').trans hj)))
    unfold edge
    rw [if_neg hne]
    rcases le_total i j with hab|hab
    · have hle:Fin.ofNat 13 i.val ≤ Fin.ofNat 13 j.val:=by change (Fin.ofNat 13 i.val).val ≤ (Fin.ofNat 13 j.val).val;rw [hi,hj];exact hab
      rw [min_eq_left hle,max_eq_right hle,hi,hj,if_pos j.isLt]
      simpa [Fin.ofNat,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using h
    · have hle:Fin.ofNat 13 j.val ≤ Fin.ofNat 13 i.val:=by change (Fin.ofNat 13 j.val).val ≤ (Fin.ofNat 13 i.val).val;rw [hi,hj];exact hab
      rw [min_eq_right hle,max_eq_left hle,hi,hj,if_pos i.isLt]
      have hs:core e j i=core e i j:=by unfold core pairBit;rw [min_comm,max_comm];simp [hn,Ne.symm]
      rw [show Fin.ofNat 4 j.val=j from by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt j.isLt],
        show Fin.ofNat 4 i.val=i from by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt],hs]
      exact h
  exact @edge_core

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_pattern_cover :
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let IndBits (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (A:Fin 13→Bool):Prop :=
    ∀ i j,edge e a b c d q i j=true→¬(A i=true ∧ A j=true)
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (hel:eligible e a b c d q) (A:Fin 13→Bool)
    (h:IndBits e a b c d q A), ∃ r s:Fin 16,coreInd e r ∧ ∀ i:Fin 13,A i=true→pat a b c d q r s i=true := by
  intro code pairBit core need eligible edge IndBits coreInd pat
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  have tag_bound : ∀ {k:Nat} (p:Fin k→Bool), tag p<2^k := @packed_tag_bound
  have tag_bit : ∀ {k:Nat} (p:Fin k→Bool) (i:Fin k), (tag p).testBit i.val=p i := @packed_tag_bit
  have edge_leaf : ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i:Fin 13) (k:Fin 4)
      (hi: 4 ≤ i.val)
      (h:match k.val with
        | 0=>i.val < 4+a.val
        | 1=>4+a.val ≤ i.val ∧ i.val < 4+a.val+b.val
        | 2=>4+a.val+b.val ≤ i.val ∧ i.val < 4+a.val+b.val+c.val
        | _=>4+a.val+b.val+c.val ≤ i.val ∧ i.val < 4+a.val+b.val+c.val+d.val), edge e a b c d q (Fin.ofNat 13 k.val) i=true := @packed_edge_leaf
  have edge_core : ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 4)
      (h:core e i j=true), edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)=true := @packed_edge_core
  have pattern_cover (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (hel:eligible e a b c d q) (A:Fin 13→Bool)
      (h:IndBits e a b c d q A):
      ∃ r s:Fin 16,coreInd e r ∧ ∀ i:Fin 13,A i=true→pat a b c d q r s i=true := by
    let t:=4+a.val+b.val+c.val+d.val
    have hsum : t+2*q.val ≤ 13:=by dsimp [t];have h:=hel.1;omega
    let R:Fin 4→Bool:=fun i=>A (Fin.ofNat 13 i.val)
    let r:Fin 16:=⟨tag R,tag_bound R⟩
    let Q:Fin 4→Bool:=fun i=>A (Fin.ofNat 13 (t+2*i.val+1))
    let s:Fin 16:=⟨tag Q,tag_bound Q⟩
    have hr (i:Fin 4):r.val.testBit i.val=R i:=tag_bit R i
    have hs (i:Fin 4):s.val.testBit i.val=Q i:=tag_bit Q i
    refine ⟨r,s,?_,?_⟩
    · intro i j hcore hi
      apply h (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val) (edge_core e a b c d q i j hcore)
      rw [hr,hr] at hi
      exact hi
    · intro i hi
      unfold pat
      by_cases h0:i.val < 4
      · rw [if_pos h0,show r.val.testBit i.val=R ⟨i.val,h0⟩ from hr ⟨i.val,h0⟩]
        have he:Fin.ofNat 13 i.val=i:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt]
        simpa [R,he] using hi
      rw [if_neg h0]
      have leaf_false (k:Fin 4) (h' :match k.val with
        | 0=>i.val < 4+a.val
        | 1=>4+a.val ≤ i.val ∧ i.val < 4+a.val+b.val
        | 2=>4+a.val+b.val ≤ i.val ∧ i.val < 4+a.val+b.val+c.val
        | _=>4+a.val+b.val+c.val ≤ i.val ∧ i.val < 4+a.val+b.val+c.val+d.val):r.val.testBit k.val=false := by
        rw [hr]
        apply Bool.eq_false_iff.mpr
        intro hh
        exact h (Fin.ofNat 13 k.val) i (edge_leaf e a b c d q i k (by omega) h') ⟨hh,hi⟩
      by_cases h1:i.val < 4+a.val
      · rw [if_pos h1]
        have he:r.val.testBit 0=false:=leaf_false 0 h1
        simp [he]
      rw [if_neg h1]
      by_cases h2:i.val < 4+a.val+b.val
      · rw [if_pos h2]
        have he:r.val.testBit 1=false:=leaf_false 1 ⟨by omega,h2⟩
        simp [he]
      rw [if_neg h2]
      by_cases h3:i.val < 4+a.val+b.val+c.val
      · rw [if_pos h3]
        have he:r.val.testBit 2=false:=leaf_false 2 ⟨by omega,h3⟩
        simp [he]
      rw [if_neg h3]
      by_cases h4:i.val < 4+a.val+b.val+c.val+d.val
      · rw [if_pos h4]
        have he:r.val.testBit 3=false:=leaf_false 3 ⟨by omega,h4⟩
        simp [he]
      rw [if_neg h4]
      change (if i.val < t+2*q.val then _ else true)=true
      by_cases hm:i.val < t+2*q.val
      · rw [if_pos hm]
        have ht:t ≤ i.val:=by omega
        have hq:(i.val-t)/2 < 4:=by omega
        let j:Fin 4:=⟨(i.val-t)/2,hq⟩
        let v:Fin 13:=⟨t+2*j.val+1,by
          change t+2*((i.val-t)/2)+1 < 13
          omega⟩
        have he:Fin.ofNat 13 (t+2*j.val+1)=v:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt v.isLt,v]
        rw [show s.val.testBit ((i.val-t)/2)=Q j from hs j]
        rw [show Q j=A v from congrArg A he]
        change decide ((i.val-t)%2=(A v).toNat)=true
        by_cases hod:(i.val-t)%2=1
        · have hv:i=v:=by apply Fin.ext;change i.val=t+2*((i.val-t)/2)+1;omega
          have hh:A v=true:=hv ▸ hi
          simp [hod,hh]
        · have hev:(i.val-t)%2=0:=by omega
          have hlt:i < v:=by change i.val < t+2*((i.val-t)/2)+1;omega
          have hed:edge e a b c d q i v=true:=by
            simp only [edge,if_neg hlt.ne,min_eq_left hlt.le,max_eq_right hlt.le]
            have hv4:¬v.val < 4:=by change ¬t+2*j.val+1 < 4;omega
            rw [if_neg hv4,if_neg (show i.val≠0 by omega),if_neg (show i.val≠1 by omega),if_neg (show i.val≠2 by omega),if_neg (show i.val≠3 by omega)]
            apply decide_eq_true
            change t ≤ i.val ∧ v.val < t+2*q.val ∧ (i.val-t)/2=(v.val-t)/2
            change t ≤ i.val ∧ t+2*((i.val-t)/2)+1 < t+2*q.val ∧ (i.val-t)/2=(t+2*((i.val-t)/2)+1-t)/2
            omega
          have hh:A v=false:=Bool.eq_false_iff.mpr (fun hv=>h i v hed ⟨hi,hv⟩)
          simp [hev,hh]
      · simp [hm]
  exact @pattern_cover

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_bits_independent :
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let IndBits (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (A:Fin 13→Bool):Prop :=
    ∀ i j,edge e a b c d q i j=true→¬(A i=true ∧ A j=true)
  ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (g:Fin 13 ↪ Fin 23) (he:∀ i j,edge e a b c d q i j=true↔C.Adj (g i) (g j))
    (w:Fin 23), IndBits e a b c d q (fun i=>decide (C.Adj w (g i))) := by
  intro code pairBit core edge IndBits
  have bits_independent (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (g:Fin 13 ↪ Fin 23) (he:∀ i j,edge e a b c d q i j=true↔C.Adj (g i) (g j))
      (w:Fin 23):IndBits e a b c d q (fun i=>decide (C.Adj w (g i))) := by
    intro i j hij h
    have ha: C.Adj w (g i):=of_decide_eq_true h.1
    have hb: C.Adj w (g j):=of_decide_eq_true h.2
    have hc: C.Adj (g i) (g j):=(he _ _).mp hij
    exact (C.isIndepSet_neighborSet_of_triangleFree ht w) ha hb hc.ne hc
  exact @bits_independent

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_lift_oneS :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat)
    (h:goodS m e a b c d q mask n) (C:SimpleGraph (Fin 23))
    (g:Fin 13 ↪ Fin 23) (he:∀ i j,C.Adj (g i) (g j)→edge e a b c d q i j=true)
    (w:Fin 23) (hw:∀ i,g i≠w)
    (ha:∀ i,C.Adj w (g i)→mask.testBit i.val=true), targetGraph m ⊑ Cᶜ := by
  intro targetMask targetGraph code pairBit core edge edgeS decodeS goodS
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  have lift_mask : ∀ {k:Nat} (m:Fin 4) (C:SimpleGraph (Fin 23)) (x:Fin k ↪ Fin 23)
      (ed:Fin k→Fin k→Bool) (f:Fin 12→Fin k) (hf:Function.Injective f)
      (hm:∀ i j:Fin 12,ed (f i) (f j)=true→(targetMask m).testBit ((min i j).val*12+(max i j).val)=true)
      (he:∀ i j,C.Adj (x i) (x j)→ed i j=true), targetGraph m ⊑ Cᶜ := @packed_lift_mask
  have lift_oneS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat)
      (h:goodS m e a b c d q mask n) (C:SimpleGraph (Fin 23))
      (g:Fin 13 ↪ Fin 23) (he:∀ i j,C.Adj (g i) (g j)→edge e a b c d q i j=true)
      (w:Fin 23) (hw:∀ i,g i≠w)
      (ha:∀ i,C.Adj w (g i)→mask.testBit i.val=true):targetGraph m ⊑ Cᶜ := by
    let f:Fin 14→Fin 23:=Fin.addCases (m:=13) (n:=1) (motive:=fun _=>Fin 23) g (fun _=>w)
    have hL (i:Fin 13):f (Fin.castAdd 1 i)=g i:=Fin.addCases_left _
    have hR (i:Fin 1):f (Fin.natAdd 13 i)=w:=Fin.addCases_right _
    have hf:Function.Injective f:=by
      intro i j
      refine Fin.addCases (m:=13) (n:=1) (motive:=fun i=>f i=f j→i=j) ?_ ?_ i
      · intro i
        refine Fin.addCases (m:=13) (n:=1) (motive:=fun j=>f (Fin.castAdd 1 i)=f j→Fin.castAdd 1 i=j) ?_ ?_ j
        · intro j h;rw [hL,hL] at h;exact congrArg (Fin.castAdd 1) (g.injective h)
        · intro j h;rw [hL,hR] at h;exact (hw i h).elim
      · intro i
        refine Fin.addCases (m:=13) (n:=1) (motive:=fun j=>f (Fin.natAdd 13 i)=f j→Fin.natAdd 13 i=j) ?_ ?_ j
        · intro j h;rw [hR,hL] at h;exact (hw j h.symm).elim
        · intro j _;exact congrArg (Fin.natAdd 13) (Subsingleton.elim _ _)
    let y:Fin 14 ↪ Fin 23:=⟨f,hf⟩
    apply lift_mask m C y (edgeS e a b c d q mask) (decodeS n) h.1 h.2
    intro i j
    change C.Adj (f i) (f j)→edgeS e a b c d q mask i j=true
    refine Fin.addCases (m:=13) (n:=1) (motive:=fun i=>C.Adj (f i) (f j)→edgeS e a b c d q mask i j=true) ?_ ?_ i
    · intro i
      refine Fin.addCases (m:=13) (n:=1) (motive:=fun j=>C.Adj (f (Fin.castAdd 1 i)) (f j)→edgeS e a b c d q mask (Fin.castAdd 1 i) j=true) ?_ ?_ j
      · intro j h;rw [hL,hL] at h
        have hi:Fin.ofNat 13 i.val=i:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt]
        have hj:Fin.ofNat 13 j.val=j:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt j.isLt]
        simpa [edgeS,hi,hj,i.isLt,j.isLt] using he i j h
      · intro j h;rw [hL,hR] at h
        simpa [edgeS,i.isLt,show ¬13+j.val<13 by omega] using ha i h.symm
    · intro i
      refine Fin.addCases (m:=13) (n:=1) (motive:=fun j=>C.Adj (f (Fin.natAdd 13 i)) (f j)→edgeS e a b c d q mask (Fin.natAdd 13 i) j=true) ?_ ?_ j
      · intro j h;rw [hR,hL] at h
        simpa [edgeS,j.isLt,show ¬13+i.val<13 by omega] using ha j h
      · intro j h;rw [hR,hR] at h;exact (h.ne rfl).elim
  exact @lift_oneS

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_subset_bit :
  ∀ (u v:Nat) (h:u&&&v=u) (i:Nat) (hi:u.testBit i=true), v.testBit i=true := by
  have subset_bit (u v:Nat) (h:u&&&v=u) (i:Nat) (hi:u.testBit i=true):v.testBit i=true:=by
    have hh:=congrArg (fun n:Nat=>n.testBit i) h
    rw [Nat.testBit_and,hi,Bool.true_and] at hh
    exact hh
  exact @subset_bit

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_sub_gate_rescue :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat))
    (hcert:cert m e a b c d q rows) (r s:Fin 16)
    (C:SimpleGraph (Fin 23)) (g:Fin 13 ↪ Fin 23) (he:∀ i j,C.Adj (g i) (g j)→edge e a b c d q i j=true)
    (w:Fin 23) (hw:∀ i,g i≠w) (hpat:∀ i,C.Adj w (g i)→pat a b c d q r s i=true)
    (hgate:subGate (patMask a b c d q r s) rows=true), targetGraph m ⊑ Cᶜ := by
  intro targetMask targetGraph code pairBit core edge tag pat patMask edgeS decodeS goodS subGate cert
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  have patMask_bit : ∀ (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13), (patMask a b c d q r s).testBit i.val=pat a b c d q r s i := @packed_patMask_bit
  have lift_oneS : ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat)
      (h:goodS m e a b c d q mask n) (C:SimpleGraph (Fin 23))
      (g:Fin 13 ↪ Fin 23) (he:∀ i j,C.Adj (g i) (g j)→edge e a b c d q i j=true)
      (w:Fin 23) (hw:∀ i,g i≠w)
      (ha:∀ i,C.Adj w (g i)→mask.testBit i.val=true), targetGraph m ⊑ Cᶜ := @packed_lift_oneS
  have subset_bit : ∀ (u v:Nat) (h:u&&&v=u) (i:Nat) (hi:u.testBit i=true), v.testBit i=true := @packed_subset_bit
  have sub_gate_rescue (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat))
      (hcert:cert m e a b c d q rows) (r s:Fin 16)
      (C:SimpleGraph (Fin 23)) (g:Fin 13 ↪ Fin 23) (he:∀ i j,C.Adj (g i) (g j)→edge e a b c d q i j=true)
      (w:Fin 23) (hw:∀ i,g i≠w) (hpat:∀ i,C.Adj w (g i)→pat a b c d q r s i=true)
      (hgate:subGate (patMask a b c d q r s) rows=true):targetGraph m ⊑ Cᶜ := by
    obtain ⟨z,hz,hsub⟩:=List.any_eq_true.mp hgate
    have hs:patMask a b c d q r s&&&z.1=patMask a b c d q r s:=beq_iff_eq.mp hsub
    have hv:goodS m e a b c d q z.1 z.2:=of_decide_eq_true (List.all_eq_true.mp hcert z hz)
    apply lift_oneS m e a b c d q _ _ hv C g he w hw
    intro i hi
    exact subset_bit _ _ hs i.val ((patMask_bit a b c d q r s i).trans (hpat i hi))
  exact @sub_gate_rescue

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_outside_dominated :
  ∀ (C:SimpleGraph (Fin 23)) (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
    (S:Finset (Fin 23)) (hS:S.card=10) (hI:C.IsIndepSet (S : Set (Fin 23))) (v:Fin 23) (hv:v∉S), ∃ w∈S,C.Adj w v := by
  have outside_dominated (C:SimpleGraph (Fin 23)) (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
      (S:Finset (Fin 23)) (hS:S.card=10) (hI:C.IsIndepSet (S : Set (Fin 23))) (v:Fin 23) (hv:v∉S):
      ∃ w∈S,C.Adj w v := by
    classical
    by_contra h
    have hn (w:Fin 23) (hw:w∈S):¬C.Adj w v:=fun hh=>h ⟨w,hw,hh⟩
    have hi:C.IsIndepSet ((insert v S : Finset (Fin 23)) : Set (Fin 23)):=by
      intro a ha b hb hne had
      change a∈insert v S at ha
      change b∈insert v S at hb
      rcases mem_insert.mp ha with rfl|ha
      · rcases mem_insert.mp hb with heq|hb
        · exact hne heq.symm
        · exact hn b hb had.symm
      · rcases mem_insert.mp hb with heq|hb
        · exact hn a ha (heq ▸ had)
        · exact hI ha hb hne had
    have hh:=ha (insert v S) hi
    rw [card_insert_of_notMem hv,hS] at hh
    omega
  exact @outside_dominated

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_direct_rescue :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (hel:eligible e a b c d q)
    (rows:List (Nat×Nat)) (hcert:cert m e a b c d q rows) (v:Fin 13)
    (hcover:∀ r s:Fin 16,coreInd e r→subGate (patMask a b c d q r s) rows=true∨(patMask a b c d q r s).testBit v.val=false)
    (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
    (S:Finset (Fin 23)) (hS:S.card=10) (hI:C.IsIndepSet (S : Set (Fin 23)))
    (g:Fin 13 ↪ Fin 23) (hg:∀ i,g i∉S) (he:∀ i j,edge e a b c d q i j=true↔C.Adj (g i) (g j)), targetGraph m ⊑ Cᶜ := by
  intro targetMask targetGraph code pairBit core need eligible edge tag coreInd pat patMask edgeS decodeS goodS subGate cert
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let IndBits (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (A:Fin 13→Bool):Prop :=
    ∀ i j,edge e a b c d q i j=true→¬(A i=true ∧ A j=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  have patMask_bit : ∀ (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13), (patMask a b c d q r s).testBit i.val=pat a b c d q r s i := @packed_patMask_bit
  have pattern_cover : ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (hel:eligible e a b c d q) (A:Fin 13→Bool)
      (h:IndBits e a b c d q A), ∃ r s:Fin 16,coreInd e r ∧ ∀ i:Fin 13,A i=true→pat a b c d q r s i=true := @packed_pattern_cover
  have bits_independent : ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (g:Fin 13 ↪ Fin 23) (he:∀ i j,edge e a b c d q i j=true↔C.Adj (g i) (g j))
      (w:Fin 23), IndBits e a b c d q (fun i=>decide (C.Adj w (g i))) := @packed_bits_independent
  have sub_gate_rescue : ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat))
      (hcert:cert m e a b c d q rows) (r s:Fin 16)
      (C:SimpleGraph (Fin 23)) (g:Fin 13 ↪ Fin 23) (he:∀ i j,C.Adj (g i) (g j)→edge e a b c d q i j=true)
      (w:Fin 23) (hw:∀ i,g i≠w) (hpat:∀ i,C.Adj w (g i)→pat a b c d q r s i=true)
      (hgate:subGate (patMask a b c d q r s) rows=true), targetGraph m ⊑ Cᶜ := @packed_sub_gate_rescue
  have outside_dominated : ∀ (C:SimpleGraph (Fin 23)) (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
      (S:Finset (Fin 23)) (hS:S.card=10) (hI:C.IsIndepSet (S : Set (Fin 23))) (v:Fin 23) (hv:v∉S), ∃ w∈S,C.Adj w v := @packed_outside_dominated
  have direct_rescue (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (hel:eligible e a b c d q)
      (rows:List (Nat×Nat)) (hcert:cert m e a b c d q rows) (v:Fin 13)
      (hcover:∀ r s:Fin 16,coreInd e r→subGate (patMask a b c d q r s) rows=true∨(patMask a b c d q r s).testBit v.val=false)
      (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
      (S:Finset (Fin 23)) (hS:S.card=10) (hI:C.IsIndepSet (S : Set (Fin 23)))
      (g:Fin 13 ↪ Fin 23) (hg:∀ i,g i∉S) (he:∀ i j,edge e a b c d q i j=true↔C.Adj (g i) (g j)):
      targetGraph m ⊑ Cᶜ := by
    obtain ⟨w,hw,hn⟩:=outside_dominated C ha S hS hI (g v) (hg v)
    obtain ⟨r,s,hind,hpat⟩:=pattern_cover e a b c d q hel _ (bits_independent e a b c d q C ht g he w)
    rcases hcover r s hind with hgate|hbad
    · exact sub_gate_rescue m e a b c d q rows hcert r s C g (fun i j=>(he i j).mpr) w (fun i h=>hg i (h.symm ▸ hw)) (fun i hi=>hpat i (decide_eq_true hi)) hgate
    · have hh:pat a b c d q r s v=true:=hpat v (decide_eq_true hn)
      exact Bool.noConfusion (hbad.symm.trans ((patMask_bit a b c d q r s v).trans hh))
  exact @direct_rescue

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_star_rescue_or_arms :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let armsOK (u:Nat):Prop :=
    ¬(u.testBit 1=true∧u.testBit 2=true) ∧
    ¬(u.testBit 1=true∧u.testBit 3=true) ∧
    ¬(u.testBit 2=true∧u.testBit 3=true)
  letI inst_armsOK (u:Nat):Decidable (armsOK u):=by unfold armsOK;infer_instance
  ∀ (m:Fin 4) (rows:List (Nat×Nat)) (hcert:cert m 3 0 3 3 3 0 rows)
    (hcover:∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 3 3 3 0 r s) rows=true∨armsOK (patMask 0 3 3 3 0 r s))
    (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (g:Fin 13 ↪ Fin 23) (he:∀ i j,edge 3 0 3 3 3 0 i j=true↔C.Adj (g i) (g j))
    (w:Fin 23) (hw:∀ i,g i≠w), targetGraph m ⊑ Cᶜ ∨
      (¬(C.Adj w (g 1) ∧ C.Adj w (g 2)) ∧
       ¬(C.Adj w (g 1) ∧ C.Adj w (g 3)) ∧
       ¬(C.Adj w (g 2) ∧ C.Adj w (g 3))) := by
  intro targetMask targetGraph code pairBit core edge tag coreInd pat patMask edgeS decodeS goodS subGate cert armsOK
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let IndBits (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (A:Fin 13→Bool):Prop :=
    ∀ i j,edge e a b c d q i j=true→¬(A i=true ∧ A j=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  letI inst_armsOK (u:Nat):Decidable (armsOK u):=by unfold armsOK;infer_instance
  have patMask_bit : ∀ (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13), (patMask a b c d q r s).testBit i.val=pat a b c d q r s i := @packed_patMask_bit
  have pattern_cover : ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (hel:eligible e a b c d q) (A:Fin 13→Bool)
      (h:IndBits e a b c d q A), ∃ r s:Fin 16,coreInd e r ∧ ∀ i:Fin 13,A i=true→pat a b c d q r s i=true := @packed_pattern_cover
  have bits_independent : ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (g:Fin 13 ↪ Fin 23) (he:∀ i j,edge e a b c d q i j=true↔C.Adj (g i) (g j))
      (w:Fin 23), IndBits e a b c d q (fun i=>decide (C.Adj w (g i))) := @packed_bits_independent
  have sub_gate_rescue : ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat))
      (hcert:cert m e a b c d q rows) (r s:Fin 16)
      (C:SimpleGraph (Fin 23)) (g:Fin 13 ↪ Fin 23) (he:∀ i j,C.Adj (g i) (g j)→edge e a b c d q i j=true)
      (w:Fin 23) (hw:∀ i,g i≠w) (hpat:∀ i,C.Adj w (g i)→pat a b c d q r s i=true)
      (hgate:subGate (patMask a b c d q r s) rows=true), targetGraph m ⊑ Cᶜ := @packed_sub_gate_rescue
  have star_rescue_or_arms (m:Fin 4) (rows:List (Nat×Nat)) (hcert:cert m 3 0 3 3 3 0 rows)
      (hcover:∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 3 3 3 0 r s) rows=true∨armsOK (patMask 0 3 3 3 0 r s))
      (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (g:Fin 13 ↪ Fin 23) (he:∀ i j,edge 3 0 3 3 3 0 i j=true↔C.Adj (g i) (g j))
      (w:Fin 23) (hw:∀ i,g i≠w):
      targetGraph m ⊑ Cᶜ ∨
        (¬(C.Adj w (g 1) ∧ C.Adj w (g 2)) ∧
         ¬(C.Adj w (g 1) ∧ C.Adj w (g 3)) ∧
         ¬(C.Adj w (g 2) ∧ C.Adj w (g 3))) := by
    obtain ⟨r,s,hind,hpat⟩:=pattern_cover 3 0 3 3 3 0 (by decide) _ (bits_independent 3 0 3 3 3 0 C ht g he w)
    rcases hcover r s hind with hg|hb
    · exact Or.inl (sub_gate_rescue m 3 0 3 3 3 0 rows hcert r s C g (fun i j=>(he i j).mpr) w hw (fun i hi=>hpat i (decide_eq_true hi)) hg)
    · right
      have hbit (i:Fin 13) (hi:C.Adj w (g i)) : (patMask 0 3 3 3 0 r s).testBit i.val=true:= (patMask_bit _ _ _ _ _ _ _ i).trans (hpat i (decide_eq_true hi))
      exact ⟨fun h=>hb.1 ⟨hbit 1 h.1,hbit 2 h.2⟩,fun h=>hb.2.1 ⟨hbit 1 h.1,hbit 3 h.2⟩,fun h=>hb.2.2 ⟨hbit 2 h.1,hbit 3 h.2⟩⟩
  exact @star_rescue_or_arms

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_swap_inj :
  let swapIndex : Fin 10→Fin 13 := ![0,4,5,6,7,8,9,10,11,12]
  Function.Injective swapIndex := by
  intro swapIndex
  have swap_inj:Function.Injective swapIndex:=by decide
  exact @swap_inj

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_swap_indep :
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let swapIndex : Fin 10→Fin 13 := ![0,4,5,6,7,8,9,10,11,12]
  ∀ i j:Fin 10,edge 3 0 3 3 3 0 (swapIndex i) (swapIndex j)=false := by
  intro code pairBit core edge swapIndex
  have swap_indep : ∀ i j:Fin 10,edge 3 0 3 3 3 0 (swapIndex i) (swapIndex j)=false:=by decide
  exact @swap_indep

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_swap_out :
  let swapIndex : Fin 10→Fin 13 := ![0,4,5,6,7,8,9,10,11,12]
  ∀ (i:Fin 13) (h:∀ j:Fin 10,swapIndex j≠i), i=1∨i=2∨i=3 := by
  intro swapIndex
  have swap_out (i:Fin 13) (h:∀ j:Fin 10,swapIndex j≠i):i=1∨i=2∨i=3:=by
    revert i
    decide
  exact @swap_out

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_image_independent :
  ∀ {n:Nat} (C:SimpleGraph (Fin 23)) (f:Fin n ↪ Fin 23)
    (h:∀ i j,¬C.Adj (f i) (f j)), C.IsIndepSet ((univ.image f : Finset (Fin 23)) : Set (Fin 23)) := by
  have image_independent {n:Nat} (C:SimpleGraph (Fin 23)) (f:Fin n ↪ Fin 23)
      (h:∀ i j,¬C.Adj (f i) (f j)):C.IsIndepSet ((univ.image f : Finset (Fin 23)) : Set (Fin 23)):=by
    classical
    intro u hu v hv hne had
    change u∈univ.image f at hu
    change v∈univ.image f at hv
    obtain ⟨i,_,hi⟩:=mem_image.mp hu
    obtain ⟨j,_,hj⟩:=mem_image.mp hv
    rw [←hi,←hj] at had
    exact h i j had
  exact @image_independent

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_star_swap :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let armsOK (u:Nat):Prop :=
    ¬(u.testBit 1=true∧u.testBit 2=true) ∧
    ¬(u.testBit 1=true∧u.testBit 3=true) ∧
    ¬(u.testBit 2=true∧u.testBit 3=true)
  letI inst_armsOK (u:Nat):Decidable (armsOK u):=by unfold armsOK;infer_instance
  ∀ (m:Fin 4) (rows:List (Nat×Nat)) (hcert:cert m 3 0 3 3 3 0 rows)
    (hcover:∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 3 3 3 0 r s) rows=true∨armsOK (patMask 0 3 3 3 0 r s))
    (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 23)) (hI:C.IsIndepSet (S : Set (Fin 23)))
    (g:Fin 13 ↪ Fin 23) (hg:univ.image g=univ\S)
    (he:∀ i j,edge 3 0 3 3 3 0 i j=true↔C.Adj (g i) (g j))
    (hMin:∀ W:Finset (Fin 23),W.card=10→C.IsIndepSet (W : Set (Fin 23))→
      4≤(((univ : Finset (Fin 23))\W).filter (branch C ((univ : Finset (Fin 23))\W))).card), targetGraph m ⊑ Cᶜ := by
  intro targetMask targetGraph branch code pairBit core edge tag coreInd pat patMask edgeS decodeS goodS subGate cert armsOK
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  letI inst_armsOK (u:Nat):Decidable (armsOK u):=by unfold armsOK;infer_instance
  let swapIndex : Fin 10→Fin 13 := ![0,4,5,6,7,8,9,10,11,12]
  have star_rescue_or_arms : ∀ (m:Fin 4) (rows:List (Nat×Nat)) (hcert:cert m 3 0 3 3 3 0 rows)
      (hcover:∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 3 3 3 0 r s) rows=true∨armsOK (patMask 0 3 3 3 0 r s))
      (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (g:Fin 13 ↪ Fin 23) (he:∀ i j,edge 3 0 3 3 3 0 i j=true↔C.Adj (g i) (g j))
      (w:Fin 23) (hw:∀ i,g i≠w), targetGraph m ⊑ Cᶜ ∨
        (¬(C.Adj w (g 1) ∧ C.Adj w (g 2)) ∧
         ¬(C.Adj w (g 1) ∧ C.Adj w (g 3)) ∧
         ¬(C.Adj w (g 2) ∧ C.Adj w (g 3))) := @packed_star_rescue_or_arms
  have swap_inj : Function.Injective swapIndex := @packed_swap_inj
  have swap_indep : ∀ i j:Fin 10,edge 3 0 3 3 3 0 (swapIndex i) (swapIndex j)=false := @packed_swap_indep
  have swap_out : ∀ (i:Fin 13) (h:∀ j:Fin 10,swapIndex j≠i), i=1∨i=2∨i=3 := @packed_swap_out
  have image_independent : ∀ {n:Nat} (C:SimpleGraph (Fin 23)) (f:Fin n ↪ Fin 23)
      (h:∀ i j,¬C.Adj (f i) (f j)), C.IsIndepSet ((univ.image f : Finset (Fin 23)) : Set (Fin 23)) := @packed_image_independent
  have star_swap (m:Fin 4) (rows:List (Nat×Nat)) (hcert:cert m 3 0 3 3 3 0 rows)
      (hcover:∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 3 3 3 0 r s) rows=true∨armsOK (patMask 0 3 3 3 0 r s))
      (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (S:Finset (Fin 23)) (hI:C.IsIndepSet (S : Set (Fin 23)))
      (g:Fin 13 ↪ Fin 23) (hg:univ.image g=univ\S)
      (he:∀ i j,edge 3 0 3 3 3 0 i j=true↔C.Adj (g i) (g j))
      (hMin:∀ W:Finset (Fin 23),W.card=10→C.IsIndepSet (W : Set (Fin 23))→
        4≤(((univ : Finset (Fin 23))\W).filter (branch C ((univ : Finset (Fin 23))\W))).card):
      targetGraph m ⊑ Cᶜ := by
    classical
    by_contra hn
    have hmem (i:Fin 13):g i∉S:=by
      have hh:g i∈univ.image g:=mem_image.mpr ⟨i,mem_univ _,rfl⟩
      rw [hg] at hh;exact (mem_sdiff.mp hh).2
    have hno (w:Fin 23) (hw:w∈S) := (star_rescue_or_arms m rows hcert hcover C ht g he w (fun i h=>hmem i (h.symm ▸ hw))).resolve_left hn
    let y:Fin 10 ↪ Fin 23:=⟨g ∘ swapIndex,g.injective.comp swap_inj⟩
    let W:Finset (Fin 23):=univ.image y
    have hW:W.card=10:=by simp [W,card_image_of_injective _ y.injective]
    have hWi:C.IsIndepSet (W : Set (Fin 23)):=by
      change C.IsIndepSet ((univ.image y : Finset (Fin 23)) : Set (Fin 23))
      apply image_independent C y
      intro i j had
      change C.Adj (g (swapIndex i)) (g (swapIndex j)) at had
      exact Bool.noConfusion ((swap_indep i j).symm.trans ((he (swapIndex i) (swapIndex j)).mpr had))
    let U:=(univ : Finset (Fin 23))\W
    have hcases (v:Fin 23) (hv:v∈U):v∈S∨v=g 1∨v=g 2∨v=g 3:=by
      by_cases hs:v∈S
      · exact Or.inl hs
      have hT:v∈univ.image g:=by rw [hg];exact mem_sdiff.mpr ⟨mem_univ _,hs⟩
      obtain ⟨i,_,rfl⟩:=mem_image.mp hT
      have h:∀ j:Fin 10,swapIndex j≠i:=by
        intro j hj
        apply (mem_sdiff.mp hv).2
        exact mem_image.mpr ⟨j,mem_univ _,congrArg g hj⟩
      rcases swap_out i h with rfl|rfl|rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hold (s:Fin 23) (hs:s∈S) (v:Fin 23) (hv:v∈U) (had:C.Adj s v):v=g 1∨v=g 2∨v=g 3:=by
      rcases hcases v hv with hvS|h
      · exact (hI hs hvS had.ne had).elim
      · exact h
    have hsub:U.filter (branch C U)⊆({g 1,g 2,g 3}:Finset (Fin 23)):=by
      intro v hv
      obtain ⟨hvU,u,hu,z,hz,hn,ha,hb⟩:=mem_filter.mp hv
      rcases hcases v hvU with hvS|rfl|rfl|rfl
      · have hno':=hno v hvS
        rcases hold v hvS u hu ha with rfl|rfl|rfl <;>
          rcases hold v hvS z hz hb with rfl|rfl|rfl
        all_goals first
          | exact (hn rfl).elim
          | exact (hno'.1 ⟨ha,hb⟩).elim
          | exact (hno'.1 ⟨hb,ha⟩).elim
          | exact (hno'.2.1 ⟨ha,hb⟩).elim
          | exact (hno'.2.1 ⟨hb,ha⟩).elim
          | exact (hno'.2.2 ⟨ha,hb⟩).elim
          | exact (hno'.2.2 ⟨hb,ha⟩).elim
      · simp
      · simp
      · simp
    have hh:=card_le_card hsub
    have hm:=hMin W hW hWi
    change 4≤(U.filter (branch C U)).card at hm
    have hc:({g 1,g 2,g 3}:Finset (Fin 23)).card≤3:=by
      calc
        _ ≤ ({g 2,g 3}:Finset (Fin 23)).card+1 := card_insert_le _ _
        _ ≤ 3 := by
          have hh':({g 2,g 3}:Finset (Fin 23)).card≤({g 3}:Finset (Fin 23)).card+1 := card_insert_le _ _
          rw [card_singleton] at hh'
          omega
    omega
  exact @star_swap

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_no_alphaBad :
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  ∀ (C:SimpleGraph (Fin 23))
    (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
    (g:Fin 13 ↪ Fin 23) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat)
    (he:∀ i j,C.Adj (g i) (g j)→edge e a b c d q i j=true)
    (hn:alphaBad e a b c d q n), False := by
  intro code pairBit core edge alphaBad
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  have image_independent : ∀ {n:Nat} (C:SimpleGraph (Fin 23)) (f:Fin n ↪ Fin 23)
      (h:∀ i j,¬C.Adj (f i) (f j)), C.IsIndepSet ((univ.image f : Finset (Fin 23)) : Set (Fin 23)) := @packed_image_independent
  have no_alphaBad (C:SimpleGraph (Fin 23))
      (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
      (g:Fin 13 ↪ Fin 23) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat)
      (he:∀ i j,C.Adj (g i) (g j)→edge e a b c d q i j=true)
      (hn:alphaBad e a b c d q n):False := by
    classical
    let f:Fin 11 ↪ Fin 23:=⟨g ∘ (fun i=>Fin.ofNat 13 (n/16^i.val%16)),g.injective.comp hn.1⟩
    let W:Finset (Fin 23):=univ.image f
    have hW:W.card=11:=by simp [W,card_image_of_injective _ f.injective]
    have hI:C.IsIndepSet (W : Set (Fin 23)):=by
      change C.IsIndepSet ((univ.image f : Finset (Fin 23)) : Set (Fin 23))
      apply image_independent C f
      intro i j had
      let vi:Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
      let vj:Fin 13:=Fin.ofNat 13 (n/16^j.val%16)
      change C.Adj (g vi) (g vj) at had
      exact Bool.noConfusion ((hn.2 i j).symm.trans (he vi vj had))
    have hh:=ha W hI
    omega
  exact @no_alphaBad

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_table_cover_rows :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (h:eligible e a b c d q) (hs:sorted e a b c d) (rs:List Row)
    (hvalid:rs.all (fun r=>decide (rowCheck e a r))=true) (hcomplete:keys rs=grid e a), (∃ n,alphaBad e a b c d q n) ∨ (∃ n,good m e a b c d q n) ∨ exceptional m e a b c d q := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  have mem_grid : ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (hel:eligible e a b c d q) (hs:sorted e a b c d), (b,c,d,q)∈grid e a := @packed_mem_grid
  have table_cover_rows (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (h:eligible e a b c d q) (hs:sorted e a b c d) (rs:List Row)
      (hvalid:rs.all (fun r=>decide (rowCheck e a r))=true) (hcomplete:keys rs=grid e a):
      (∃ n,alphaBad e a b c d q n) ∨ (∃ n,good m e a b c d q n) ∨ exceptional m e a b c d q := by
    have hh: (b,c,d,q)∈keys (rs):=by rw [hcomplete];exact mem_grid e a b c d q h hs
    obtain ⟨r,hr,he⟩:=List.mem_map.mp hh
    have hv:=of_decide_eq_true (List.all_eq_true.mp hvalid r hr)
    have hb:r.1=b:=congrArg Prod.fst he
    have hc:r.2.1=c:=congrArg (fun x=>x.2.1) he
    have hd:r.2.2.1=d:=congrArg (fun x=>x.2.2.1) he
    have hq:r.2.2.2.1=q:=congrArg (fun x=>x.2.2.2) he
    unfold rowCheck at hv
    rw [hb,hc,hd,hq] at hv
    rcases hv with ha|hm
    · exact Or.inl ⟨_,ha⟩
    · rcases hm m with hg|hx
      · exact Or.inr (Or.inl ⟨_,hg⟩)
      · exact Or.inr (Or.inr hx)
  exact @table_cover_rows

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows0_2:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 0 2 r))=true ∧ keys rs=grid 0 2 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows0_2_p0:List Row:=[⟨2,2,2,0,![145935415210593,98426880160353,216924222400353,145839026153313],0⟩,
⟨2,2,3,0,![93012373564218,101930716566438,92809028399523,110511014746938],0⟩]
  have hv0:rows0_2_p0.all (fun r=>decide (rowCheck 0 2 r))=true:=by decide
  have hc:keys (rows0_2_p0)=grid 0 2:=by decide
  refine ⟨rows0_2_p0,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact hv0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows1_1:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 1 1 r))=true ∧ keys rs=grid 1 1 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows1_1_p0:List Row:=[⟨1,2,2,0,![146942836437858,186387811890018,223906604005218,152032207517538],0⟩,
⟨1,2,2,1,![146556037722978,80860213769058,216061456126818,147037153212258],0⟩,
⟨1,2,3,0,![92866532315523,223481417066808,223502869887363,95961426303363],0⟩,
⟨1,2,3,1,![100562979557763,81988186219398,130057276989496,95431795808643],0⟩,
⟨1,2,4,0,![177528928306068,222725581222788,216218605171608,77316973111608],0⟩,
⟨1,2,5,0,![200840328660240,184072827716880,205152476079120,111328798417816],0⟩,
⟨1,3,3,0,![216231019329318,79651708482153,216129387078498,99272595347298],0⟩,
⟨1,3,4,0,![95284802072836,83156351263638,148890695551801,77315900422713],0⟩,
⟨2,2,2,0,![128270214062673,202811748475473,223516711921233,128178110080593],0⟩,
⟨2,2,2,1,![135966661304913,79696510935633,111672560231282,133915524736593],0⟩]
  let rows1_1_p10:List Row:=[⟨2,2,3,0,![216084660312633,223907502494613,215881030984083,92851970382393],0⟩,
⟨2,2,4,0,![194094517490597,118336149504917,111837729833897,117968851834263],0⟩,
⟨2,3,3,0,![163161986265738,80836056265338,111740491182962,100376667101223],0⟩,
⟨3,2,2,0,![216303991752213,219235434963288,216099051704913,145839028250133],0⟩,
⟨3,2,3,0,![128196925935978,78512750539098,130121405864867,153153223337493],0⟩,
⟨4,2,2,0,![198348162245522,119526914040722,148868948507282,183921266600283],0⟩]
  have hv0:rows1_1_p0.all (fun r=>decide (rowCheck 1 1 r))=true:=by decide
  have hv1:rows1_1_p10.all (fun r=>decide (rowCheck 1 1 r))=true:=by decide
  have hc:keys (rows1_1_p0++rows1_1_p10)=grid 1 1:=by decide
  refine ⟨rows1_1_p0++rows1_1_p10,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨hv0,hv1⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows1_2:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 1 2 r))=true ∧ keys rs=grid 1 2 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows1_2_p0:List Row:=[⟨2,2,2,0,![145935415210593,98426880160353,216924222400353,145839026153313],0⟩,
⟨2,2,3,0,![93012373564218,101930716566438,92809028399523,110511014746938],0⟩,
⟨3,2,2,0,![93231705003798,97258649035113,93027049120353,163498072614678],0⟩]
  have hv0:rows1_2_p0.all (fun r=>decide (rowCheck 1 2 r))=true:=by decide
  have hc:keys (rows1_2_p0)=grid 1 2:=by decide
  refine ⟨rows1_2_p0,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact hv0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows2_0:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 2 0 r))=true ∧ keys rs=grid 2 0 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows2_0_p0:List Row:=[⟨1,1,2,0,![76595566113123,181736365519203,205152470701923,83192582379363],0⟩,
⟨1,1,2,1,![76668547002723,181731285168483,223912082544483,83192582379363],0⟩,
⟨1,1,2,2,![76736998044003,216915639431523,215954085999362,81066573567843],0⟩,
⟨1,1,3,0,![76595566113123,223928121825078,223928090367843,82007077427043],0⟩,
⟨1,1,3,1,![76663765496163,202832721625953,223508643873078,76595418634083],0⟩,
⟨1,1,3,2,![98364359868993,79687425794912,130105510367760,83191575745398],0⟩,
⟨1,1,4,0,![145913671672698,202801313583978,223919500007478,204864647956278],0⟩,
⟨1,1,4,1,![99463869465153,220429350376292,216057157882742,217405108355958],0⟩,
⟨1,1,5,0,![223928981464080,223928981464080,198465240273782,198266994656118],0⟩,
⟨1,1,5,1,![186399109489680,186399109489680,148797689475600,167661218906640],0⟩]
  let rows2_0_p10:List Row:=[⟨1,1,6,0,![223928981464080,223928981464080,186181656994320,223928981471760],0⟩,
⟨1,1,7,0,![223928981464080,223928981464080,186181656994320,223928981471760],0⟩,
⟨1,2,2,0,![128272612549458,185241054569298,223927809291858,134779323823698],0⟩,
⟨1,2,2,1,![128340811932498,202832720520018,223689031713618,128272448370258],0⟩,
⟨1,2,2,2,![80845188260178,77350963786247,111573782004481,78793386169938],0⟩,
⟨1,2,3,0,![81798400541043,223893464373303,223910623275123,77677750458483],0⟩,
⟨1,2,3,1,![81798400541043,221557157143413,216030038557442,76666823579763],0⟩,
⟨1,2,4,0,![159863726699403,221557064835963,223841903616903,199294043199543],0⟩,
⟨1,2,4,1,![170699560612741,80864681993072,111672556823431,71242277558327],0⟩,
⟨1,2,5,0,![83192583770370,223928932242720,111672556823431,111058002547591],0⟩]
  let rows2_0_p20:List Row:=[⟨1,2,6,0,![83192583770370,223928932242720,205135293084930,83192584738050],0⟩,
⟨1,3,2,0,![82017710203218,223893484176933,223923509106258,80989186889298],0⟩,
⟨1,3,2,1,![82017710203218,219220695134808,215954079969872,79966180415058],0⟩,
⟨1,3,3,0,![223854569432613,201628494410328,223756962665298,81057370543698],0⟩,
⟨1,3,3,1,![216879065373571,77360052908552,130089376958851,202592055051813],0⟩,
⟨1,3,4,0,![182794289906581,222725322187653,219236953360771,216884888119608],0⟩,
⟨1,3,5,0,![110680425452040,182904595956225,111739950904216,111058265809816],0⟩,
⟨1,4,2,0,![124971678716523,219220671038043,223721645834853,203692104644133],0⟩,
⟨1,4,2,1,![171959881777921,117190460916481,148871278310401,165324221199361],0⟩,
⟨1,4,3,0,![130017731847571,219220693103193,220410290051731,221284022253093],0⟩]
  let rows2_0_p30:List Row:=[⟨1,4,4,0,![200386409894821,135955110478741,148868210297491,111057197054521],0⟩,
⟨1,5,2,0,![186400619447041,153552754656001,221583364469761,186400613544961],0⟩,
⟨1,5,3,0,![130017682568611,167633653340986,167633731984291,127958107577251],0⟩,
⟨1,6,2,0,![203992269669121,154720448889601,186398993495041,203992262784001],0⟩,
⟨2,2,2,0,![117202082288193,201669270327873,223924448535873,117114257483073],0⟩,
⟨2,2,2,1,![117202082288193,219261187936833,216916152522242,115150552507713],0⟩,
⟨2,2,3,0,![223708226144568,222769050882948,223504312652163,82887628364088],0⟩,
⟨2,2,3,1,![188523917116308,78528281915912,92958037021442,77839615727928],0⟩,
⟨2,2,4,0,![217016836962632,99595052262272,216881741588867,99822345524358],0⟩,
⟨2,2,5,0,![186325015398465,223928698348560,204963495309825,184265953608705],0⟩]
  let rows2_0_p40:List Row:=[⟨2,3,2,0,![223927537780518,220433445360228,223516711932258,83098129995558],0⟩,
⟨2,3,2,1,![153558856786548,96120465883652,92882077385312,81138970597158],0⟩,
⟨2,3,3,0,![154292861952633,220401000657513,216919658964482,82230160725798],0⟩,
⟨2,3,4,0,![148709423397481,96090423177737,148849693510291,99272859809312],0⟩,
⟨2,4,2,0,![149233946150401,221584784962576,92886338863712,97614182945898],0⟩,
⟨2,4,3,0,![130542201062416,148890305541136,148891957048321,153359383618561],0⟩,
⟨2,5,2,0,![149306927040001,186400698086416,186400619443201,154462653342721],0⟩,
⟨3,3,2,0,![119547078656343,218090817724743,218065079412482,185575108457748],0⟩,
⟨3,3,3,0,![111850507740992,97257061560842,111371122947842,100375056910112],0⟩,
⟨3,4,2,0,![97629881565511,164139359756551,92957759541872,93130668474992],0⟩]
  have hv0:rows2_0_p0.all (fun r=>decide (rowCheck 2 0 r))=true:=by decide
  have hv1:rows2_0_p10.all (fun r=>decide (rowCheck 2 0 r))=true:=by decide
  have hv2:rows2_0_p20.all (fun r=>decide (rowCheck 2 0 r))=true:=by decide
  have hv3:rows2_0_p30.all (fun r=>decide (rowCheck 2 0 r))=true:=by decide
  have hv4:rows2_0_p40.all (fun r=>decide (rowCheck 2 0 r))=true:=by decide
  have hc:keys (rows2_0_p0++rows2_0_p10++rows2_0_p20++rows2_0_p30++rows2_0_p40)=grid 2 0:=by decide
  refine ⟨rows2_0_p0++rows2_0_p10++rows2_0_p20++rows2_0_p30++rows2_0_p40,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩,hv4⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows2_1:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 2 1 r))=true ∧ keys rs=grid 2 1 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows2_1_p0:List Row:=[⟨1,1,2,0,![95287259595123,182904592433523,205156698626163,100784702363763],0⟩,
⟨1,1,2,1,![95334492701043,77350963413363,223504345929843,100376764356723],0⟩,
⟨1,1,2,2,![94883521134963,77350963413363,148871278006800,99829156026483],0⟩,
⟨1,1,3,0,![95265790001523,223906932267063,223906885081203,99259961120883],0⟩,
⟨1,1,3,1,![94878991286643,80860214874993,215885363188023,95360123476083],0⟩,
⟨1,1,4,0,![164609665364868,203969814176628,223511747602743,198336315496503],0⟩,
⟨1,1,4,1,![118228448481873,167571046552065,148870709686800,77840415560583],0⟩,
⟨1,1,5,0,![223928979432720,204963497398785,186254671245840,76290191954823],0⟩,
⟨1,1,6,0,![223928979432720,204963497398785,186254671245840,223928980365840],0⟩,
⟨1,2,2,0,![146942836437858,186387811890018,223906604005218,152032207517538],0⟩]
  let rows2_1_p10:List Row:=[⟨1,2,2,1,![146556037722978,80860213769058,216061456126818,147037153212258],0⟩,
⟨1,2,3,0,![92866532315523,223481417066808,223502869887363,95961426303363],0⟩,
⟨1,2,3,1,![100562979557763,81988186219398,130057276989496,95431795808643],0⟩,
⟨1,2,4,0,![177528928306068,222725581222788,216218605171608,77316973111608],0⟩,
⟨1,2,5,0,![223928945940000,184072827851265,205156767586080,111328798417816],0⟩,
⟨1,3,2,0,![93085841977698,223481436870438,223515755718498,99272862734178],0⟩,
⟨1,3,2,1,![100782289219938,79651724210793,148871278310416,98731152643938],0⟩,
⟨1,3,3,0,![216231019329318,79651708482153,216129387078498,99272595347298],0⟩,
⟨1,3,4,0,![95284802072836,83156351263638,148890695551801,77315900422713],0⟩,
⟨1,4,2,0,![142636880323188,220389187424868,216098347389558,81715034556198],0⟩]
  let rows2_1_p20:List Row:=[⟨1,4,3,0,![167633670114106,79651722179178,148869088021411,81715034556198],0⟩,
⟨1,5,2,0,![171006920705296,154720448759056,167631076930576,186399109370896],0⟩,
⟨2,2,2,0,![128270214062673,202811748475473,223516711921233,128178110080593],0⟩,
⟨2,2,2,1,![135966661304913,79696510935633,111689744229122,133915524736593],0⟩,
⟨2,2,3,0,![216084660312633,223907502494613,215881030984083,92851970382393],0⟩,
⟨2,2,4,0,![76593070911527,100760046543767,111837729833897,117968851834263],0⟩,
⟨2,3,2,0,![216303971948583,221571896971893,215893430264178,93062472013863],0⟩,
⟨2,3,3,0,![163161986265738,80836056265338,111757675180802,100376667101223],0⟩,
⟨2,4,2,0,![149306928092161,186400695010576,111648920343152,115760689255803],0⟩,
⟨3,3,2,0,![128416202969448,78525873332568,130104167086082,203721614833173],0⟩]
  have hv0:rows2_1_p0.all (fun r=>decide (rowCheck 2 1 r))=true:=by decide
  have hv1:rows2_1_p10.all (fun r=>decide (rowCheck 2 1 r))=true:=by decide
  have hv2:rows2_1_p20.all (fun r=>decide (rowCheck 2 1 r))=true:=by decide
  have hc:keys (rows2_1_p0++rows2_1_p10++rows2_1_p20)=grid 2 1:=by decide
  refine ⟨rows2_1_p0++rows2_1_p10++rows2_1_p20,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨hv0,hv1⟩,hv2⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows2_2:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 2 2 r))=true ∧ keys rs=grid 2 2 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows2_2_p0:List Row:=[⟨1,1,2,0,![113961777402243,184055643672963,204886115752323,118359709587843],0⟩,
⟨1,1,2,1,![113613891342723,78523751633283,216911856408963,111376193427843],0⟩,
⟨1,1,3,0,![113613891342723,223563620161848,223563557247363,111358884059523],0⟩,
⟨1,1,3,1,![113575135973763,82032892994433,92813361586488,114122956609923],0⟩,
⟨1,1,4,0,![182893342196628,99585198502788,216919242291768,92851936536888],0⟩,
⟨1,1,5,0,![83192582709270,180499415257110,186327682548240,77458684224408],0⟩,
⟨1,2,2,0,![165290937779058,99595113825138,223563276171378,164131130456178],0⟩,
⟨1,2,2,1,![165252182410098,82032891888498,92985159623538,165799986346098],0⟩,
⟨1,2,3,0,![110531733463443,216884616854073,216910363593363,114657412717203],0⟩,
⟨1,2,4,0,![195194012472228,100748795298708,93146585809833,78483326286393],0⟩]
  let rows2_2_p10:List Row:=[⟨1,3,2,0,![110751043125618,216884636657703,216923249424498,117968849148018],0⟩,
⟨1,3,3,0,![93158748309543,80820217524858,93053090575218,117968849148018],0⟩,
⟨1,4,2,0,![160301964489348,98412401500788,93026328027783,82881387730983],0⟩,
⟨2,2,2,0,![145935415210593,98426880160353,216924222400353,145839026153313],0⟩,
⟨2,2,3,0,![93012373564218,101930716566438,92809028399523,110511014746938],0⟩,
⟨2,3,2,0,![93231685200168,99595111043718,92821427679618,110721516378408],0⟩]
  have hv0:rows2_2_p0.all (fun r=>decide (rowCheck 2 2 r))=true:=by decide
  have hv1:rows2_2_p10.all (fun r=>decide (rowCheck 2 2 r))=true:=by decide
  have hc:keys (rows2_2_p0++rows2_2_p10)=grid 2 2:=by decide
  refine ⟨rows2_2_p0++rows2_2_p10,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨hv0,hv1⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows2_3:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 2 3 r))=true ∧ keys rs=grid 2 3 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows2_3_p0:List Row:=[⟨1,1,2,0,![132378597171603,114855130603923,200492364274323,135677018774163],0⟩,
⟨1,1,2,1,![132303996232083,79696445481363,111363320388243,128971081652883],0⟩,
⟨1,1,3,0,![132305506181523,218066347301433,218066268658323,128955359894163],0⟩,
⟨1,1,4,0,![201589235225508,100753598432148,111370690480953,92919063231033],0⟩,
⟨1,2,2,0,![183982552617858,100763262096258,218065987582338,181727606290818],0⟩,
⟨1,2,3,0,![128196834341283,111331770141498,111361810799523,133351794809763],0⟩,
⟨1,3,2,0,![128416144003458,111331789945128,111374696630658,136663231240578],0⟩,
⟨2,2,2,0,![163600516088433,99593517498993,111375686379633,163498337904753],0⟩]
  have hv0:rows2_3_p0.all (fun r=>decide (rowCheck 2 3 r))=true:=by decide
  have hc:keys (rows2_3_p0)=grid 2 3:=by decide
  refine ⟨rows2_3_p0,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact hv0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows2_4:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 2 4 r))=true ∧ keys rs=grid 2 4 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows2_4_p0:List Row:=[⟨1,1,2,0,![151070227739043,116023294603683,130127915129763,148871159356323],0⟩,
⟨1,1,3,0,![150995862729123,130105702357818,130105607986083,146550498794403],0⟩,
⟨1,2,2,0,![202672909165458,101930152076178,130105326910098,199322745191058],0⟩]
  have hv0:rows2_4_p0.all (fun r=>decide (rowCheck 2 4 r))=true:=by decide
  have hc:keys (rows2_4_p0)=grid 2 4:=by decide
  refine ⟨rows2_4_p0,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact hv0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows2_5:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 2 5 r))=true ∧ keys rs=grid 2 5 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows2_5_p0:List Row:=[⟨1,1,2,0,![169760851673523,117190451970483,130131136421043,166462272707763],0⟩]
  have hv0:rows2_5_p0.all (fun r=>decide (rowCheck 2 5 r))=true:=by decide
  have hc:keys (rows2_5_p0)=grid 2 5:=by decide
  refine ⟨rows2_5_p0,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact hv0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows3_0:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 3 0 r))=true ∧ keys rs=grid 3 0 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows3_0_p0:List Row:=[⟨1,1,1,0,![200840328729153,204894778044993,204894778044993,223928981344833],0⟩,
⟨1,1,1,1,![200840328729153,204894778044993,186194541818433,205165342970433],0⟩,
⟨1,1,1,2,![218500697379393,223585938846273,223577366737473,203039334158913],0⟩,
⟨1,1,1,3,![114674730750722,79618706461442,0,118375146009153],0⟩,
⟨1,1,2,0,![76595566113123,181736365519203,205152470701923,83192582379363],0⟩,
⟨1,1,2,1,![76668547002723,181731285168483,223912082544483,83192582379363],0⟩,
⟨1,1,2,2,![76736998044003,216915639431523,215876776784432,81066573567843],0⟩,
⟨1,1,3,0,![76595566113123,223928121825078,223928090367843,82007077427043],0⟩,
⟨1,1,3,1,![76663765496163,202832721625953,223508643873078,76595418634083],0⟩,
⟨1,1,3,2,![98364359868993,148897030022160,130105510367760,83191575745398],0⟩]
  let rows3_0_p10:List Row:=[⟨1,1,4,0,![145913671672698,202801313583978,223919500007478,204864647956278],0⟩,
⟨1,1,4,1,![99463869465153,221583463752720,148798226276880,217405108355958],0⟩,
⟨1,1,5,0,![223928981464080,223928981464080,186181656994320,198266994656118],0⟩,
⟨1,1,5,1,![186399109489680,186399109489680,148797689475600,167661218906640],0⟩,
⟨1,1,6,0,![223928981464080,223928981464080,186181656994320,223928981471760],0⟩,
⟨1,1,7,0,![223928981464080,223928981464080,186181656994320,223928981471760],0⟩,
⟨1,2,2,0,![128272612549458,185241054569298,223927809291858,134779323823698],0⟩,
⟨1,2,2,1,![128340811932498,202832720520018,223689031713618,128272448370258],0⟩,
⟨1,2,2,2,![80845188260178,97288637203201,111359033966896,78793386169938],0⟩,
⟨1,2,3,0,![81798400541043,223893464373303,223910623275123,77677750458483],0⟩]
  let rows3_0_p20:List Row:=[⟨1,2,3,1,![81798400541043,221557157143413,216078632784752,76666823579763],0⟩,
⟨1,2,4,0,![159863726699403,221557064835963,223841903616903,199294043199543],0⟩,
⟨1,2,4,1,![84145546678530,186400585946400,167614492357890,93233563140871],0⟩,
⟨1,2,5,0,![83192583770370,223928932242720,205135293084930,83192584738050],0⟩,
⟨1,2,6,0,![83192583770370,223928932242720,205135293084930,83192584738050],0⟩,
⟨1,3,3,0,![223854569432613,201628494410328,223756962665298,81057370543698],0⟩,
⟨1,3,3,1,![163194658194181,98456884888321,130123739277616,202592055051813],0⟩,
⟨1,3,4,0,![110680425452040,222725322187653,130385732281216,216884888119608],0⟩,
⟨1,3,5,0,![110680425452040,182904595956225,205134018020610,223928981410080],0⟩,
⟨1,4,4,0,![0,118352534504341,130453394797456,111332007852601],0⟩]
  let rows3_0_p30:List Row:=[⟨2,2,2,0,![117202082288193,201669270327873,223924448535873,117114257483073],0⟩,
⟨2,2,2,1,![117202082288193,219261187936833,217173854688002,115150552507713],0⟩,
⟨2,2,3,0,![223708226144568,222769050882948,223504312652163,82887628364088],0⟩,
⟨2,2,3,1,![188523917116308,164152751579400,93006630200192,77839615727928],0⟩,
⟨2,2,4,0,![186325015398465,223928698348560,93006630200192,99822345524358],0⟩,
⟨2,2,5,0,![186325015398465,223928698348560,204963495309825,184265953608705],0⟩,
⟨2,3,3,0,![154292861952633,220401000657513,217241785639682,82230160725798],0⟩,
⟨2,3,4,0,![134501674713705,185216645399145,130449096946576,129075604333321],0⟩,
⟨3,3,3,0,![0,0,111757675180802,100376664179207],0⟩]
  have hv0:rows3_0_p0.all (fun r=>decide (rowCheck 3 0 r))=true:=by decide
  have hv1:rows3_0_p10.all (fun r=>decide (rowCheck 3 0 r))=true:=by decide
  have hv2:rows3_0_p20.all (fun r=>decide (rowCheck 3 0 r))=true:=by decide
  have hv3:rows3_0_p30.all (fun r=>decide (rowCheck 3 0 r))=true:=by decide
  have hc:keys (rows3_0_p0++rows3_0_p10++rows3_0_p20++rows3_0_p30)=grid 3 0:=by decide
  refine ⟨rows3_0_p0++rows3_0_p10++rows3_0_p20++rows3_0_p30,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows3_1:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 3 1 r))=true ∧ keys rs=grid 3 1 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows3_1_p0:List Row:=[⟨1,1,1,0,![201939837215313,204963494441553,204963494441553,223928932065873],0⟩,
⟨1,1,1,1,![201918383350353,204942040576593,180769999237713,204826058383953],0⟩,
⟨1,1,1,2,![219123753902673,215962658222673,215954086113873,81066575749713],0⟩,
⟨1,1,2,0,![95287259595123,182904592433523,205156698626163,100784702363763],0⟩,
⟨1,1,2,1,![95334492701043,77350963413363,223504345929843,100376764356723],0⟩,
⟨1,1,2,2,![94883521134963,77350963413363,148871278006800,99829156026483],0⟩,
⟨1,1,3,0,![95265790001523,223906932267063,223906885081203,99259961120883],0⟩,
⟨1,1,3,1,![94878991286643,80860214874993,215885363188023,95360123476083],0⟩,
⟨1,1,4,0,![164609665364868,203969814176628,223511747602743,198336315496503],0⟩,
⟨1,1,4,1,![118228448481873,167571046552065,148870709686800,77840415560583],0⟩]
  let rows3_1_p10:List Row:=[⟨1,1,5,0,![223928979432720,204963497398785,186254671245840,76290191954823],0⟩,
⟨1,1,6,0,![223928979432720,204963497398785,186254671245840,223928980365840],0⟩,
⟨1,2,2,0,![146942836437858,186387811890018,223906604005218,152032207517538],0⟩,
⟨1,2,2,1,![146556037722978,80860213769058,216061456126818,147037153212258],0⟩,
⟨1,2,3,0,![92866532315523,223481417066808,223502869887363,95961426303363],0⟩,
⟨1,2,3,1,![100562979557763,81988186219398,130057276989496,95431795808643],0⟩,
⟨1,2,4,0,![177528928306068,222725581222788,216218605171608,77316973111608],0⟩,
⟨1,2,5,0,![223928945940000,184072827851265,205156767586080,223928981410080],0⟩,
⟨1,3,3,0,![216231019329318,79651708482153,216129387078498,99272595347298],0⟩,
⟨1,3,4,0,![129372124176900,83156351263638,149148314743696,77315900422713],0⟩]
  let rows3_1_p20:List Row:=[⟨2,2,2,0,![128270214062673,202811748475473,223516711921233,128178110080593],0⟩,
⟨2,2,2,1,![135966661304913,79696510935633,111700469318432,133915524736593],0⟩,
⟨2,2,3,0,![216084660312633,223907502494613,215881030984083,92851970382393],0⟩,
⟨2,2,4,0,![223928979432720,182904596623620,111769211679632,117968851834263],0⟩,
⟨2,3,3,0,![163161986265738,80836056265338,111757675180802,100376667101223],0⟩]
  have hv0:rows3_1_p0.all (fun r=>decide (rowCheck 3 1 r))=true:=by decide
  have hv1:rows3_1_p10.all (fun r=>decide (rowCheck 3 1 r))=true:=by decide
  have hv2:rows3_1_p20.all (fun r=>decide (rowCheck 3 1 r))=true:=by decide
  have hc:keys (rows3_1_p0++rows3_1_p10++rows3_1_p20)=grid 3 1:=by decide
  refine ⟨rows3_1_p0++rows3_1_p10++rows3_1_p20,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨hv0,hv1⟩,hv2⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows3_2:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 3 2 r))=true ∧ keys rs=grid 3 2 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows3_2_p0:List Row:=[⟨1,1,1,0,![203039298515553,205032163652193,205032163652193,223928127812193],0⟩,
⟨1,1,1,1,![202674315424353,199513219805793,92882084573793,199332813042273],0⟩,
⟨1,1,1,2,![97082544452193,92890656682593,92882084573793,82237240603233],0⟩,
⟨1,1,2,0,![113961777402243,184055643672963,204886115752323,118359709587843],0⟩,
⟨1,1,2,1,![113613891342723,78523751633283,216911856408963,111376193427843],0⟩,
⟨1,1,3,0,![113613891342723,223563620161848,223563557247363,111358884059523],0⟩,
⟨1,1,3,1,![113575135973763,82032892994433,92813361586488,114122956609923],0⟩,
⟨1,1,4,0,![182893342196628,99585198502788,216919242291768,92851936536888],0⟩,
⟨1,1,5,0,![83192582709270,180499415257110,186327682548240,77458684224408],0⟩,
⟨1,2,2,0,![165290937779058,99595113825138,223563276171378,164131130456178],0⟩]
  let rows3_2_p10:List Row:=[⟨1,2,2,1,![165252182410098,82032891888498,92985159623538,165799986346098],0⟩,
⟨1,2,3,0,![110531733463443,216884616854073,216910363593363,114657412717203],0⟩,
⟨1,2,4,0,![195194012472228,100748795298708,93146585809833,78483326286393],0⟩,
⟨1,3,3,0,![93158748309543,80820217524858,93053090575218,117968849148018],0⟩,
⟨2,2,2,0,![145935415210593,98426880160353,216924222400353,145839026153313],0⟩,
⟨2,2,3,0,![93012373564218,101930716566438,92809028399523,110511014746938],0⟩]
  have hv0:rows3_2_p0.all (fun r=>decide (rowCheck 3 2 r))=true:=by decide
  have hv1:rows3_2_p10.all (fun r=>decide (rowCheck 3 2 r))=true:=by decide
  have hc:keys (rows3_2_p0++rows3_2_p10)=grid 3 2:=by decide
  refine ⟨rows3_2_p0++rows3_2_p10,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨hv0,hv1⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows3_3:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 3 3 r))=true ∧ keys rs=grid 3 3 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows3_3_p0:List Row:=[⟨1,1,1,0,![204125925245553,205087998292593,205087998292593,223915243962993],0⟩,
⟨1,1,1,1,![115812914659953,111621026951793,92955016245873,111376195617393],0⟩,
⟨1,1,2,0,![132378597171603,114855130603923,200492364274323,135677018774163],0⟩,
⟨1,1,2,1,![132303996232083,79696445481363,111363320388243,128971081652883],0⟩,
⟨1,1,3,0,![132305506181523,218066347301433,218066268658323,128955359894163],0⟩,
⟨1,1,4,0,![201589235225508,100753598432148,111370690480953,92919063231033],0⟩,
⟨1,2,2,0,![183982552617858,100763262096258,218065987582338,181727606290818],0⟩,
⟨1,2,3,0,![128196834341283,111331770141498,111361810799523,133351794809763],0⟩,
⟨2,2,2,0,![163600516088433,99593517498993,111375686379633,163498337904753],0⟩]
  have hv0:rows3_3_p0.all (fun r=>decide (rowCheck 3 3 r))=true:=by decide
  have hc:keys (rows3_3_p0)=grid 3 3:=by decide
  refine ⟨rows3_3_p0,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact hv0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows3_4:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 3 4 r))=true ∧ keys rs=grid 3 4 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows3_4_p0:List Row:=[⟨1,1,1,0,![205019278447233,201858182951553,201858182951553,223709086585473],0⟩,
⟨1,1,1,1,![116911101940353,111688422142593,93026689626753,111379166237313],0⟩,
⟨1,1,2,0,![151070227739043,116023294603683,130127915129763,148871159356323],0⟩,
⟨1,1,3,0,![150995862729123,130105702357818,130105607986083,146550498794403],0⟩,
⟨1,2,2,0,![202672909165458,101930152076178,130105326910098,199322745191058],0⟩]
  have hv0:rows3_4_p0.all (fun r=>decide (rowCheck 3 4 r))=true:=by decide
  have hc:keys (rows3_4_p0)=grid 3 4:=by decide
  refine ⟨rows3_4_p0,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact hv0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows3_5:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 3 5 r))=true ∧ keys rs=grid 3 5 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows3_5_p0:List Row:=[⟨1,1,1,0,![153342231945873,149150344360593,149150344360593,220410552754833],0⟩,
⟨1,1,2,0,![169760851673523,117190451970483,130131136421043,166462272707763],0⟩]
  have hv0:rows3_5_p0.all (fun r=>decide (rowCheck 3 5 r))=true:=by decide
  have hc:keys (rows3_5_p0)=grid 3 5:=by decide
  refine ⟨rows3_5_p0,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact hv0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows3_6:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 3 6 r))=true ∧ keys rs=grid 3 6 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows3_6_p0:List Row:=[⟨1,1,1,0,![154440938271393,149218258596513,149218258596513,167633995674273],0⟩]
  have hv0:rows3_6_p0.all (fun r=>decide (rowCheck 3 6 r))=true:=by decide
  have hc:keys (rows3_6_p0)=grid 3 6:=by decide
  refine ⟨rows3_6_p0,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact hv0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows4_1:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 4 1 r))=true ∧ keys rs=grid 4 1 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows4_1_p0:List Row:=[⟨1,1,1,0,![201939837212193,205032213665313,205156767970593,223928932066593],0⟩,
⟨1,1,1,1,![201918383347233,205010759800353,204813191558433,204826058384673],0⟩,
⟨1,1,1,2,![219123753899553,216031377446433,216014215545633,81066575750433],0⟩,
⟨1,1,2,0,![201939774297633,185241054696993,205156705056033,223927925433633],0⟩,
⟨1,1,2,1,![201531081315873,79687425676833,223504352359713,198641305478433],0⟩,
⟨1,1,2,2,![81944699819553,79687425676833,148738134085665,78939412849953],0⟩,
⟨1,1,3,0,![223906617694263,223906617694263,204811356674163,181843575523443],0⟩,
⟨1,1,3,1,![164148216427398,80860214858613,215883892560183,199435754252403],0⟩,
⟨1,1,4,0,![110532001239573,203985916371828,223511743670583,77316972320823],0⟩,
⟨1,1,4,1,![118228448481813,167433607337505,167635471041825,77316437545863],0⟩]
  let rows4_1_p10:List Row:=[⟨1,1,5,0,![198641305277985,204826058184225,205156770907425,77316705915783],0⟩,
⟨1,1,6,0,![198641305277985,204826058184225,205156770907425,223928979055905],0⟩,
⟨1,2,2,0,![180973756704018,223907788838433,204808141616658,180885931906578],0⟩,
⟨1,2,2,1,![82017710204178,215893839151398,216078638027538,79966180431378],0⟩,
⟨1,2,3,0,![198565945628193,198291067736358,223499263772178,203721636533778],0⟩,
⟨1,2,3,1,![93012830429478,80864698835793,130059315814456,203721629222418],0⟩,
⟨1,2,4,0,![93012830429478,82004292346758,216218605171608,77316973111608],0⟩,
⟨1,2,5,0,![198641305281810,223928924984865,205152472991250,205148048021010],0⟩,
⟨1,3,3,0,![216231080044113,219235440210453,216146568979218,222417893291553],0⟩,
⟨1,3,4,0,![128272612483605,83172457390998,130436216173456,99272859784998],0⟩]
  let rows4_1_p20:List Row:=[⟨2,2,1,0,![204823708849953,185219553833493,204816729323553,204825975747873],0⟩,
⟨2,2,1,1,![221322758268753,79691939983893,215743629461793,81066493113633],0⟩,
⟨2,2,2,0,![198638955943713,202811204055573,223506782853153,198546851001633],0⟩,
⟨2,2,2,1,![83190168168273,79696400650773,111552307495427,81138970686753],0⟩,
⟨2,2,3,0,![145862402929173,79685546844693,216025769083473,222417893356833],0⟩,
⟨2,2,4,0,![205145026090785,185240944771605,111769211679632,152049415825173],0⟩,
⟨2,3,1,0,![153150960333333,79661656085013,223499957856018,198615553701153],0⟩,
⟨2,3,1,1,![152058058707573,79661656085013,111362660077607,82237409558823],0⟩,
⟨2,3,2,0,![145935415276053,220403665900053,216215557989138,216206163673383],0⟩,
⟨2,3,3,0,![110750996111703,84340699046823,111552275055107,100376667101223],0⟩]
  let rows4_1_p30:List Row:=[⟨2,4,1,0,![199592174326532,79661923471893,216068710044273,216274866372903],0⟩,
⟨2,4,2,0,![76446771744827,98423582503547,111717472051847,220209993038613],0⟩,
⟨2,5,1,0,![182075330219056,165307829275696,186421837370416,101432957768327],0⟩,
⟨3,3,1,0,![119038147109208,78493661077848,216068978545233,216275886899733],0⟩,
⟨3,3,2,0,![110824022155608,78525873332568,130134492973442,203721614833173],0⟩,
⟨3,4,1,0,![217257291981572,81998571246213,130127896033832,76705728735528],0⟩]
  have hv0:rows4_1_p0.all (fun r=>decide (rowCheck 4 1 r))=true:=by decide
  have hv1:rows4_1_p10.all (fun r=>decide (rowCheck 4 1 r))=true:=by decide
  have hv2:rows4_1_p20.all (fun r=>decide (rowCheck 4 1 r))=true:=by decide
  have hv3:rows4_1_p30.all (fun r=>decide (rowCheck 4 1 r))=true:=by decide
  have hc:keys (rows4_1_p0++rows4_1_p10++rows4_1_p20++rows4_1_p30)=grid 4 1:=by decide
  refine ⟨rows4_1_p0++rows4_1_p10++rows4_1_p20++rows4_1_p30,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows4_2:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 4 2 r))=true ∧ keys rs=grid 4 2 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows4_2_p0:List Row:=[⟨2,2,2,0,![93158855239713,98426604171798,216914025949473,93062472107553],0⟩,
⟨2,2,3,0,![163527487095318,80857956594198,92953766498913,100376667194913],0⟩]
  have hv0:rows4_2_p0.all (fun r=>decide (rowCheck 4 2 r))=true:=by decide
  have hc:keys (rows4_2_p0)=grid 4 2:=by decide
  refine ⟨rows4_2_p0,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact hv0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows5_0_part0:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 5 0 r))=true ∧ keys rs=[(0,1,1,0),(0,1,1,1),(0,1,1,2),(0,1,1,3),(0,1,2,0),(0,1,2,1),(0,1,2,2),(0,1,2,3),(0,1,3,0),(0,1,3,1),(0,1,3,2),(0,1,4,0),(0,1,4,1),(0,1,4,2),(0,1,5,0),(0,1,5,1),(0,1,6,0),(0,1,6,1),(0,1,7,0),(0,1,8,0),(0,2,2,0),(0,2,2,1),(0,2,2,2),(0,2,3,0),(0,2,3,1),(0,2,3,2),(0,2,4,0),(0,2,4,1),(0,2,5,0),(0,2,5,1),(0,2,6,0),(0,2,7,0),(0,3,3,0),(0,3,3,1),(0,3,4,0),(0,3,4,1),(0,3,5,0),(0,3,6,0),(0,4,4,0),(0,4,5,0),(1,1,1,0),(1,1,1,1),(1,1,1,2),(1,1,1,3),(1,1,2,0),(1,1,2,1),(1,1,2,2),(1,1,3,0),(1,1,3,1),(1,1,3,2)] := by
  intro targetMask code pairBit core edge decode good alphaBad exceptional Row rowCheck Key keys
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows5_0_p0:List Row:=[⟨0,1,1,0,![100784770794258,204894778049298,223928981468178,100784770790418],0⟩,
⟨0,1,1,1,![96386775663378,184004108501778,205161064903698,100784770790418],0⟩,
⟨0,1,1,2,![96459756552978,183999028151058,223920676746258,100784770790418],0⟩,
⟨0,1,1,3,![96528207594258,219183382414098,216009920316976,98658761978898],0⟩,
⟨0,1,2,0,![100784769811218,182904596939538,223928981468178,100784770790418],0⟩,
⟨0,1,2,1,![97486285259538,182904596939538,223928981468178,99612232135698],0⟩,
⟨0,1,2,2,![97554484642578,200496262890258,223577366618898,97486223324178],0⟩,
⟨0,1,2,3,![151067903543058,77350963802881,111621026387745,146962570245138],0⟩,
⟨0,1,3,0,![186097384253523,223927809287733,223927919388243,180945944020563],0⟩,
⟨0,1,3,1,![169604709836883,223924869076533,223894902883923,163422477452883],0⟩]
  let rows5_0_p10:List Row:=[⟨0,1,3,2,![169604709836883,219252101751633,215601898876981,160229170316883],0⟩,
⟨0,1,4,0,![134420338791273,201669184947033,223927322744403,185898071979573],0⟩,
⟨0,1,4,1,![133320827097963,219256539153243,223689029485413,195342671050293],0⟩,
⟨0,1,4,2,![134576571221025,130453402616865,130105510367265,82238038827781],0⟩,
⟨0,1,5,0,![223928981455905,223928981455905,204997868684133,204588968342373],0⟩,
⟨0,1,5,1,![171007450678305,167915074225185,167627311521825,221583364472865],0⟩,
⟨0,1,6,0,![223928981455905,223928981455905,205148181123105,223928981471265],0⟩,
⟨0,1,6,1,![172106425500705,167983256896545,167626774720545,186398993498145],0⟩,
⟨0,1,7,0,![223928981455905,223928981455905,205148181123105,223928981471265],0⟩,
⟨0,1,8,0,![223928981455905,223928981455905,205148181123105,223928981471265],0⟩]
  let rows5_0_p20:List Row:=[⟨0,2,2,0,![186325283850258,223928698352673,223928729809938,184265970385938],0⟩,
⟨0,2,2,1,![169832609433618,223924888888353,223916378649618,166742503818258],0⟩,
⟨0,2,2,2,![169832609433618,216915639742998,216886094038531,165727550407698],0⟩,
⟨0,2,3,0,![186325289763873,205154423239713,205156766807058,201925803217938],0⟩,
⟨0,2,3,1,![223708649456673,199327968866838,223653319176978,184402336650258],0⟩,
⟨0,2,3,2,![134465855251201,78528203293441,92461177864246,200839169295393],0⟩,
⟨0,2,4,0,![223480726960038,202837440340833,223894852618083,198606847313718],0⟩,
⟨0,2,4,1,![171007450693650,220429357949793,92886346597216,213005993543478],0⟩,
⟨0,2,5,0,![223928980488210,223928981455905,205131001193490,223928981455890],0⟩,
⟨0,2,5,1,![172106425516050,186399109481505,167609601733650,167661218890770],0⟩]
  let rows5_0_p30:List Row:=[⟨0,2,6,0,![223928980488210,223928981455905,205131001193490,223928981455890],0⟩,
⟨0,2,7,0,![223928980488210,223928981455905,205131001193490,223928981455890],0⟩,
⟨0,3,3,0,![223781596767393,199332811256343,223919885091858,203030677509153],0⟩,
⟨0,3,3,1,![153196225524481,216924728865303,111333011400451,219604150932513],0⟩,
⟨0,3,4,0,![223637492217616,216928755397143,200461904267011,220691046159393],0⟩,
⟨0,3,4,1,![101737732719120,79696450917121,92957768258416,93232643016496],0⟩,
⟨0,3,5,0,![100784769810960,181736365842960,205131000149010,223928963776545],0⟩,
⟨0,3,6,0,![100784769810960,181736365842960,205131000149010,223928963776545],0⟩,
⟨0,4,4,0,![219239730984976,116023302071041,130093429639171,219237874505776],0⟩,
⟨0,4,5,0,![223928698348545,181736364859920,205129725084690,223928981148705],0⟩]
  let rows5_0_p40:List Row:=[⟨1,1,1,0,![200840328725793,204963497329953,205152476083233,223928981345313],0⟩,
⟨1,1,1,1,![200840328725793,204963497329953,205152476083233,205165342970913],0⟩,
⟨1,1,1,2,![218500697376033,223654658131233,223637496165153,203039334159393],0⟩,
⟨1,1,1,3,![97082544710147,79549986988547,0,153559783207713],0⟩,
⟨1,1,2,0,![200840328725793,184072827782433,205152476083233,223928981345313],0⟩,
⟨1,1,2,1,![200839322092833,184067747431713,223912087925793,205165342970913],0⟩,
⟨1,1,2,2,![221509644207393,219252101694753,215876776784432,218504105579553],0⟩,
⟨1,1,3,0,![223927822980918,223927822980918,205150390589283,180675344373603],0⟩,
⟨1,1,3,1,![145932991685493,202832721613668,223507189956918,180675344373603],0⟩,
⟨1,1,3,2,![221509535304513,148897029967890,148871278006305,83191575745398],0⟩]
  have hv0:rows5_0_p0.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv1:rows5_0_p10.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv2:rows5_0_p20.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv3:rows5_0_p30.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv4:rows5_0_p40.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hc:keys (rows5_0_p0++rows5_0_p10++rows5_0_p20++rows5_0_p30++rows5_0_p40)=[(0,1,1,0),(0,1,1,1),(0,1,1,2),(0,1,1,3),(0,1,2,0),(0,1,2,1),(0,1,2,2),(0,1,2,3),(0,1,3,0),(0,1,3,1),(0,1,3,2),(0,1,4,0),(0,1,4,1),(0,1,4,2),(0,1,5,0),(0,1,5,1),(0,1,6,0),(0,1,6,1),(0,1,7,0),(0,1,8,0),(0,2,2,0),(0,2,2,1),(0,2,2,2),(0,2,3,0),(0,2,3,1),(0,2,3,2),(0,2,4,0),(0,2,4,1),(0,2,5,0),(0,2,5,1),(0,2,6,0),(0,2,7,0),(0,3,3,0),(0,3,3,1),(0,3,4,0),(0,3,4,1),(0,3,5,0),(0,3,6,0),(0,4,4,0),(0,4,5,0),(1,1,1,0),(1,1,1,1),(1,1,1,2),(1,1,1,3),(1,1,2,0),(1,1,2,1),(1,1,2,2),(1,1,3,0),(1,1,3,1),(1,1,3,2)]:=by decide
  refine ⟨rows5_0_p0++rows5_0_p10++rows5_0_p20++rows5_0_p30++rows5_0_p40,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩,hv4⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows5_0_part1:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 5 0 r))=true ∧ keys rs=[(1,1,4,0),(1,1,4,1),(1,1,5,0),(1,1,5,1),(1,1,6,0),(1,1,7,0),(1,2,1,0),(1,2,1,1),(1,2,1,2),(1,2,2,0),(1,2,2,1),(1,2,2,2),(1,2,3,0),(1,2,3,1),(1,2,4,0),(1,2,4,1),(1,2,5,0),(1,2,6,0),(1,3,1,0),(1,3,1,1),(1,3,1,2),(1,3,2,0),(1,3,2,1),(1,3,3,0),(1,3,3,1),(1,3,4,0),(1,3,5,0),(1,4,1,0),(1,4,1,1),(1,4,2,0),(1,4,2,1),(1,4,3,0),(1,4,4,0),(1,5,1,0),(1,5,1,1),(1,5,2,0),(1,5,3,0),(1,6,1,0),(1,6,2,0),(1,7,1,0),(2,1,1,0),(2,1,1,1),(2,1,1,2),(2,1,2,0),(2,1,2,1),(2,1,2,2),(2,1,3,0),(2,1,3,1),(2,1,4,0),(2,1,4,1)] := by
  intro targetMask code pairBit core edge decode good alphaBad exceptional Row rowCheck Key keys
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows5_0_p50:List Row:=[⟨1,1,4,0,![99463869465108,202813390230378,223919497058358,181701856429878],0⟩,
⟨1,1,4,1,![99463869465108,221583463698450,167631612321825,216885425242998],0⟩,
⟨1,1,5,0,![223928979424545,223928981409810,205152475963425,199293508617078],0⟩,
⟨1,1,5,1,![172106424452385,186399109435410,167631076503585,167661218844705],0⟩,
⟨1,1,6,0,![223928979424545,223928981409810,205152475963425,223928981409825],0⟩,
⟨1,1,7,0,![223928979424545,223928981409810,205152475963425,223928981409825],0⟩,
⟨1,2,1,0,![201939839308818,223928978392353,205148181116178,205160983184658],0⟩,
⟨1,2,1,1,![201938832675858,223924951860513,223907792958738,184274560369938],0⟩,
⟨1,2,1,2,![133911517074258,218083870847508,215541769204562,133843130922258],0⟩,
⟨1,2,2,0,![186398299345938,223928978392353,205147174483218,186314753721618],0⟩]
  let rows5_0_p60:List Row:=[⟨1,2,2,1,![203990485324818,223517136548133,223701918647058,201938688165138],0⟩,
⟨1,2,2,2,![221582537136978,79687425860357,111359033966896,201938679809298],0⟩,
⟨1,2,3,0,![205089999832353,204815121940773,223907000382738,203029878293778],0⟩,
⟨1,2,3,1,![84143705067813,220429374792513,216078632784752,185575122842898],0⟩,
⟨1,2,4,0,![83044210217253,203977067471733,223841903616903,199294043199543],0⟩,
⟨1,2,4,1,![167661468517665,147711115702800,167631671834145,93233563140871],0⟩,
⟨1,2,5,0,![223928979424545,182904596754960,205152472561185,223928981409825],0⟩,
⟨1,2,6,0,![223928979424545,182904596754960,205152472561185,223928981409825],0⟩,
⟨1,3,1,0,![115078472094228,182904596689428,205147174483218,186383451509793],0⟩,
⟨1,3,1,1,![115146671477268,200496262640148,223504352112933,203039268168993],0⟩]
  let rows5_0_p70:List Row:=[⟨1,3,1,2,![221436240862083,78519194890832,111619702690576,153560050709013],0⟩,
⟨1,3,2,0,![117202082288148,200501039231508,223906199143698,205075183330593],0⟩,
⟨1,3,2,1,![117202082288148,218092956840468,215549270721362,220703663351073],0⟩,
⟨1,3,3,0,![223854629102913,218096987550228,223769849598738,221794853479713],0⟩,
⟨1,3,3,1,![163194658194181,80864698835717,130123739277616,80039458182693],0⟩,
⟨1,3,4,0,![118376956711440,222737401783173,130385732281216,81126353409573],0⟩,
⟨1,3,5,0,![118376956711440,182904596754960,205129725084690,223928981409825],0⟩,
⟨1,4,1,0,![134759909642852,182878038880788,204937729700433,205143886030113],0⟩,
⟨1,4,1,1,![134759909642852,219261187424852,215988439712357,221802903593493],0⟩,
⟨1,4,2,0,![223820286207557,201643522601552,223653043794513,223834540565013],0⟩]
  let rows5_0_p80:List Row:=[⟨1,4,2,1,![83998951575811,78528285061712,130093624768771,71243366233637],0⟩,
⟨1,4,3,0,![180830080176901,219235440210512,148853840566531,221279727285797],0⟩,
⟨1,4,4,0,![223928979432705,118352534504341,130453394797456,111332007852601],0⟩,
⟨1,5,1,0,![223855681090576,223855681090576,198396505391717,197927574729317],0⟩,
⟨1,5,1,1,![167634129269776,167634129269776,130449302926096,148900532601616],0⟩,
⟨1,5,2,0,![80847503204611,221583341460016,167614425553411,80847497271811],0⟩,
⟨1,5,3,0,![198421461967621,135955457852161,148854058736131,167634128904496],0⟩,
⟨1,6,1,0,![222756169528336,222756169528336,167902258287376,222756169532176],0⟩,
⟨1,6,2,0,![80846967386371,186398969436976,167613888748291,80846960466691],0⟩,
⟨1,7,1,0,![205163983549456,205163983549456,167970709328656,205163983553296],0⟩]
  let rows5_0_p90:List Row:=[⟨2,1,1,0,![201939838256673,223928978334738,205156770984993,205160983127073],0⟩,
⟨2,1,1,1,![201938831623713,223924951802898,223916382827553,184274560312353],0⟩,
⟨2,1,1,2,![133911549584193,216915639742758,216920452638467,133843132953633],0⟩,
⟨2,1,2,0,![186398298293793,223928978334738,205155764352033,186314753664033],0⟩,
⟨2,1,2,1,![203990484272673,223654575436308,223710507467553,201938688107553],0⟩,
⟨2,1,2,2,![221582569646913,79696434389762,92804775248432,201938681840673],0⟩,
⟨2,1,3,0,![205089999774738,204952560828948,223915321881633,203029878236193],0⟩,
⟨2,1,3,1,![119328077091348,220429357945698,216911860373552,185575124874273],0⟩,
⟨2,1,4,0,![118228582240788,203985925772148,223838161183623,198336248649783],0⟩,
⟨2,1,4,1,![84145545609510,145168448311590,167635968110625,77840416080752],0⟩]
  have hv0:rows5_0_p50.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv1:rows5_0_p60.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv2:rows5_0_p70.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv3:rows5_0_p80.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv4:rows5_0_p90.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hc:keys (rows5_0_p50++rows5_0_p60++rows5_0_p70++rows5_0_p80++rows5_0_p90)=[(1,1,4,0),(1,1,4,1),(1,1,5,0),(1,1,5,1),(1,1,6,0),(1,1,7,0),(1,2,1,0),(1,2,1,1),(1,2,1,2),(1,2,2,0),(1,2,2,1),(1,2,2,2),(1,2,3,0),(1,2,3,1),(1,2,4,0),(1,2,4,1),(1,2,5,0),(1,2,6,0),(1,3,1,0),(1,3,1,1),(1,3,1,2),(1,3,2,0),(1,3,2,1),(1,3,3,0),(1,3,3,1),(1,3,4,0),(1,3,5,0),(1,4,1,0),(1,4,1,1),(1,4,2,0),(1,4,2,1),(1,4,3,0),(1,4,4,0),(1,5,1,0),(1,5,1,1),(1,5,2,0),(1,5,3,0),(1,6,1,0),(1,6,2,0),(1,7,1,0),(2,1,1,0),(2,1,1,1),(2,1,1,2),(2,1,2,0),(2,1,2,1),(2,1,2,2),(2,1,3,0),(2,1,3,1),(2,1,4,0),(2,1,4,1)]:=by decide
  refine ⟨rows5_0_p50++rows5_0_p60++rows5_0_p70++rows5_0_p80++rows5_0_p90,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩,hv4⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows5_0_part2:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 5 0 r))=true ∧ keys rs=[(2,1,5,0),(2,1,6,0),(2,2,1,0),(2,2,1,1),(2,2,1,2),(2,2,2,0),(2,2,2,1),(2,2,3,0),(2,2,3,1),(2,2,4,0),(2,2,5,0),(2,3,1,0),(2,3,1,1),(2,3,2,0),(2,3,2,1),(2,3,3,0),(2,3,4,0),(2,4,1,0),(2,4,1,1),(2,4,2,0),(2,4,3,0),(2,5,1,0),(2,5,2,0),(2,6,1,0),(3,1,1,0),(3,1,1,1),(3,1,1,2),(3,1,2,0),(3,1,2,1),(3,1,3,0),(3,1,3,1),(3,1,4,0),(3,1,5,0),(3,2,1,0),(3,2,1,1),(3,2,2,0),(3,2,2,1),(3,2,3,0),(3,2,4,0),(3,3,1,0),(3,3,1,1),(3,3,2,0),(3,3,3,0),(3,4,1,0),(3,4,2,0),(3,5,1,0),(4,1,1,0),(4,1,1,1),(4,1,2,0),(4,1,2,1)] := by
  intro targetMask code pairBit core edge decode good alphaBad exceptional Row rowCheck Key keys
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows5_0_p100:List Row:=[⟨2,1,5,0,![83192582701350,180361976303910,205156768837665,223928945935890],0⟩,
⟨2,1,6,0,![83192582701350,180361976303910,205156768837665,223928945935890],0⟩,
⟨2,2,1,0,![205163010147873,184072780722708,205155762190113,205165277045793],0⟩,
⟨2,2,1,1,![220699701749313,201664430944788,223435629557793,203039268234273],0⟩,
⟨2,2,1,2,![11320552944482,79215398056802,92401048191842,153560051757588],0⟩,
⟨2,2,2,0,![205163010147873,201668457476628,223914786850593,205075183395873],0⟩,
⟨2,2,2,1,![222755112560193,219261093380628,216907561662467,220703663416353],0⟩,
⟨2,2,3,0,![135893782716948,201658321965588,223649050751553,221794853544993],0⟩,
⟨2,2,3,1,![100709327184198,98456876524292,93006630200192,132816014222868],0⟩,
⟨2,2,4,0,![83192582701350,180361976303910,93006630200192,133902909449748],0⟩]
  let rows5_0_p110:List Row:=[⟨2,2,5,0,![83192582701350,180361976303910,205154955593505,223928945935890],0⟩,
⟨2,3,1,0,![135966795063828,184046272741908,223907710195218,205143886095393],0⟩,
⟨2,3,1,1,![133911535620708,219230627004948,216881792849762,221802102288678],0⟩,
⟨2,3,2,0,![135966795063828,219265214284308,223838838608658,223833739260198],0⟩,
⟨2,3,2,1,![135966678061668,79696513020512,92408549708642,81138970597158],0⟩,
⟨2,3,3,0,![101881870754118,223905643438998,216907528173827,82230160725798],0⟩,
⟨2,3,4,0,![83192582709510,181736318640390,130449096946576,129075604333321],0⟩,
⟨2,4,1,0,![146923258077812,201638725124628,223696285631073,223902441959718],0⟩,
⟨2,4,1,1,![153520210469492,97288696402532,92912142160502,71242025174822],0⟩,
⟨2,4,2,0,![217291953809222,97258655330912,216881272760162,202063486663188],0⟩]
  let rows5_0_p120:List Row:=[⟨2,4,3,0,![201571837674406,97258655330912,148738101891331,99234206156582],0⟩,
⟨2,5,1,0,![205165342114561,222756254069776,92912125448822,92374743745142],0⟩,
⟨2,5,2,0,![149306927023681,186400698086416,167914537009921,154462653342721],0⟩,
⟨2,6,1,0,![222757259723521,205164084802576,186383188976641,222757260702721],0⟩,
⟨3,1,1,0,![97486284996903,181736365580583,205160058270753,186383433680658],0⟩,
⟨3,1,1,1,![97554484379943,199328031531303,223706215571988,203039267312658],0⟩,
⟨3,1,1,2,![221363007269763,81895469187587,111371917666307,153559785353508],0⟩,
⟨3,1,2,0,![99609895190823,199332808122663,223919082931233,205075182474258],0⟩,
⟨3,1,2,1,![99609895190823,216924725731623,218067208054787,220703662494738],0⟩,
⟨3,1,3,0,![223854612255858,216928755396903,223782464951073,221794852623378],0⟩]
  let rows5_0_p130:List Row:=[⟨3,1,3,1,![166424456856452,98456864727812,111363325339952,132816015271188],0⟩,
⟨3,1,4,0,![223928413065330,222750538273668,92989455508352,133902910498068],0⟩,
⟨3,1,5,0,![223928413065330,180361974272295,205159520305185,223928963776530],0⟩,
⟨3,2,1,0,![100782421066023,181709810721063,223920592880673,205143850632978],0⟩,
⟨3,2,1,1,![98727211770183,216894164984103,218067209566322,221802905686548],0⟩,
⟨3,2,2,0,![100782421066023,216928752263463,223851184423713,223834542658068],0⟩,
⟨3,2,2,1,![100782354211143,111376060807472,111359025645827,133915526833428],0⟩,
⟨3,2,3,0,![154658395198068,223918766232468,218064762861827,135006716962068],0⟩,
⟨3,2,4,0,![223928413065330,180361974272295,93078050878352,92851965502352],0⟩,
⟨3,3,1,0,![101926711075143,200470447006023,223696554132033,223903462486548],0⟩]
  let rows5_0_p140:List Row:=[⟨3,3,1,1,![216192389581682,111376079587367,111328961865842,201913163891988],0⟩,
⟨3,3,2,0,![101954896798023,218090817724743,111328961865842,185575108457748],0⟩,
⟨3,3,3,0,![111631243360832,100761707488007,111358992157187,97063623309872],0⟩,
⟨3,4,1,0,![164584164323972,221567542170228,218065080486002,216274716432423],0⟩,
⟨3,4,2,0,![111807574911047,98425293714032,111328441776242,100332108290087],0⟩,
⟨3,5,1,0,![101811031851271,164139597545731,92979251159687,92375022736007],0⟩,
⟨4,1,1,0,![153552703230467,181709806723368,204868993704258,205143868462098],0⟩,
⟨4,1,1,1,![153269251510787,118222318375427,130136513456387,221802639282468],0⟩,
⟨4,1,2,0,![153342238298627,223709147834672,223585381278018,223834276253988],0⟩,
⟨4,1,2,1,![154294396097027,130106516973872,130106564159747,146563534563587],0⟩]
  have hv0:rows5_0_p100.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv1:rows5_0_p110.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv2:rows5_0_p120.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv3:rows5_0_p130.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv4:rows5_0_p140.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hc:keys (rows5_0_p100++rows5_0_p110++rows5_0_p120++rows5_0_p130++rows5_0_p140)=[(2,1,5,0),(2,1,6,0),(2,2,1,0),(2,2,1,1),(2,2,1,2),(2,2,2,0),(2,2,2,1),(2,2,3,0),(2,2,3,1),(2,2,4,0),(2,2,5,0),(2,3,1,0),(2,3,1,1),(2,3,2,0),(2,3,2,1),(2,3,3,0),(2,3,4,0),(2,4,1,0),(2,4,1,1),(2,4,2,0),(2,4,3,0),(2,5,1,0),(2,5,2,0),(2,6,1,0),(3,1,1,0),(3,1,1,1),(3,1,1,2),(3,1,2,0),(3,1,2,1),(3,1,3,0),(3,1,3,1),(3,1,4,0),(3,1,5,0),(3,2,1,0),(3,2,1,1),(3,2,2,0),(3,2,2,1),(3,2,3,0),(3,2,4,0),(3,3,1,0),(3,3,1,1),(3,3,2,0),(3,3,3,0),(3,4,1,0),(3,4,2,0),(3,5,1,0),(4,1,1,0),(4,1,1,1),(4,1,2,0),(4,1,2,1)]:=by decide
  refine ⟨rows5_0_p100++rows5_0_p110++rows5_0_p120++rows5_0_p130++rows5_0_p140,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩,hv4⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows5_0_part3:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 5 0 r))=true ∧ keys rs=[(4,1,3,0),(4,1,4,0),(4,2,1,0),(4,2,1,1),(4,2,2,0),(4,2,3,0),(4,3,1,0),(4,3,2,0),(4,4,1,0),(5,1,1,0),(5,1,1,1),(5,1,2,0),(5,1,3,0),(5,2,1,0),(5,2,2,0),(5,3,1,0),(6,1,1,0),(6,1,2,0),(6,2,1,0),(7,1,1,0)] := by
  intro targetMask code pairBit core edge decode good alphaBad exceptional Row rowCheck Key keys
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows5_0_p150:List Row:=[⟨4,1,3,0,![185155095495572,117191529902852,219238832417027,219237825292592],0⟩,
⟨4,1,4,0,![0,99609548862212,93056850637712,92919414827312],0⟩,
⟨4,2,1,0,![12604749943682,199302261072168,223559887118658,223903480304148],0⟩,
⟨4,2,1,1,![13556907742082,98975219422082,130106565605762,5826046212482],0⟩,
⟨4,2,2,0,![111704259666947,219239160687152,219239097772547,199855323888168],0⟩,
⟨4,2,3,0,![199665106944932,118358446490372,130103850535427,92919365548592],0⟩,
⟨4,3,1,0,![111807606264962,218062913085768,219239626193282,220673850565908],0⟩,
⟨4,3,2,0,![93115820722472,111326488344872,111327636535682,117994621127042],0⟩,
⟨4,4,1,0,![182244987011732,117190266237572,130104168155522,92373953980712],0⟩,
⟨5,1,1,0,![171007450325507,202962007007747,223782380317187,171007450294787],0⟩]
  let rows5_0_p160:List Row:=[⟨5,1,1,1,![171959875510787,119389475807747,130139735796227,166462275398147],0⟩,
⟨5,1,2,0,![167635890512387,220410629794352,220410551151107,167635883600387],0⟩,
⟨5,1,3,0,![203845720474532,118358688318212,148870357789187,148869098945072],0⟩,
⟨5,2,1,0,![9306216113042,135269061010322,220410552531602,9306209204882],0⟩,
⟨5,2,2,0,![111777208054787,148870701787952,148870623144707,116932673817347],0⟩,
⟨5,3,1,0,![111876259685522,148871087602217,148871150516882,119093059078802],0⟩,
⟨6,1,1,0,![186400613118467,167846354399747,221583357127427,186400613083907],0⟩,
⟨6,1,2,0,![185227272303107,167634088504112,167633994132227,185227264404227],0⟩,
⟨6,2,1,0,![9305411859362,136367767335842,167633995447202,9305403964322],0⟩,
⟨7,1,1,0,![203992262296067,167914537009667,186398985104387,203992262257667],0⟩]
  have hv0:rows5_0_p150.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hv1:rows5_0_p160.all (fun r=>decide (rowCheck 5 0 r))=true:=by decide
  have hc:keys (rows5_0_p150++rows5_0_p160)=[(4,1,3,0),(4,1,4,0),(4,2,1,0),(4,2,1,1),(4,2,2,0),(4,2,3,0),(4,3,1,0),(4,3,2,0),(4,4,1,0),(5,1,1,0),(5,1,1,1),(5,1,2,0),(5,1,3,0),(5,2,1,0),(5,2,2,0),(5,3,1,0),(6,1,1,0),(6,1,2,0),(6,2,1,0),(7,1,1,0)]:=by decide
  refine ⟨rows5_0_p150++rows5_0_p160,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨hv0,hv1⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows5_0:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 5 0 r))=true ∧ keys rs=grid 5 0 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  obtain ⟨rs0,hvv0,hk0⟩:=packed_rows5_0_part0
  have hv0:rs0.all (fun r=>decide (rowCheck 5 0 r))=true:=hvv0
  have hc0:keys rs0=[(0,1,1,0),(0,1,1,1),(0,1,1,2),(0,1,1,3),(0,1,2,0),(0,1,2,1),(0,1,2,2),(0,1,2,3),(0,1,3,0),(0,1,3,1),(0,1,3,2),(0,1,4,0),(0,1,4,1),(0,1,4,2),(0,1,5,0),(0,1,5,1),(0,1,6,0),(0,1,6,1),(0,1,7,0),(0,1,8,0),(0,2,2,0),(0,2,2,1),(0,2,2,2),(0,2,3,0),(0,2,3,1),(0,2,3,2),(0,2,4,0),(0,2,4,1),(0,2,5,0),(0,2,5,1),(0,2,6,0),(0,2,7,0),(0,3,3,0),(0,3,3,1),(0,3,4,0),(0,3,4,1),(0,3,5,0),(0,3,6,0),(0,4,4,0),(0,4,5,0),(1,1,1,0),(1,1,1,1),(1,1,1,2),(1,1,1,3),(1,1,2,0),(1,1,2,1),(1,1,2,2),(1,1,3,0),(1,1,3,1),(1,1,3,2)]:=hk0
  obtain ⟨rs1,hvv1,hk1⟩:=packed_rows5_0_part1
  have hv1:rs1.all (fun r=>decide (rowCheck 5 0 r))=true:=hvv1
  have hc1:keys rs1=[(1,1,4,0),(1,1,4,1),(1,1,5,0),(1,1,5,1),(1,1,6,0),(1,1,7,0),(1,2,1,0),(1,2,1,1),(1,2,1,2),(1,2,2,0),(1,2,2,1),(1,2,2,2),(1,2,3,0),(1,2,3,1),(1,2,4,0),(1,2,4,1),(1,2,5,0),(1,2,6,0),(1,3,1,0),(1,3,1,1),(1,3,1,2),(1,3,2,0),(1,3,2,1),(1,3,3,0),(1,3,3,1),(1,3,4,0),(1,3,5,0),(1,4,1,0),(1,4,1,1),(1,4,2,0),(1,4,2,1),(1,4,3,0),(1,4,4,0),(1,5,1,0),(1,5,1,1),(1,5,2,0),(1,5,3,0),(1,6,1,0),(1,6,2,0),(1,7,1,0),(2,1,1,0),(2,1,1,1),(2,1,1,2),(2,1,2,0),(2,1,2,1),(2,1,2,2),(2,1,3,0),(2,1,3,1),(2,1,4,0),(2,1,4,1)]:=hk1
  obtain ⟨rs2,hvv2,hk2⟩:=packed_rows5_0_part2
  have hv2:rs2.all (fun r=>decide (rowCheck 5 0 r))=true:=hvv2
  have hc2:keys rs2=[(2,1,5,0),(2,1,6,0),(2,2,1,0),(2,2,1,1),(2,2,1,2),(2,2,2,0),(2,2,2,1),(2,2,3,0),(2,2,3,1),(2,2,4,0),(2,2,5,0),(2,3,1,0),(2,3,1,1),(2,3,2,0),(2,3,2,1),(2,3,3,0),(2,3,4,0),(2,4,1,0),(2,4,1,1),(2,4,2,0),(2,4,3,0),(2,5,1,0),(2,5,2,0),(2,6,1,0),(3,1,1,0),(3,1,1,1),(3,1,1,2),(3,1,2,0),(3,1,2,1),(3,1,3,0),(3,1,3,1),(3,1,4,0),(3,1,5,0),(3,2,1,0),(3,2,1,1),(3,2,2,0),(3,2,2,1),(3,2,3,0),(3,2,4,0),(3,3,1,0),(3,3,1,1),(3,3,2,0),(3,3,3,0),(3,4,1,0),(3,4,2,0),(3,5,1,0),(4,1,1,0),(4,1,1,1),(4,1,2,0),(4,1,2,1)]:=hk2
  obtain ⟨rs3,hvv3,hk3⟩:=packed_rows5_0_part3
  have hv3:rs3.all (fun r=>decide (rowCheck 5 0 r))=true:=hvv3
  have hc3:keys rs3=[(4,1,3,0),(4,1,4,0),(4,2,1,0),(4,2,1,1),(4,2,2,0),(4,2,3,0),(4,3,1,0),(4,3,2,0),(4,4,1,0),(5,1,1,0),(5,1,1,1),(5,1,2,0),(5,1,3,0),(5,2,1,0),(5,2,2,0),(5,3,1,0),(6,1,1,0),(6,1,2,0),(6,2,1,0),(7,1,1,0)]:=hk3
  refine ⟨rs0++rs1++rs2++rs3,?_,?_⟩
  · simp only [List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩
  · simp only [keys,List.map_append] at hc0 hc1 hc2 hc3 ⊢
    rw [hc0,hc1,hc2,hc3]
    decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows5_1_part0:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 5 1 r))=true ∧ keys rs=[(1,1,1,0),(1,1,1,1),(1,1,1,2),(1,1,2,0),(1,1,2,1),(1,1,2,2),(1,1,3,0),(1,1,3,1),(1,1,4,0),(1,1,4,1),(1,1,5,0),(1,1,6,0),(1,2,2,0),(1,2,2,1),(1,2,3,0),(1,2,3,1),(1,2,4,0),(1,2,5,0),(1,3,3,0),(1,3,4,0),(2,1,1,0),(2,1,1,1),(2,1,1,2),(2,1,2,0),(2,1,2,1),(2,1,3,0),(2,1,3,1),(2,1,4,0),(2,1,5,0),(2,2,1,0)] := by
  intro targetMask code pairBit core edge decode good alphaBad exceptional Row rowCheck Key keys
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows5_1_p0:List Row:=[⟨1,1,1,0,![201939837212193,205032213665313,205156767970593,223928932066593],0⟩,
⟨1,1,1,1,![201918383347233,205010759800353,204813191558433,204826058384673],0⟩,
⟨1,1,1,2,![219123753899553,216031377446433,216014215545633,81066575750433],0⟩,
⟨1,1,2,0,![201939774297633,185241054696993,205156705056033,223927925433633],0⟩,
⟨1,1,2,1,![201531081315873,79687425676833,223504352359713,198641305478433],0⟩,
⟨1,1,2,2,![81944699819553,79687425676833,148866983105025,78939412849953],0⟩,
⟨1,1,3,0,![223906617694263,223906617694263,204811356674163,181843575523443],0⟩,
⟨1,1,3,1,![164148216427398,80860214858613,215883892560183,199435754252403],0⟩,
⟨1,1,4,0,![110532001239573,203985916371828,223511743670583,77316972320823],0⟩,
⟨1,1,4,1,![118228448481813,167571046613520,148866414785025,77316437545863],0⟩]
  let rows5_1_p10:List Row:=[⟨1,1,5,0,![223928980481025,204963497460240,186250376344065,77316705915783],0⟩,
⟨1,1,6,0,![223928980481025,204963497460240,186250376344065,223928979382785],0⟩,
⟨1,2,2,0,![180973756704018,223907788838433,204808141616658,180885931906578],0⟩,
⟨1,2,2,1,![82017710204178,215893839151398,216078638027538,79966180431378],0⟩,
⟨1,2,3,0,![198565945628193,198291067736358,223499263772178,203721636533778],0⟩,
⟨1,2,3,1,![93012830429478,80864698835793,130057276989496,203721629222418],0⟩,
⟨1,2,4,0,![93012830429478,82004292346758,216218605171608,77316973111608],0⟩,
⟨1,2,5,0,![223928930207265,184072827912720,205156768565025,223928981471265],0⟩,
⟨1,3,3,0,![216231080044113,219235440210453,216146568979218,222417893291553],0⟩,
⟨1,3,4,0,![128272612483605,83172457390998,149148314743696,99272859784998],0⟩]
  let rows5_1_p20:List Row:=[⟨2,1,1,0,![203039283828513,223927921440018,205160999957793,205165273969953],0⟩,
⟨2,1,1,1,![202630590846753,223517215192338,223508647261473,79893970187553],0⟩,
⟨2,1,1,2,![152058072736593,77350963786023,111569487041072,152605715477793],0⟩,
⟨2,1,2,0,![180973755651873,223907788780818,204816731485473,180885931848993],0⟩,
⟨2,1,2,1,![82017709152033,216031278039573,216087226848033,79966180373793],0⟩,
⟨2,1,3,0,![198565945570578,198428506624533,223507585271073,203721636476193],0⟩,
⟨2,1,3,1,![128197202453013,80864681988978,111367620304952,203721631253793],0⟩,
⟨2,1,4,0,![128197202453013,82013150647173,216214862738328,76359178561848],0⟩,
⟨2,1,5,0,![100784769802500,181598926889220,186319093727745,135969107354640],0⟩,
⟨2,2,1,0,![204823708849953,185219553833493,204816729323553,204825975747873],0⟩]
  have hv0:rows5_1_p0.all (fun r=>decide (rowCheck 5 1 r))=true:=by decide
  have hv1:rows5_1_p10.all (fun r=>decide (rowCheck 5 1 r))=true:=by decide
  have hv2:rows5_1_p20.all (fun r=>decide (rowCheck 5 1 r))=true:=by decide
  have hc:keys (rows5_1_p0++rows5_1_p10++rows5_1_p20)=[(1,1,1,0),(1,1,1,1),(1,1,1,2),(1,1,2,0),(1,1,2,1),(1,1,2,2),(1,1,3,0),(1,1,3,1),(1,1,4,0),(1,1,4,1),(1,1,5,0),(1,1,6,0),(1,2,2,0),(1,2,2,1),(1,2,3,0),(1,2,3,1),(1,2,4,0),(1,2,5,0),(1,3,3,0),(1,3,4,0),(2,1,1,0),(2,1,1,1),(2,1,1,2),(2,1,2,0),(2,1,2,1),(2,1,3,0),(2,1,3,1),(2,1,4,0),(2,1,5,0),(2,2,1,0)]:=by decide
  refine ⟨rows5_1_p0++rows5_1_p10++rows5_1_p20,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨hv0,hv1⟩,hv2⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows5_1_part1:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 5 1 r))=true ∧ keys rs=[(2,2,1,1),(2,2,2,0),(2,2,2,1),(2,2,3,0),(2,2,4,0),(2,3,1,0),(2,3,1,1),(2,3,2,0),(2,3,3,0),(2,4,1,0),(2,4,2,0),(2,5,1,0),(3,1,1,0),(3,1,1,1),(3,1,2,0),(3,1,2,1),(3,1,3,0),(3,1,4,0),(3,2,1,0),(3,2,1,1),(3,2,2,0),(3,2,3,0),(3,3,1,0),(3,3,2,0),(3,4,1,0),(4,1,1,0),(4,1,1,1),(4,1,2,0),(4,1,3,0),(4,2,1,0),(4,2,2,0),(4,3,1,0),(5,1,1,0),(5,1,2,0),(5,2,1,0),(6,1,1,0)] := by
  intro targetMask code pairBit core edge decode good alphaBad exceptional Row rowCheck Key keys
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows5_1_p30:List Row:=[⟨2,2,1,1,![221322758268753,79691939983893,215743629461793,81066493113633],0⟩,
⟨2,2,2,0,![198638955943713,202811204055573,223506782853153,198546851001633],0⟩,
⟨2,2,2,1,![83190168168273,79696400650773,111552307495427,81138970686753],0⟩,
⟨2,2,3,0,![145862402929173,79685546844693,216025769083473,222417893356833],0⟩,
⟨2,2,4,0,![100784702751015,182904482693415,111769211679632,152049415825173],0⟩,
⟨2,3,1,0,![153150960333333,79661656085013,223499957856018,198615553701153],0⟩,
⟨2,3,1,1,![152058058707573,79661656085013,111362660077607,82237409558823],0⟩,
⟨2,3,2,0,![145935415276053,220403665900053,216215557989138,216206163673383],0⟩,
⟨2,3,3,0,![110750996111703,84340699046823,111552275055107,100376667101223],0⟩,
⟨2,4,1,0,![199592174326532,79661923471893,216068710044273,216274866372903],0⟩]
  let rows5_1_p40:List Row:=[⟨2,4,2,0,![76446771744827,98423582503547,111717472051847,220209993038613],0⟩,
⟨2,5,1,0,![205164082771216,165307829502211,186391770416656,101432957768327],0⟩,
⟨3,1,1,0,![116156508885288,182883122901288,204821025404193,180954612848658],0⟩,
⟨3,1,1,1,![115769710170408,77355524780328,216082934886933,81066492192018],0⟩,
⟨3,1,2,0,![110678026965288,200475286270248,223511078933793,198546850080018],0⟩,
⟨3,1,2,1,![118374474207528,77360048730408,130106564159747,81138969765138],0⟩,
⟨3,1,3,0,![216231063197058,218067208057128,216159184331553,222417892435218],0⟩,
⟨3,1,4,0,![153559958360640,83185593881493,111748548178832,152049416873493],0⟩,
⟨3,2,1,0,![117966586335528,77325194064168,223512840541473,198615518238738],0⟩,
⟨3,2,1,1,![116873734857048,77325194064168,130132334879792,82238212956693],0⟩]
  let rows5_1_p50:List Row:=[⟨3,2,2,0,![110751041278248,218067203879208,216227903804193,216206967071253],0⟩,
⟨3,2,3,0,![163527520555653,84353821840293,130103850535427,153153223337493],0⟩,
⟨3,3,1,0,![119038147109208,78493661077848,216068978545233,216275886899733],0⟩,
⟨3,3,2,0,![110824022155608,78525873332568,130134492973442,203721614833173],0⟩,
⟨3,4,1,0,![217257291981572,81998571246213,130127896033832,76705728735528],0⟩,
⟨4,1,1,0,![203992799005232,77325191049513,198340661309778,198615536067858],0⟩,
⟨4,1,1,1,![133477059152432,130384682699312,130131280077872,82237946552613],0⟩,
⟨4,1,2,0,![151143215965187,220410627705392,215962099609938,216206700667173],0⟩,
⟨4,1,3,0,![203845720515332,118358688318212,130105712781827,111680100475952],0⟩,
⟨4,2,1,0,![151143214893872,77325459419433,215932311531858,216275904717333],0⟩]
  let rows5_1_p60:List Row:=[⟨4,2,2,0,![111777208054787,148870699698992,130105978137347,218001830263593],0⟩,
⟨4,3,1,0,![148868998826537,78493942161753,130138720897682,81104862869013],0⟩,
⟨5,1,1,0,![169907938544432,167846354242352,167657376195632,221583362929712],0⟩,
⟨5,1,2,0,![152241923339267,167634086415152,148866077567747,148891791805187],0⟩,
⟨5,2,1,0,![152241922264112,135955450317872,148900438221872,167634110956592],0⟩,
⟨6,1,1,0,![171006913301552,167914536848432,167661134357552,186398991893552],0⟩]
  have hv0:rows5_1_p30.all (fun r=>decide (rowCheck 5 1 r))=true:=by decide
  have hv1:rows5_1_p40.all (fun r=>decide (rowCheck 5 1 r))=true:=by decide
  have hv2:rows5_1_p50.all (fun r=>decide (rowCheck 5 1 r))=true:=by decide
  have hv3:rows5_1_p60.all (fun r=>decide (rowCheck 5 1 r))=true:=by decide
  have hc:keys (rows5_1_p30++rows5_1_p40++rows5_1_p50++rows5_1_p60)=[(2,2,1,1),(2,2,2,0),(2,2,2,1),(2,2,3,0),(2,2,4,0),(2,3,1,0),(2,3,1,1),(2,3,2,0),(2,3,3,0),(2,4,1,0),(2,4,2,0),(2,5,1,0),(3,1,1,0),(3,1,1,1),(3,1,2,0),(3,1,2,1),(3,1,3,0),(3,1,4,0),(3,2,1,0),(3,2,1,1),(3,2,2,0),(3,2,3,0),(3,3,1,0),(3,3,2,0),(3,4,1,0),(4,1,1,0),(4,1,1,1),(4,1,2,0),(4,1,3,0),(4,2,1,0),(4,2,2,0),(4,3,1,0),(5,1,1,0),(5,1,2,0),(5,2,1,0),(6,1,1,0)]:=by decide
  refine ⟨rows5_1_p30++rows5_1_p40++rows5_1_p50++rows5_1_p60,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows5_1:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 5 1 r))=true ∧ keys rs=grid 5 1 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  obtain ⟨rs0,hvv0,hk0⟩:=packed_rows5_1_part0
  have hv0:rs0.all (fun r=>decide (rowCheck 5 1 r))=true:=hvv0
  have hc0:keys rs0=[(1,1,1,0),(1,1,1,1),(1,1,1,2),(1,1,2,0),(1,1,2,1),(1,1,2,2),(1,1,3,0),(1,1,3,1),(1,1,4,0),(1,1,4,1),(1,1,5,0),(1,1,6,0),(1,2,2,0),(1,2,2,1),(1,2,3,0),(1,2,3,1),(1,2,4,0),(1,2,5,0),(1,3,3,0),(1,3,4,0),(2,1,1,0),(2,1,1,1),(2,1,1,2),(2,1,2,0),(2,1,2,1),(2,1,3,0),(2,1,3,1),(2,1,4,0),(2,1,5,0),(2,2,1,0)]:=hk0
  obtain ⟨rs1,hvv1,hk1⟩:=packed_rows5_1_part1
  have hv1:rs1.all (fun r=>decide (rowCheck 5 1 r))=true:=hvv1
  have hc1:keys rs1=[(2,2,1,1),(2,2,2,0),(2,2,2,1),(2,2,3,0),(2,2,4,0),(2,3,1,0),(2,3,1,1),(2,3,2,0),(2,3,3,0),(2,4,1,0),(2,4,2,0),(2,5,1,0),(3,1,1,0),(3,1,1,1),(3,1,2,0),(3,1,2,1),(3,1,3,0),(3,1,4,0),(3,2,1,0),(3,2,1,1),(3,2,2,0),(3,2,3,0),(3,3,1,0),(3,3,2,0),(3,4,1,0),(4,1,1,0),(4,1,1,1),(4,1,2,0),(4,1,3,0),(4,2,1,0),(4,2,2,0),(4,3,1,0),(5,1,1,0),(5,1,2,0),(5,2,1,0),(6,1,1,0)]:=hk1
  refine ⟨rs0++rs1,?_,?_⟩
  · simp only [List.all_append,Bool.and_eq_true]
    exact ⟨hv0,hv1⟩
  · simp only [keys,List.map_append] at hc0 hc1 ⊢
    rw [hc0,hc1]
    decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows5_2:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 5 2 r))=true ∧ keys rs=grid 5 2 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows5_2_p0:List Row:=[⟨2,1,1,0,![204121616640033,223910758417938,204890418132513,204894691100193],0⟩,
⟨2,1,1,1,![98181550663713,216924725675538,216916158789153,81066490037793],0⟩,
⟨2,1,2,0,![93085840926753,223564476679698,199323737863713,92993737950753],0⟩,
⟨2,1,2,1,![83190118901793,92959259726358,93015225312033,81138967610913],0⟩,
⟨2,1,3,0,![93085844866578,92948405920278,216915095754273,99272595310113],0⟩,
⟨2,1,4,0,![145862286619158,83185560392598,93142843376553,77525531736633],0⟩,
⟨2,2,2,0,![93158855239713,98426604171798,216914025949473,93062472107553],0⟩,
⟨2,2,3,0,![163527487095318,80857956594198,92953766498913,100376667194913],0⟩,
⟨3,1,1,0,![134504610226473,96090424836393,199328031782433,93062419933458],0⟩,
⟨3,1,1,1,![134465854857513,78528202899753,93010933285398,82237140334098],0⟩]
  let rows5_2_p10:List Row:=[⟨3,1,2,0,![128343228113193,96090417955113,216918322030113,93062471185938],0⟩,
⟨3,1,3,0,![93158793221778,96090423177513,93087182795553,100376666273298],0⟩,
⟨3,2,1,0,![128965998698793,78493687382313,216920335296033,93131139344658],0⟩,
⟨3,2,2,0,![128416125444393,96090417955113,93155902268193,93130670567958],0⟩,
⟨3,3,1,0,![128934038085993,79662170120553,92992682041953,93199590396438],0⟩,
⟨4,1,1,0,![169907938544432,78493691248938,92856282415458,93131157173778],0⟩,
⟨4,1,2,0,![148890030197552,137123718308612,92890097025378,93130404163878],0⟩,
⟨4,2,1,0,![130541929647152,78493842637098,92856015028578,93199608214038],0⟩,
⟨5,1,1,0,![171006913301552,186399083316227,167661140255792,167656772977712],0⟩]
  have hv0:rows5_2_p0.all (fun r=>decide (rowCheck 5 2 r))=true:=by decide
  have hv1:rows5_2_p10.all (fun r=>decide (rowCheck 5 2 r))=true:=by decide
  have hc:keys (rows5_2_p0++rows5_2_p10)=grid 5 2:=by decide
  refine ⟨rows5_2_p0++rows5_2_p10,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨hv0,hv1⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows5_3:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 5 3 r))=true ∧ keys rs=grid 5 3 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows5_3_p0:List Row:=[⟨3,1,1,0,![153196225065258,97258573107498,111371666077473,93131156912658],0⟩,
⟨3,1,2,0,![146008328991018,97257055293738,111369518626593,93129597945618],0⟩,
⟨4,1,1,0,![100638220501052,79662091178283,92923409174898,93198283933458],0⟩]
  have hv0:rows5_3_p0.all (fun r=>decide (rowCheck 5 3 r))=true:=by decide
  have hc:keys (rows5_3_p0)=grid 5 3:=by decide
  refine ⟨rows5_3_p0,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact hv0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows6_0_part0:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 6 0 r))=true ∧ keys rs=[(0,0,0,0),(0,0,0,1),(0,0,0,2),(0,0,0,3),(0,0,0,4),(0,0,1,0),(0,0,1,1),(0,0,1,2),(0,0,1,3),(0,0,1,4),(0,0,2,0),(0,0,2,1),(0,0,2,2),(0,0,2,3),(0,0,3,0),(0,0,3,1),(0,0,3,2),(0,0,3,3),(0,0,4,0),(0,0,4,1),(0,0,4,2),(0,0,5,0),(0,0,5,1),(0,0,5,2),(0,0,6,0),(0,0,6,1),(0,0,7,0),(0,0,7,1),(0,0,8,0),(0,0,9,0),(0,1,1,0),(0,1,1,1),(0,1,1,2),(0,1,1,3),(0,1,2,0),(0,1,2,1),(0,1,2,2),(0,1,2,3),(0,1,3,0),(0,1,3,1),(0,1,3,2),(0,1,4,0),(0,1,4,1),(0,1,4,2),(0,1,5,0),(0,1,5,1),(0,1,6,0),(0,1,6,1),(0,1,7,0),(0,1,8,0)] := by
  intro targetMask code pairBit core edge decode good alphaBad exceptional Row rowCheck Key keys
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows6_0_p0:List Row:=[⟨0,0,0,0,![0,0,0,0],13995561341968⟩,
⟨0,0,0,1,![100784770790433,204894778045473,223928981472033,100784770794273],0⟩,
⟨0,0,0,2,![96386775659553,184004108497953,205161064907553,100784770794273],0⟩,
⟨0,0,0,3,![96459756549153,183999028147233,223920676750113,100784770794273],0⟩,
⟨0,0,0,4,![96528207590433,219183382410273,217092246308384,98658761982753],0⟩,
⟨0,0,1,0,![0,0,0,0],13995561341968⟩,
⟨0,0,1,1,![200840328848433,204963497452593,205148181123633,223928981471793],0⟩,
⟨0,0,1,2,![200840328848433,204963497452593,205148181123633,205165343097393],0⟩,
⟨0,0,1,3,![218500697498673,223654658253873,223633201067313,203039334285873],0⟩,
⟨0,0,1,4,![150702831322981,79618706445570,0,153559782028593],0⟩]
  let rows6_0_p10:List Row:=[⟨0,0,2,0,![0,0,0,0],13995561341968⟩,
⟨0,0,2,1,![201939838452243,223928981464113,205139591128083,205161033442323],0⟩,
⟨0,0,2,2,![201938831819283,223924954932273,223899202970643,184274610627603],0⟩,
⟨0,0,2,3,![133911482472003,216915639755538,216920452718850,133843128771603],0⟩,
⟨0,0,3,0,![0,0,0,0],13995561341968⟩,
⟨0,0,3,1,![97486285259538,181736365843218,205138583450643,186400613548593],0⟩,
⟨0,0,3,2,![97554484642578,199328031793938,223362618450228,203039334093873],0⟩,
⟨0,0,3,3,![221363460250503,81964188636930,111371917750530,153559780127508],0⟩,
⟨0,0,4,0,![0,0,0,0],13995561341968⟩,
⟨0,0,4,1,![171144889243650,181731281560338,204890468148033,205165342905393],0⟩]
  let rows6_0_p20:List Row:=[⟨0,0,4,2,![170861437523970,118291037820930,130136513544450,221802716877588],0⟩,
⟨0,0,5,0,![0,0,0,0],13995561341968⟩,
⟨0,0,5,1,![188599636334850,203030726449410,223782380409090,188599636365570],0⟩,
⟨0,0,5,2,![189552061520130,119458195249410,130139735888130,184054461468930],0⟩,
⟨0,0,6,0,![0,0,0,0],13995561341968⟩,
⟨0,0,6,1,![203992799123970,167915073837570,221583357223170,203992799158530],0⟩,
⟨0,0,7,0,![0,0,0,0],13995561341968⟩,
⟨0,0,7,1,![221584448297730,167983256443650,186398985203970,221584448336130],0⟩,
⟨0,0,8,0,![0,0,0,0],13995561341968⟩,
⟨0,0,9,0,![0,0,0,0],13995561341968⟩]
  let rows6_0_p30:List Row:=[⟨0,1,1,0,![0,0,0,0],13995561341968⟩,
⟨0,1,1,1,![223928981468193,223928981468193,186181656994593,205161033450273],0⟩,
⟨0,1,1,2,![223928981468193,223924954936353,204873321112353,184274610635553],0⟩,
⟨0,1,1,3,![96528207594258,219183382414098,215992740894256,221802185245473],0⟩,
⟨0,1,2,0,![0,0,0,0],13995561341968⟩,
⟨0,1,2,1,![79894099218963,223928932246833,205138581419283,82020046087443],0⟩,
⟨0,1,2,2,![79962298602003,200496262890258,223500057403953,79894037275923],0⟩,
⟨0,1,2,3,![151067903530818,92478273847815,111608142055200,153559782224673],0⟩,
⟨0,1,3,0,![0,0,0,0],13995561341968⟩,
⟨0,1,3,1,![110748088029978,182899512656658,223912084534833,205165343035953],0⟩]
  let rows6_0_p40:List Row:=[⟨0,1,3,2,![169759597074498,219239720190240,219239735918850,221802718974753],0⟩,
⟨0,1,4,0,![0,0,0,0],13995561341968⟩,
⟨0,1,4,1,![188599635351810,223782464950560,223782386307330,198640136577813],0⟩,
⟨0,1,4,2,![189552061520130,148871262277920,148871278006530,182916406874370],0⟩,
⟨0,1,5,0,![0,0,0,0],13995561341968⟩,
⟨0,1,5,1,![203992798140930,221583458476320,221583364104450,203992799158530],0⟩,
⟨0,1,6,0,![0,0,0,0],13995561341968⟩,
⟨0,1,6,1,![221584447314690,186399103168800,186398993068290,221584448336130],0⟩,
⟨0,1,7,0,![0,0,0,0],13995561341968⟩,
⟨0,1,8,0,![0,0,0,0],13995561341968⟩]
  have hv0:rows6_0_p0.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv1:rows6_0_p10.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv2:rows6_0_p20.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv3:rows6_0_p30.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv4:rows6_0_p40.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hc:keys (rows6_0_p0++rows6_0_p10++rows6_0_p20++rows6_0_p30++rows6_0_p40)=[(0,0,0,0),(0,0,0,1),(0,0,0,2),(0,0,0,3),(0,0,0,4),(0,0,1,0),(0,0,1,1),(0,0,1,2),(0,0,1,3),(0,0,1,4),(0,0,2,0),(0,0,2,1),(0,0,2,2),(0,0,2,3),(0,0,3,0),(0,0,3,1),(0,0,3,2),(0,0,3,3),(0,0,4,0),(0,0,4,1),(0,0,4,2),(0,0,5,0),(0,0,5,1),(0,0,5,2),(0,0,6,0),(0,0,6,1),(0,0,7,0),(0,0,7,1),(0,0,8,0),(0,0,9,0),(0,1,1,0),(0,1,1,1),(0,1,1,2),(0,1,1,3),(0,1,2,0),(0,1,2,1),(0,1,2,2),(0,1,2,3),(0,1,3,0),(0,1,3,1),(0,1,3,2),(0,1,4,0),(0,1,4,1),(0,1,4,2),(0,1,5,0),(0,1,5,1),(0,1,6,0),(0,1,6,1),(0,1,7,0),(0,1,8,0)]:=by decide
  refine ⟨rows6_0_p0++rows6_0_p10++rows6_0_p20++rows6_0_p30++rows6_0_p40,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩,hv4⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows6_0_part1:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 6 0 r))=true ∧ keys rs=[(0,2,2,0),(0,2,2,1),(0,2,2,2),(0,2,3,0),(0,2,3,1),(0,2,3,2),(0,2,4,0),(0,2,4,1),(0,2,5,0),(0,2,5,1),(0,2,6,0),(0,2,7,0),(0,3,3,0),(0,3,3,1),(0,3,4,0),(0,3,4,1),(0,3,5,0),(0,3,6,0),(0,4,4,0),(0,4,5,0),(1,0,1,0),(1,0,1,1),(1,0,1,2),(1,0,1,3),(1,0,2,0),(1,0,2,1),(1,0,2,2),(1,0,2,3),(1,0,3,0),(1,0,3,1),(1,0,3,2),(1,0,4,0),(1,0,4,1),(1,0,4,2),(1,0,5,0),(1,0,5,1),(1,0,6,0),(1,0,6,1),(1,0,7,0),(1,0,8,0),(1,1,1,0),(1,1,1,1),(1,1,1,2),(1,1,1,3),(1,1,2,0),(1,1,2,1),(1,1,2,2),(1,1,3,0),(1,1,3,1),(1,1,3,2)] := by
  intro targetMask code pairBit core edge decode good alphaBad exceptional Row rowCheck Key keys
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows6_0_p50:List Row:=[⟨0,2,2,0,![0,0,0,0],13995561341968⟩,
⟨0,2,2,1,![169832609421378,199323467080218,223658682643218,166742503818258],0⟩,
⟨0,2,2,2,![169832609421378,94672833245956,216886094100016,165727550407698],0⟩,
⟨0,2,3,0,![0,0,0,0],13995561341968⟩,
⟨0,2,3,1,![133402431460203,94672295523076,223701914452833,223928193933873],0⟩,
⟨0,2,3,2,![81899529241110,127662679478790,148854098449440,82238043022096],0⟩,
⟨0,2,4,0,![0,0,0,0],13995561341968⟩,
⟨0,2,4,1,![83046570787350,145237703545350,221584716767490,221583458844960],0⟩,
⟨0,2,5,0,![0,0,0,0],13995561341968⟩,
⟨0,2,5,1,![84145545609750,145237167788550,186400613118210,186399103598880],0⟩]
  let rows6_0_p60:List Row:=[⟨0,2,6,0,![0,0,0,0],13995561341968⟩,
⟨0,2,7,0,![0,0,0,0],13995561341968⟩,
⟨0,3,3,0,![0,0,0,0],13995561341968⟩,
⟨0,3,3,1,![0,95776371278596,92886346924816,93161221681456],0⟩,
⟨0,3,4,0,![0,0,0,0],13995561341968⟩,
⟨0,3,4,1,![0,145258921415175,148758990508560,149308738978080],0⟩,
⟨0,3,5,0,![0,0,0,0],13995561341968⟩,
⟨0,3,6,0,![0,0,0,0],13995561341968⟩,
⟨0,4,4,0,![0,0,0,0],13995561341968⟩,
⟨0,4,5,0,![0,0,0,0],13995561341968⟩]
  let rows6_0_p70:List Row:=[⟨1,0,1,0,![223928979432753,223928981410323,205152475963953,223928981410353],0⟩,
⟨1,0,1,1,![201939837396273,223928981410323,205152475963953,205161033388593],0⟩,
⟨1,0,1,2,![201938830763313,223924954878483,223912087806513,184274610573873],0⟩,
⟨1,0,1,3,![133911531763233,215678689173813,216009920382512,133843131851313],0⟩,
⟨1,0,2,0,![223928979432753,182904596755218,205152472692273,223928981410353],0⟩,
⟨1,0,2,1,![205164082767153,182904549569298,205151466059313,205165343035953],0⟩,
⟨1,0,2,2,![220699684189473,200496199791378,223706211313713,203039334224433],0⟩,
⟨1,0,2,3,![152057988843347,77350963802882,111603846780705,153559782224658],0⟩,
⟨1,0,3,0,![118376956711698,182904596755218,205138315019283,223928981410353],0⟩,
⟨1,0,3,1,![118375950078738,182899516404498,223899203028243,205165343035953],0⟩]
  let rows6_0_p80:List Row:=[⟨1,0,3,2,![116319332078418,218083870667538,215670618353717,221801916555573],0⟩,
⟨1,0,4,0,![223928979436833,182904596755218,205138584552723,223927925367093],0⟩,
⟨1,0,4,1,![205092311089185,200496262705938,223653050610513,223927925367093],0⟩,
⟨1,0,4,2,![134576571236385,130453402632225,130088330499105,82238039876357],0⟩,
⟨1,0,5,0,![223928981471265,223928981471265,205131001254945,223928981455905],0⟩,
⟨1,0,5,1,![171007450693665,167915074240545,167610131653665,221583364457505],0⟩,
⟨1,0,6,0,![223928981471265,223928981471265,205131001254945,223928981455905],0⟩,
⟨1,0,6,1,![172106425516065,167983256911905,167609594852385,186398993482785],0⟩,
⟨1,0,7,0,![223928981471265,223928981471265,205131001254945,223928981455905],0⟩,
⟨1,0,8,0,![223928981471265,223928981471265,205131001254945,223928981455905],0⟩]
  let rows6_0_p90:List Row:=[⟨1,1,1,0,![223928979436833,204963497399058,186254671246113,223928980366113],0⟩,
⟨1,1,1,1,![205164082771233,204963497399058,186254671246113,205165341991713],0⟩,
⟨1,1,1,2,![220699684189473,223654658200338,223637496165153,203039333180193],0⟩,
⟨1,1,1,3,![114674730750722,79618706461442,0,153559783207713],0⟩,
⟨1,1,2,0,![223928945944113,184072827851538,205156767651633,223928981410353],0⟩,
⟨1,1,2,1,![223928945944113,184067747500818,223916379494193,205165343035953],0⟩,
⟨1,1,2,2,![129513556173588,219252101763858,215876776784432,221802185122353],0⟩,
⟨1,1,3,0,![129372124242708,184072827851538,205138582521363,223928193933873],0⟩,
⟨1,1,3,1,![129440323625748,201664493802258,223507189956918,223928193933873],0⟩,
⟨1,1,3,2,![221509524790098,148897030029345,148866983104530,100783761072918],0⟩]
  have hv0:rows6_0_p50.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv1:rows6_0_p60.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv2:rows6_0_p70.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv3:rows6_0_p80.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv4:rows6_0_p90.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hc:keys (rows6_0_p50++rows6_0_p60++rows6_0_p70++rows6_0_p80++rows6_0_p90)=[(0,2,2,0),(0,2,2,1),(0,2,2,2),(0,2,3,0),(0,2,3,1),(0,2,3,2),(0,2,4,0),(0,2,4,1),(0,2,5,0),(0,2,5,1),(0,2,6,0),(0,2,7,0),(0,3,3,0),(0,3,3,1),(0,3,4,0),(0,3,4,1),(0,3,5,0),(0,3,6,0),(0,4,4,0),(0,4,5,0),(1,0,1,0),(1,0,1,1),(1,0,1,2),(1,0,1,3),(1,0,2,0),(1,0,2,1),(1,0,2,2),(1,0,2,3),(1,0,3,0),(1,0,3,1),(1,0,3,2),(1,0,4,0),(1,0,4,1),(1,0,4,2),(1,0,5,0),(1,0,5,1),(1,0,6,0),(1,0,6,1),(1,0,7,0),(1,0,8,0),(1,1,1,0),(1,1,1,1),(1,1,1,2),(1,1,1,3),(1,1,2,0),(1,1,2,1),(1,1,2,2),(1,1,3,0),(1,1,3,1),(1,1,3,2)]:=by decide
  refine ⟨rows6_0_p50++rows6_0_p60++rows6_0_p70++rows6_0_p80++rows6_0_p90,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩,hv4⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows6_0_part2:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 6 0 r))=true ∧ keys rs=[(1,1,4,0),(1,1,4,1),(1,1,5,0),(1,1,5,1),(1,1,6,0),(1,1,7,0),(1,2,2,0),(1,2,2,1),(1,2,2,2),(1,2,3,0),(1,2,3,1),(1,2,4,0),(1,2,4,1),(1,2,5,0),(1,2,6,0),(1,3,3,0),(1,3,3,1),(1,3,4,0),(1,3,5,0),(1,4,4,0),(2,0,2,0),(2,0,2,1),(2,0,2,2),(2,0,3,0),(2,0,3,1),(2,0,3,2),(2,0,4,0),(2,0,4,1),(2,0,5,0),(2,0,5,1),(2,0,6,0),(2,0,7,0),(2,1,1,0),(2,1,1,1),(2,1,1,2),(2,1,2,0),(2,1,2,1),(2,1,2,2),(2,1,3,0),(2,1,3,1),(2,1,4,0),(2,1,4,1),(2,1,5,0),(2,1,6,0),(2,2,2,0),(2,2,2,1),(2,2,3,0),(2,2,3,1),(2,2,4,0),(2,2,5,0)] := by
  intro targetMask code pairBit core edge decode good alphaBad exceptional Row rowCheck Key keys
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows6_0_p100:List Row:=[⟨1,1,4,0,![223928980472850,185221213000548,223726076592993,180675342468918],0⟩,
⟨1,1,4,1,![171007450678290,221583463759905,167627317420050,217405108810518],0⟩,
⟨1,1,5,0,![223928980472850,223928981471265,205148181061650,223928981471250],0⟩,
⟨1,1,5,1,![172106425500690,186399109496865,167626781601810,167661218906130],0⟩,
⟨1,1,6,0,![223928980472850,223928981471265,205148181061650,223928981471250],0⟩,
⟨1,1,7,0,![223928980472850,223928981471265,205148181061650,223928981471250],0⟩,
⟨1,2,2,0,![223928979436833,182904596689428,205150396577313,223928963592993],0⟩,
⟨1,2,2,1,![114047160898068,200496262640148,223704590672673,223928963592993],0⟩,
⟨1,2,2,2,![221582537136978,95708089254676,111359033966896,201938679809298],0⟩,
⟨1,2,3,0,![152167144690548,186389440959348,204872566137363,101955167199543],0⟩]
  let rows6_0_p110:List Row:=[⟨1,2,3,1,![152167144690548,95703625270036,216078632784752,101955167199543],0⟩,
⟨1,2,4,0,![100784769794580,181461487936020,223773335130993,218483414106903],0⟩,
⟨1,2,4,1,![101737732702740,146267959943700,167627379290130,149308738962465],0⟩,
⟨1,2,5,0,![100784769794580,181461487936020,205148180017170,223928963761185],0⟩,
⟨1,2,6,0,![100784769794580,181461487936020,205148180017170,223928963761185],0⟩,
⟨1,3,3,0,![223710507708481,131970581762836,223769849598738,221794850529813],0⟩,
⟨1,3,3,1,![0,96807617467156,111649734562561,111924609318961],0⟩,
⟨1,3,4,0,![223928698347585,181461486952980,205146904952850,223928981409825],0⟩,
⟨1,3,5,0,![223928698347585,181461486952980,205146904952850,223928981409825],0⟩,
⟨1,4,4,0,![0,0,0,0],0⟩]
  let rows6_0_p120:List Row:=[⟨2,0,2,0,![83192582709558,180499415257398,205154955724593,223928945944083],0⟩,
⟨2,0,2,1,![83191576076598,180494334906678,223916380680753,205165307569683],0⟩,
⟨2,0,2,2,![81135008231718,215678689169718,216890389005827,221802720019218],0⟩,
⟨2,0,3,0,![83192582713638,181736318644518,205154955724593,223928945959698],0⟩,
⟨2,0,3,1,![84360276947238,199327968866598,223653319176993,223928945959698],0⟩,
⟨2,0,3,2,![134465855251202,78528203293442,92529897340982,200839169295378],0⟩,
⟨2,0,4,0,![84364303479078,202837440336738,223589899379043,198611125503798],0⟩,
⟨2,0,4,1,![171007450693665,220429357945698,92886346662752,214105488394038],0⟩,
⟨2,0,5,0,![223928980488225,223928981455890,205131001193505,223928981455905],0⟩,
⟨2,0,5,1,![172106425516065,186399109481490,167609601733665,167661218890785],0⟩]
  let rows6_0_p130:List Row:=[⟨2,0,6,0,![223928980488225,223928981455890,205131001193505,223928981455905],0⟩,
⟨2,0,7,0,![223928980488225,223928981455890,205131001193505,223928981455905],0⟩,
⟨2,1,1,0,![83192582713638,180568134734118,186327682548513,135969089533458],0⟩,
⟨2,1,1,1,![83191576080678,180563054383398,205018591691553,134796563658258],0⟩,
⟨2,1,1,2,![81135008231718,215747408646438,92869199758112,221802720019218],0⟩,
⟨2,1,2,0,![83192549220663,181736285151543,205159250683953,118376903485203],0⟩,
⟨2,1,2,1,![84360243454263,199327935373623,223646082957873,118376903485203],0⟩,
⟨2,1,2,2,![116873669210627,79696434389762,92804775248432,118375948165908],0⟩,
⟨2,1,3,0,![84364303479078,199331995398438,223919565215793,119548624249623],0⟩,
⟨2,1,3,1,![148205187765108,220429357945698,216911860373552,119548624249623],0⟩]
  let rows6_0_p140:List Row:=[⟨2,1,4,0,![223928980488225,203985925772148,223777898402673,198336248649783],0⟩,
⟨2,1,4,1,![167661469581345,147367518384660,167610198308385,77840416080647],0⟩,
⟨2,1,5,0,![223928980488225,182560999436820,205130999035425,223928981455905],0⟩,
⟨2,1,6,0,![223928980488225,182560999436820,205130999035425,223928981455905],0⟩,
⟨2,2,2,0,![84364303479078,199331995398438,223915321624353,204134482920978],0⟩,
⟨2,2,2,1,![222755081098338,220429357879908,217173854688002,220703661442578],0⟩,
⟨2,2,3,0,![170931857462148,205154153730948,223777898599233,219587221750548],0⟩,
⟨2,2,3,1,![170931740480388,114399803446036,93006630200192,165800541042708],0⟩,
⟨2,2,4,0,![118376956756500,182560999436820,93006630200192,133902909449748],0⟩,
⟨2,2,5,0,![118376956756500,182560999436820,205146904626450,223928981455905],0⟩]
  have hv0:rows6_0_p100.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv1:rows6_0_p110.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv2:rows6_0_p120.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv3:rows6_0_p130.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv4:rows6_0_p140.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hc:keys (rows6_0_p100++rows6_0_p110++rows6_0_p120++rows6_0_p130++rows6_0_p140)=[(1,1,4,0),(1,1,4,1),(1,1,5,0),(1,1,5,1),(1,1,6,0),(1,1,7,0),(1,2,2,0),(1,2,2,1),(1,2,2,2),(1,2,3,0),(1,2,3,1),(1,2,4,0),(1,2,4,1),(1,2,5,0),(1,2,6,0),(1,3,3,0),(1,3,3,1),(1,3,4,0),(1,3,5,0),(1,4,4,0),(2,0,2,0),(2,0,2,1),(2,0,2,2),(2,0,3,0),(2,0,3,1),(2,0,3,2),(2,0,4,0),(2,0,4,1),(2,0,5,0),(2,0,5,1),(2,0,6,0),(2,0,7,0),(2,1,1,0),(2,1,1,1),(2,1,1,2),(2,1,2,0),(2,1,2,1),(2,1,2,2),(2,1,3,0),(2,1,3,1),(2,1,4,0),(2,1,4,1),(2,1,5,0),(2,1,6,0),(2,2,2,0),(2,2,2,1),(2,2,3,0),(2,2,3,1),(2,2,4,0),(2,2,5,0)]:=by decide
  refine ⟨rows6_0_p100++rows6_0_p110++rows6_0_p120++rows6_0_p130++rows6_0_p140,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩,hv4⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows6_0_part3:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 6 0 r))=true ∧ keys rs=[(2,3,3,0),(2,3,4,0),(3,0,3,0),(3,0,3,1),(3,0,4,0),(3,0,4,1),(3,0,5,0),(3,0,6,0),(3,1,1,0),(3,1,1,1),(3,1,1,2),(3,1,2,0),(3,1,2,1),(3,1,3,0),(3,1,3,1),(3,1,4,0),(3,1,5,0),(3,2,2,0),(3,2,2,1),(3,2,3,0),(3,2,4,0),(3,3,3,0),(4,0,4,0),(4,0,5,0),(4,1,1,0),(4,1,1,1),(4,1,2,0),(4,1,2,1),(4,1,3,0),(4,1,4,0),(4,2,2,0),(4,2,3,0),(5,1,1,0),(5,1,1,1),(5,1,2,0),(5,1,3,0),(5,2,2,0),(6,1,1,0),(6,1,2,0),(7,1,1,0)] := by
  intro targetMask code pairBit core edge decode good alphaBad exceptional Row rowCheck Key keys
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows6_0_p150:List Row:=[⟨2,3,3,0,![220412258103361,133070044111636,217241785639682,135006715913748],0⟩,
⟨2,3,4,0,![223928980480065,182560999436820,205147174490130,223928193933600],0⟩,
⟨3,0,3,0,![154732196008818,199332811256103,223726613594913,203030677509138],0⟩,
⟨3,0,3,1,![153196225524482,216924728865063,111337306367747,219604150932498],0⟩,
⟨3,0,4,0,![223637492217632,216928755396903,200466199234307,220691046159378],0⟩,
⟨3,0,4,1,![101737732718880,79696450917122,92957768323952,93232643082032],0⟩,
⟨3,0,5,0,![100784769810720,181736365842720,205131000149025,223928963776530],0⟩,
⟨3,0,6,0,![100784769810720,181736365842720,205131000149025,223928963776530],0⟩,
⟨3,1,1,0,![153559673082738,180568132702503,205090800833313,223928963777298],0⟩,
⟨3,1,1,1,![223635903624992,198159798653223,223512088891698,223928963777298],0⟩]
  let rows6_0_p160:List Row:=[⟨3,1,1,2,![111380222457632,111376195925792,92940621484832,153559785353508],0⟩,
⟨3,1,2,0,![137140009964163,199332777763128,205026376323633,137140828119828],0⟩,
⟨3,1,2,1,![135604039483907,216924695372088,111337304336387,137140828119828],0⟩,
⟨3,1,3,0,![166899839275908,216928755396903,223782464951073,221794852623378],0⟩,
⟨3,1,3,1,![166424456889092,80864682013442,111363325339952,132816015271188],0⟩,
⟨3,1,4,0,![100784769810720,222750538273668,111689742852992,133902910498068],0⟩,
⟨3,1,5,0,![100784769810720,181736365842720,205129455535905,223928963776530],0⟩,
⟨3,2,2,0,![223927624602738,216928755396903,223851184423713,222898122347028],0⟩,
⟨3,2,2,1,![216231043206002,97288636830212,111689744229122,133915526833428],0⟩,
⟨3,2,3,0,![189696469963668,223918766232468,111552055837187,135006716962068],0⟩]
  let rows6_0_p170:List Row:=[⟨3,2,4,0,![100784769802560,182904549744960,93078050878352,97065227756297],0⟩,
⟨3,3,3,0,![98439768191296,153551905297156,111757675180802,100376664179207],0⟩,
⟨4,0,4,0,![219239730984992,116023302071042,130097724606467,219237874571312],0⟩,
⟨4,0,5,0,![223928698344450,181736364859680,205129725084705,223928981148690],0⟩,
⟨4,1,1,0,![223919819274272,223919819274272,184274689278752,223919819293472],0⟩,
⟨4,1,1,1,![219237875005472,219237875005472,111706853057312,130136607916832],0⟩,
⟨4,1,2,0,![153342238298627,223709147834672,201634848852227,153342232373507],0⟩,
⟨4,1,2,1,![154294396097027,130106516973872,111337490004227,146563534563587],0⟩,
⟨4,1,3,0,![185155095532292,117191533167362,130097722575107,219237874962992],0⟩,
⟨4,1,4,0,![223928698344450,100777779921812,111757137982352,92919214553657],0⟩]
  let rows6_0_p180:List Row:=[⟨4,2,2,0,![111850554852482,219239730984992,130454340023042,118037570734082],0⟩,
⟨4,2,3,0,![199665106944932,101946007880612,111620960981507,130105778676272],0⟩,
⟨5,1,1,0,![223782380386592,223782380386592,149163331633952,223782380409632],0⟩,
⟨5,1,1,1,![148869148719392,148869148719392,111778793829152,130139845989152],0⟩,
⟨5,1,2,0,![167635890512387,220410629794352,148858291833347,167635883600387],0⟩,
⟨5,1,3,0,![203845720515332,118358691582722,130097925016067,148869148680752],0⟩,
⟨5,2,2,0,![111923503236242,148871272085792,130521986876162,119140303653122],0⟩,
⟨6,1,1,0,![221583357196832,221583357196832,149236312523552,221583357223712],0⟩,
⟨6,1,2,0,![185227272303107,167634088504112,148857487641347,185227264404227],0⟩,
⟨7,1,1,0,![186398985173792,186398985173792,149308790096672,186398985204512],0⟩]
  have hv0:rows6_0_p150.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv1:rows6_0_p160.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv2:rows6_0_p170.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hv3:rows6_0_p180.all (fun r=>decide (rowCheck 6 0 r))=true:=by decide
  have hc:keys (rows6_0_p150++rows6_0_p160++rows6_0_p170++rows6_0_p180)=[(2,3,3,0),(2,3,4,0),(3,0,3,0),(3,0,3,1),(3,0,4,0),(3,0,4,1),(3,0,5,0),(3,0,6,0),(3,1,1,0),(3,1,1,1),(3,1,1,2),(3,1,2,0),(3,1,2,1),(3,1,3,0),(3,1,3,1),(3,1,4,0),(3,1,5,0),(3,2,2,0),(3,2,2,1),(3,2,3,0),(3,2,4,0),(3,3,3,0),(4,0,4,0),(4,0,5,0),(4,1,1,0),(4,1,1,1),(4,1,2,0),(4,1,2,1),(4,1,3,0),(4,1,4,0),(4,2,2,0),(4,2,3,0),(5,1,1,0),(5,1,1,1),(5,1,2,0),(5,1,3,0),(5,2,2,0),(6,1,1,0),(6,1,2,0),(7,1,1,0)]:=by decide
  refine ⟨rows6_0_p150++rows6_0_p160++rows6_0_p170++rows6_0_p180,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows6_0:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 6 0 r))=true ∧ keys rs=grid 6 0 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  obtain ⟨rs0,hvv0,hk0⟩:=packed_rows6_0_part0
  have hv0:rs0.all (fun r=>decide (rowCheck 6 0 r))=true:=hvv0
  have hc0:keys rs0=[(0,0,0,0),(0,0,0,1),(0,0,0,2),(0,0,0,3),(0,0,0,4),(0,0,1,0),(0,0,1,1),(0,0,1,2),(0,0,1,3),(0,0,1,4),(0,0,2,0),(0,0,2,1),(0,0,2,2),(0,0,2,3),(0,0,3,0),(0,0,3,1),(0,0,3,2),(0,0,3,3),(0,0,4,0),(0,0,4,1),(0,0,4,2),(0,0,5,0),(0,0,5,1),(0,0,5,2),(0,0,6,0),(0,0,6,1),(0,0,7,0),(0,0,7,1),(0,0,8,0),(0,0,9,0),(0,1,1,0),(0,1,1,1),(0,1,1,2),(0,1,1,3),(0,1,2,0),(0,1,2,1),(0,1,2,2),(0,1,2,3),(0,1,3,0),(0,1,3,1),(0,1,3,2),(0,1,4,0),(0,1,4,1),(0,1,4,2),(0,1,5,0),(0,1,5,1),(0,1,6,0),(0,1,6,1),(0,1,7,0),(0,1,8,0)]:=hk0
  obtain ⟨rs1,hvv1,hk1⟩:=packed_rows6_0_part1
  have hv1:rs1.all (fun r=>decide (rowCheck 6 0 r))=true:=hvv1
  have hc1:keys rs1=[(0,2,2,0),(0,2,2,1),(0,2,2,2),(0,2,3,0),(0,2,3,1),(0,2,3,2),(0,2,4,0),(0,2,4,1),(0,2,5,0),(0,2,5,1),(0,2,6,0),(0,2,7,0),(0,3,3,0),(0,3,3,1),(0,3,4,0),(0,3,4,1),(0,3,5,0),(0,3,6,0),(0,4,4,0),(0,4,5,0),(1,0,1,0),(1,0,1,1),(1,0,1,2),(1,0,1,3),(1,0,2,0),(1,0,2,1),(1,0,2,2),(1,0,2,3),(1,0,3,0),(1,0,3,1),(1,0,3,2),(1,0,4,0),(1,0,4,1),(1,0,4,2),(1,0,5,0),(1,0,5,1),(1,0,6,0),(1,0,6,1),(1,0,7,0),(1,0,8,0),(1,1,1,0),(1,1,1,1),(1,1,1,2),(1,1,1,3),(1,1,2,0),(1,1,2,1),(1,1,2,2),(1,1,3,0),(1,1,3,1),(1,1,3,2)]:=hk1
  obtain ⟨rs2,hvv2,hk2⟩:=packed_rows6_0_part2
  have hv2:rs2.all (fun r=>decide (rowCheck 6 0 r))=true:=hvv2
  have hc2:keys rs2=[(1,1,4,0),(1,1,4,1),(1,1,5,0),(1,1,5,1),(1,1,6,0),(1,1,7,0),(1,2,2,0),(1,2,2,1),(1,2,2,2),(1,2,3,0),(1,2,3,1),(1,2,4,0),(1,2,4,1),(1,2,5,0),(1,2,6,0),(1,3,3,0),(1,3,3,1),(1,3,4,0),(1,3,5,0),(1,4,4,0),(2,0,2,0),(2,0,2,1),(2,0,2,2),(2,0,3,0),(2,0,3,1),(2,0,3,2),(2,0,4,0),(2,0,4,1),(2,0,5,0),(2,0,5,1),(2,0,6,0),(2,0,7,0),(2,1,1,0),(2,1,1,1),(2,1,1,2),(2,1,2,0),(2,1,2,1),(2,1,2,2),(2,1,3,0),(2,1,3,1),(2,1,4,0),(2,1,4,1),(2,1,5,0),(2,1,6,0),(2,2,2,0),(2,2,2,1),(2,2,3,0),(2,2,3,1),(2,2,4,0),(2,2,5,0)]:=hk2
  obtain ⟨rs3,hvv3,hk3⟩:=packed_rows6_0_part3
  have hv3:rs3.all (fun r=>decide (rowCheck 6 0 r))=true:=hvv3
  have hc3:keys rs3=[(2,3,3,0),(2,3,4,0),(3,0,3,0),(3,0,3,1),(3,0,4,0),(3,0,4,1),(3,0,5,0),(3,0,6,0),(3,1,1,0),(3,1,1,1),(3,1,1,2),(3,1,2,0),(3,1,2,1),(3,1,3,0),(3,1,3,1),(3,1,4,0),(3,1,5,0),(3,2,2,0),(3,2,2,1),(3,2,3,0),(3,2,4,0),(3,3,3,0),(4,0,4,0),(4,0,5,0),(4,1,1,0),(4,1,1,1),(4,1,2,0),(4,1,2,1),(4,1,3,0),(4,1,4,0),(4,2,2,0),(4,2,3,0),(5,1,1,0),(5,1,1,1),(5,1,2,0),(5,1,3,0),(5,2,2,0),(6,1,1,0),(6,1,2,0),(7,1,1,0)]:=hk3
  refine ⟨rs0++rs1++rs2++rs3,?_,?_⟩
  · simp only [List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩
  · simp only [keys,List.map_append] at hc0 hc1 hc2 hc3 ⊢
    rw [hc0,hc1,hc2,hc3]
    decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows6_1:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 6 1 r))=true ∧ keys rs=grid 6 1 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows6_1_p0:List Row:=[⟨1,1,1,0,![223928930219553,205032213799698,186327685743393,223928931152673],0⟩,
⟨1,1,1,1,![204825049904673,205010759934738,180830128669473,204826057470753],0⟩,
⟨1,1,1,2,![221322740774433,216031377580818,216014215545633,81066574836513],0⟩,
⟨1,1,2,0,![223927890093873,185241054831378,205160996562993,223927925563953],0⟩,
⟨1,1,2,1,![223521210378033,79687425811218,223508643866673,198641305608753],0⟩,
⟨1,1,2,2,![147660079264533,79687425811218,148798263693570,82237509169713],0⟩,
⟨1,1,3,0,![148042348131093,185219585237778,204795254691603,223907005428273],0⟩,
⟨1,1,3,1,![147655549416213,79691987116818,215883892560183,216304913314353],0⟩,
⟨1,1,4,0,![223928981459970,80840623854453,223769312531313,76290458359863],0⟩,
⟨1,1,4,1,![167661470553090,167502327202080,148797695373570,77840416080663],0⟩]
  let rows6_1_p10:List Row:=[⟨1,1,5,0,![223928981459970,204894778048800,186181656932610,223928979443970],0⟩,
⟨1,1,6,0,![223928981459970,204894778048800,186181656932610,223928979443970],0⟩,
⟨1,2,2,0,![223907790927393,184051354010133,204811363649313,223907775087393],0⟩,
⟨1,2,2,1,![132262386688533,78523755889173,216081310053153,216305682973473],0⟩,
⟨1,2,3,0,![163235276460933,82008851813253,198348780368403,119521869766968],0⟩,
⟨1,2,3,1,![170931723703173,114468522922756,130314857583376,110824560992568],0⟩,
⟨1,2,4,0,![118376956760580,182629718913540,216150053462913,219106453918488],0⟩,
⟨1,2,5,0,![118376956760580,182629718913540,186181655888130,100784753087520],0⟩,
⟨1,3,3,0,![97266963132736,133138763588356,216146568979218,222417890341398],0⟩,
⟨1,3,4,0,![100783685509440,182629718913540,204872296599810,223928193933600],0⟩]
  let rows6_1_p20:List Row:=[⟨2,1,2,0,![100763278319928,182883058262328,204820217755953,135947632584723],0⟩,
⟨2,1,2,1,![101475974455608,77355444412728,216022802338353,128345540470803],0⟩,
⟨2,1,3,0,![101931006046503,200474741977383,223511828605233,137115326817048],0⟩,
⟨2,1,3,1,![166351710851973,80864681988978,111366132965432,128418018042648],0⟩,
⟨2,1,4,0,![83192583770145,82013150647173,216154616734593,76359178561848],0⟩,
⟨2,1,5,0,![83192583770145,205032150925845,205129454552865,83192584733985],0⟩,
⟨2,2,2,0,![101931006046503,200474741977383,223507585013793,204825973774098],0⟩,
⟨2,2,2,1,![83190136706418,80864681857653,111700469318432,81138968712978],0⟩,
⟨2,2,3,0,![180900477670293,83181378605973,216154616931153,220210261562133],0⟩,
⟨2,2,4,0,![135969076806165,185240944771605,111769211679632,152049415825173],0⟩]
  let rows6_1_p30:List Row:=[⟨2,3,3,0,![80847582146641,153551871804181,111757675180802,153153222289173],0⟩,
⟨3,1,3,0,![185561758438293,218067208057128,216159184331553,222417892435218],0⟩,
⟨3,1,4,0,![110680425386280,83185593881493,130452325315472,152049416873493],0⟩,
⟨3,2,2,0,![216304075543938,218067208057128,216227903804193,223521162158613],0⟩,
⟨3,2,3,0,![198565595321253,84353821840293,111620960981507,153153223337493],0⟩,
⟨4,2,2,0,![148871272085792,117190460420612,130125844953632,148871260189472],0⟩]
  have hv0:rows6_1_p0.all (fun r=>decide (rowCheck 6 1 r))=true:=by decide
  have hv1:rows6_1_p10.all (fun r=>decide (rowCheck 6 1 r))=true:=by decide
  have hv2:rows6_1_p20.all (fun r=>decide (rowCheck 6 1 r))=true:=by decide
  have hv3:rows6_1_p30.all (fun r=>decide (rowCheck 6 1 r))=true:=by decide
  have hc:keys (rows6_1_p0++rows6_1_p10++rows6_1_p20++rows6_1_p30)=grid 6 1:=by decide
  refine ⟨rows6_1_p0++rows6_1_p10++rows6_1_p20++rows6_1_p30,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨hv0,hv1⟩,hv2⟩,hv3⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rows6_2:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  ∃ rs:List Row, rs.all (fun r=>decide (rowCheck 6 2 r))=true ∧ keys rs=grid 6 2 := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional Row rowCheck Key keys grid
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let rows6_2_p0:List Row:=[⟨2,2,2,0,![119111161557288,96090142093608,216915095496993,100376665221138],0⟩,
⟨2,2,3,0,![198565561832358,84353788351398,93082614346593,98169035399958],0⟩]
  have hv0:rows6_2_p0.all (fun r=>decide (rowCheck 6 2 r))=true:=by decide
  have hc:keys (rows6_2_p0)=grid 6 2:=by decide
  refine ⟨rows6_2_p0,?_,hc⟩
  try simp only [List.all_append,Bool.and_eq_true]
  exact hv0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_empty_grids :
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  (grid 0 0=[]) ∧
  (grid 0 1=[]) ∧
  (grid 0 3=[]) ∧
  (grid 0 4=[]) ∧
  (grid 0 5=[]) ∧
  (grid 0 6=[]) ∧
  (grid 0 7=[]) ∧
  (grid 0 8=[]) ∧
  (grid 0 9=[]) ∧
  (grid 1 0=[]) ∧
  (grid 1 3=[]) ∧
  (grid 1 4=[]) ∧
  (grid 1 5=[]) ∧
  (grid 1 6=[]) ∧
  (grid 1 7=[]) ∧
  (grid 1 8=[]) ∧
  (grid 1 9=[]) ∧
  (grid 2 6=[]) ∧
  (grid 2 7=[]) ∧
  (grid 2 8=[]) ∧
  (grid 2 9=[]) ∧
  (grid 3 7=[]) ∧
  (grid 3 8=[]) ∧
  (grid 3 9=[]) ∧
  (grid 4 0=[]) ∧
  (grid 4 3=[]) ∧
  (grid 4 4=[]) ∧
  (grid 4 5=[]) ∧
  (grid 4 6=[]) ∧
  (grid 4 7=[]) ∧
  (grid 4 8=[]) ∧
  (grid 4 9=[]) ∧
  (grid 5 4=[]) ∧
  (grid 5 5=[]) ∧
  (grid 5 6=[]) ∧
  (grid 5 7=[]) ∧
  (grid 5 8=[]) ∧
  (grid 5 9=[]) ∧
  (grid 6 3=[]) ∧
  (grid 6 4=[]) ∧
  (grid 6 5=[]) ∧
  (grid 6 6=[]) ∧
  (grid 6 7=[]) ∧
  (grid 6 8=[]) ∧
  (grid 6 9=[]) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_table_cover :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (h:eligible e a b c d q) (hs:sorted e a b c d), (∃ n,alphaBad e a b c d q n) ∨ (∃ n,good m e a b c d q n) ∨ exceptional m e a b c d q := by
  intro targetMask code pairBit core need eligible edge decode good sorted alphaBad exceptional
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let Row:=Fin 10×Fin 10×Fin 10×Fin 5×(Fin 4→Nat)×Nat
  let rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Prop :=
    alphaBad e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 ∨ ∀ m:Fin 4,good m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.1 m) ∨ exceptional m e a r.1 r.2.1 r.2.2.1 r.2.2.2.1
  letI inst_rowCheck (e:Fin 7) (a:Fin 10) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
  let Key:=Fin 10×Fin 10×Fin 10×Fin 5
  let keys (rs:List Row):List Key:=rs.map (fun r=>(r.1,r.2.1,r.2.2.1,r.2.2.2.1))
  let grid (e:Fin 7) (a:Fin 10):List Key :=
    (((List.range (10-a.val)).flatMap fun b=>
      (List.range (10-a.val-b)).flatMap fun c=>
      (List.range (10-a.val-b-c)).flatMap fun d=>
      (List.range ((9-a.val-b-c-d)/2+1)).map fun q=>
        (Fin.ofNat 10 b,Fin.ofNat 10 c,Fin.ofNat 10 d,Fin.ofNat 5 q))).filter
          (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ sorted e a z.1 z.2.1 z.2.2.1))
  have rows_lift : ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (h:eligible e a b c d q) (hs:sorted e a b c d) (rs:List Row)
    (hvalid:rs.all (fun r=>decide (rowCheck e a r))=true) (hcomplete:keys rs=grid e a), (∃ n,alphaBad e a b c d q n) ∨ (∃ n,good m e a b c d q n) ∨ exceptional m e a b c d q := packed_table_cover_rows
  have memGrid : ∀ (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (hel:eligible e a b c d q) (hs:sorted e a b c d), (b,c,d,q)∈grid e a := packed_mem_grid
  intro m e a b c d q h hs
  fin_cases e <;> fin_cases a
  · have hh:=memGrid 0 0 b c d q h hs
    have hnil : grid 0 0=[] := packed_empty_grids.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 0 1 b c d q h hs
    have hnil : grid 0 1=[] := packed_empty_grids.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows0_2
    exact rows_lift m 0 2 b c d q h hs rs hvalid hcomplete
  · have hh:=memGrid 0 3 b c d q h hs
    have hnil : grid 0 3=[] := packed_empty_grids.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 0 4 b c d q h hs
    have hnil : grid 0 4=[] := packed_empty_grids.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 0 5 b c d q h hs
    have hnil : grid 0 5=[] := packed_empty_grids.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 0 6 b c d q h hs
    have hnil : grid 0 6=[] := packed_empty_grids.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 0 7 b c d q h hs
    have hnil : grid 0 7=[] := packed_empty_grids.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 0 8 b c d q h hs
    have hnil : grid 0 8=[] := packed_empty_grids.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 0 9 b c d q h hs
    have hnil : grid 0 9=[] := packed_empty_grids.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 1 0 b c d q h hs
    have hnil : grid 1 0=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows1_1
    exact rows_lift m 1 1 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows1_2
    exact rows_lift m 1 2 b c d q h hs rs hvalid hcomplete
  · have hh:=memGrid 1 3 b c d q h hs
    have hnil : grid 1 3=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 1 4 b c d q h hs
    have hnil : grid 1 4=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 1 5 b c d q h hs
    have hnil : grid 1 5=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 1 6 b c d q h hs
    have hnil : grid 1 6=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 1 7 b c d q h hs
    have hnil : grid 1 7=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 1 8 b c d q h hs
    have hnil : grid 1 8=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 1 9 b c d q h hs
    have hnil : grid 1 9=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows2_0
    exact rows_lift m 2 0 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows2_1
    exact rows_lift m 2 1 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows2_2
    exact rows_lift m 2 2 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows2_3
    exact rows_lift m 2 3 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows2_4
    exact rows_lift m 2 4 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows2_5
    exact rows_lift m 2 5 b c d q h hs rs hvalid hcomplete
  · have hh:=memGrid 2 6 b c d q h hs
    have hnil : grid 2 6=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 2 7 b c d q h hs
    have hnil : grid 2 7=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 2 8 b c d q h hs
    have hnil : grid 2 8=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 2 9 b c d q h hs
    have hnil : grid 2 9=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows3_0
    exact rows_lift m 3 0 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows3_1
    exact rows_lift m 3 1 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows3_2
    exact rows_lift m 3 2 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows3_3
    exact rows_lift m 3 3 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows3_4
    exact rows_lift m 3 4 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows3_5
    exact rows_lift m 3 5 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows3_6
    exact rows_lift m 3 6 b c d q h hs rs hvalid hcomplete
  · have hh:=memGrid 3 7 b c d q h hs
    have hnil : grid 3 7=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 3 8 b c d q h hs
    have hnil : grid 3 8=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 3 9 b c d q h hs
    have hnil : grid 3 9=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 4 0 b c d q h hs
    have hnil : grid 4 0=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows4_1
    exact rows_lift m 4 1 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows4_2
    exact rows_lift m 4 2 b c d q h hs rs hvalid hcomplete
  · have hh:=memGrid 4 3 b c d q h hs
    have hnil : grid 4 3=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 4 4 b c d q h hs
    have hnil : grid 4 4=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 4 5 b c d q h hs
    have hnil : grid 4 5=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 4 6 b c d q h hs
    have hnil : grid 4 6=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 4 7 b c d q h hs
    have hnil : grid 4 7=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 4 8 b c d q h hs
    have hnil : grid 4 8=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 4 9 b c d q h hs
    have hnil : grid 4 9=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows5_0
    exact rows_lift m 5 0 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows5_1
    exact rows_lift m 5 1 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows5_2
    exact rows_lift m 5 2 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows5_3
    exact rows_lift m 5 3 b c d q h hs rs hvalid hcomplete
  · have hh:=memGrid 5 4 b c d q h hs
    have hnil : grid 5 4=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 5 5 b c d q h hs
    have hnil : grid 5 5=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 5 6 b c d q h hs
    have hnil : grid 5 6=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 5 7 b c d q h hs
    have hnil : grid 5 7=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 5 8 b c d q h hs
    have hnil : grid 5 8=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 5 9 b c d q h hs
    have hnil : grid 5 9=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows6_0
    exact rows_lift m 6 0 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows6_1
    exact rows_lift m 6 1 b c d q h hs rs hvalid hcomplete
  ·
    obtain ⟨rs,hvalid,hcomplete⟩:=packed_rows6_2
    exact rows_lift m 6 2 b c d q h hs rs hvalid hcomplete
  · have hh:=memGrid 6 3 b c d q h hs
    have hnil : grid 6 3=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 6 4 b c d q h hs
    have hnil : grid 6 4=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 6 5 b c d q h hs
    have hnil : grid 6 5=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 6 6 b c d q h hs
    have hnil : grid 6 6=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 6 7 b c d q h hs
    have hnil : grid 6 7=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 6 8 b c d q h hs
    have hnil : grid 6 8=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim
  · have hh:=memGrid 6 9 b c d q h hs
    have hnil : grid 6 9=[] := packed_empty_grids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hnil] at hh
    exact (List.not_mem_nil hh).elim

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue0:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows0_0:List (Nat×Nat):= [(2702, 222464145818141), (2716, 222537158034221), (2730, 222532864181021), (2744, 222519978435341), (2758, 222464145818141), (2772, 222451259027981), (2786, 222386835566861), (2801, 222657060874061), (2830, 222464397476381), (2844, 222537409692461)]
  let rescueRows0_1:List (Nat×Nat):= [(2858, 222533115839261), (2872, 222520230093581), (2886, 222464397476381), (2900, 222451510686221), (2914, 222387087225101), (2929, 222588341397581), (3214, 221364634190365), (3228, 221437646406445), (3242, 221433352553245), (3256, 221420466807565)]
  let rescueRows0_2:List (Nat×Nat):= [(3270, 221364634190365), (3284, 221351747400205), (3298, 221287323939085), (3313, 221557549246285), (3342, 221364885848605), (3356, 221437898064685), (3370, 221433604211485), (3384, 221420718465805), (3398, 221364885848605), (3412, 221351999058445)]
  let rescueRows0_3:List (Nat×Nat):= [(3426, 221287575597325), (3441, 221488829769805), (4750, 204871959773725), (4764, 204944971989805), (4778, 204940678136605), (4792, 204927792390925), (4806, 204871959773725), (4820, 204859072983565), (4834, 204794649522445), (4849, 205064874829645)]
  let rescueRows0_4:List (Nat×Nat):= [(4878, 204872211431965), (4892, 204945223648045), (4906, 204940929794845), (4920, 204928044049165), (4934, 204872211431965), (4948, 204859324641805), (4962, 204794901180685), (4977, 204996155353165), (5262, 203772448145949), (5276, 203845460362029)]
  let rescueRows0_5:List (Nat×Nat):= [(5290, 203841166508829), (5304, 203828280763149), (5318, 203772448145949), (5332, 203759561355789), (5346, 203695137894669), (5361, 203965363201869), (5390, 203772699804189), (5404, 203845712020269), (5418, 203841418167069), (5432, 203828532421389)]
  let rescueRows0_6:List (Nat×Nat):= [(5446, 203772699804189), (5460, 203759813014029), (5474, 203695389552909), (5489, 203896643725389)]
  let rescueRows0:List (Nat×Nat):= rescueRows0_0 ++ rescueRows0_1 ++ rescueRows0_2 ++ rescueRows0_3 ++ rescueRows0_4 ++ rescueRows0_5 ++ rescueRows0_6
  (cert 2 3 0 1 1 1 3 rescueRows0) ∧ (∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 1 1 1 3 r s) rescueRows0=true∨(patMask 0 1 1 1 3 r s).testBit 0=false) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue1:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows1_0:List (Nat×Nat):= [(14, 223928988878081), (28, 223928981458241), (490, 223928979477761), (504, 223928703591440), (7686, 148871272126721), (7700, 148870996243472)]
  let rescueRows1:List (Nat×Nat):= rescueRows1_0
  (cert 0 3 0 1 4 4 0 rescueRows1) ∧ (∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 1 4 4 0 r s) rescueRows1=true∨(patMask 0 1 4 4 0 r s).testBit 2=false) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue2:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let armsOK (u:Nat):Prop :=
    ¬(u.testBit 1=true∧u.testBit 2=true) ∧
    ¬(u.testBit 1=true∧u.testBit 3=true) ∧
    ¬(u.testBit 2=true∧u.testBit 3=true)
  letI inst_armsOK (u:Nat):Decidable (armsOK u):=by unfold armsOK;infer_instance
  let rescueRows2_0:List (Nat×Nat):= [(14, 223930308957296), (124, 12823839592781), (906, 154732196011376), (7174, 203991179074976)]
  let rescueRows2:List (Nat×Nat):= rescueRows2_0
  (cert 0 3 0 3 3 3 0 rescueRows2) ∧ (∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 3 3 3 0 r s) rescueRows2=true∨armsOK (patMask 0 3 3 3 0 r s)) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue3:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let armsOK (u:Nat):Prop :=
    ¬(u.testBit 1=true∧u.testBit 2=true) ∧
    ¬(u.testBit 1=true∧u.testBit 3=true) ∧
    ¬(u.testBit 2=true∧u.testBit 3=true)
  letI inst_armsOK (u:Nat):Decidable (armsOK u):=by unfold armsOK;infer_instance
  let rescueRows3_0:List (Nat×Nat):= [(14, 181736371151111), (124, 182904597315911), (906, 199332811297031), (7174, 146542613483786)]
  let rescueRows3:List (Nat×Nat):= rescueRows3_0
  (cert 1 3 0 3 3 3 0 rescueRows3) ∧ (∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 3 3 3 0 r s) rescueRows3=true∨armsOK (patMask 0 3 3 3 0 r s)) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue4:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows4_0:List (Nat×Nat):= [(2716, 222673757017901), (2730, 222403381100861), (2744, 222652481693501), (2773, 222459850920461), (2786, 222391131513101), (2844, 222605037541421), (2858, 222403380117821), (2872, 222583762217021), (2901, 222460102578701), (2914, 222391383171341)]
  let rescueRows4_1:List (Nat×Nat):= [(3228, 221574245390125), (3242, 221303869473085), (3256, 221552970065725), (3285, 221360339292685), (3298, 221291619885325), (3356, 221505525913645), (3370, 221303868490045), (3384, 221484250589245), (3413, 221360590950925), (3426, 221291871543565)]
  let rescueRows4_2:List (Nat×Nat):= [(4764, 205081570973485), (4778, 204811195056445), (4792, 205060295649085), (4821, 204867664876045), (4834, 204798945468685), (4892, 205012851497005), (4906, 204811194073405), (4920, 204991576172605), (4949, 204867916534285), (4962, 204799197126925)]
  let rescueRows4_3:List (Nat×Nat):= [(5276, 203982059345709), (5290, 203711683428669), (5304, 203960784021309), (5333, 203768153248269), (5346, 203699433840909), (5404, 203913339869229), (5418, 203711682445629), (5432, 203892064544829), (5461, 203768404906509), (5474, 203699685499149)]
  let rescueRows4:List (Nat×Nat):= rescueRows4_0 ++ rescueRows4_1 ++ rescueRows4_2 ++ rescueRows4_3
  (cert 2 5 0 1 1 1 3 rescueRows4) ∧ (∀ r s:Fin 16,coreInd 5 r→subGate (patMask 0 1 1 1 3 r s) rescueRows4=true∨(patMask 0 1 1 1 3 r s).testBit 1=false) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue5:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows5_0:List (Nat×Nat):= [(252, 223926824539266), (266, 223928695181352), (504, 223928690005032), (7938, 130103348181288)]
  let rescueRows5:List (Nat×Nat):= rescueRows5_0
  (cert 0 5 0 4 1 4 0 rescueRows5) ∧ (∀ r s:Fin 16,coreInd 5 r→subGate (patMask 0 4 1 4 0 r s) rescueRows5=true∨(patMask 0 4 1 4 0 r s).testBit 1=false) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue6:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows6_0:List (Nat×Nat):= [(2732, 222402559017821), (2739, 222524270195981), (2740, 222515682350381), (2764, 222398264050541), (2771, 222455550719501), (2772, 222446962873901), (2860, 222402558034781), (2867, 222524521854221), (2868, 222515934008621), (2892, 222398263067501)]
  let rescueRows6_1:List (Nat×Nat):= [(2899, 222455802377741), (2900, 222447214532141), (3244, 221303047390045), (3251, 221424758568205), (3252, 221416170722605), (3276, 221298752422765), (3283, 221356039091725), (3284, 221347451246125), (3372, 221303046407005), (3379, 221425010226445)]
  let rescueRows6_2:List (Nat×Nat):= [(3380, 221416422380845), (3404, 221298751439725), (3411, 221356290749965), (3412, 221347702904365), (4780, 204810372973405), (4787, 204932084151565), (4788, 204923496305965), (4812, 204806078006125), (4819, 204863364675085), (4820, 204854776829485)]
  let rescueRows6_3:List (Nat×Nat):= [(4908, 204810371990365), (4915, 204932335809805), (4916, 204923747964205), (4940, 204806077023085), (4947, 204863616333325), (4948, 204855028487725), (5292, 203710861345629), (5299, 203832572523789), (5300, 203823984678189), (5324, 203706566378349)]
  let rescueRows6_4:List (Nat×Nat):= [(5331, 203763853047309), (5332, 203755265201709), (5420, 203710860362589), (5427, 203832824182029), (5428, 203824236336429), (5452, 203706565395309), (5459, 203764104705549), (5460, 203755516859949)]
  let rescueRows6:List (Nat×Nat):= rescueRows6_0 ++ rescueRows6_1 ++ rescueRows6_2 ++ rescueRows6_3 ++ rescueRows6_4
  (cert 2 6 0 0 0 1 4 rescueRows6) ∧ (∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 0 0 1 4 r s) rescueRows6=true∨(patMask 0 0 0 1 4 r s).testBit 0=false) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue7:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows7_0:List (Nat×Nat):= [(5132, 167633983945946), (5240, 218872227057067), (6020, 215573913238955), (6156, 167633983941851), (6264, 218872227057082), (7044, 215573913238970)]
  let rescueRows7:List (Nat×Nat):= rescueRows7_0
  (cert 0 6 0 0 3 3 1 rescueRows7) ∧ (∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 0 3 3 1 r s) rescueRows7=true∨(patMask 0 0 3 3 1 r s).testBit 2=false) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue8:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows8_0:List (Nat×Nat):= [(2060, 186398984491211), (2168, 222754460018132), (3972, 111332683208651), (4108, 186398984491196), (4216, 205162273973716), (6020, 111332683208636)]
  let rescueRows8:List (Nat×Nat):= rescueRows8_0
  (cert 0 6 0 0 3 4 1 rescueRows8) ∧ (∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 0 3 4 1 r s) rescueRows8=true∨(patMask 0 0 3 4 1 r s).testBit 2=false) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue9:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows9_0:List (Nat×Nat):= [(2716, 222480383218301), (2744, 222549101581181), (2772, 222480383218301), (2787, 222412247736701), (2844, 222476088251021), (2872, 222544806613901), (2900, 222476088251021), (2915, 222407952769421), (3228, 221380871590525), (3256, 221449589953405)]
  let rescueRows9_1:List (Nat×Nat):= [(3284, 221380871590525), (3299, 221312736108925), (3356, 221376576623245), (3384, 221445294986125), (3412, 221376576623245), (3427, 221308441141645), (4764, 204888197173885), (4792, 204956915536765), (4820, 204888197173885), (4835, 204820061692285)]
  let rescueRows9_2:List (Nat×Nat):= [(4892, 204883902206605), (4920, 204952620569485), (4948, 204883902206605), (4963, 204815766725005), (5276, 203788685546109), (5304, 203857403908989), (5332, 203788685546109), (5347, 203720550064509), (5404, 203784390578829), (5432, 203853108941709)]
  let rescueRows9_3:List (Nat×Nat):= [(5460, 203784390578829), (5475, 203716255097229)]
  let rescueRows9:List (Nat×Nat):= rescueRows9_0 ++ rescueRows9_1 ++ rescueRows9_2 ++ rescueRows9_3
  (cert 2 6 0 1 1 1 3 rescueRows9) ∧ (∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 1 1 1 3 r s) rescueRows9=true∨(patMask 0 1 1 1 3 r s).testBit 1=false) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue10:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows10_0:List (Nat×Nat):= [(2076, 221584448035796), (2296, 221553583577876), (3860, 218049742953236), (4124, 203992261991636), (4344, 203961397533716), (5908, 200457556909076)]
  let rescueRows10:List (Nat×Nat):= rescueRows10_0
  (cert 0 6 0 1 3 3 1 rescueRows10) ∧ (∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 1 3 3 1 r s) rescueRows10=true∨(patMask 0 1 3 3 1 r s).testBit 2=false) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue11:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows11_0:List (Nat×Nat):= [(28, 223928981508116), (504, 223928975283476), (7700, 148871267932436)]
  let rescueRows11:List (Nat×Nat):= rescueRows11_0
  (cert 0 6 0 1 4 4 0 rescueRows11) ∧ (∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 1 4 4 0 r s) rescueRows11=true∨(patMask 0 1 4 4 0 r s).testBit 2=false) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue12:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows12_0:List (Nat×Nat):= [(28, 223928981508116), (504, 182904596495681), (7700, 117190460226881)]
  let rescueRows12:List (Nat×Nat):= rescueRows12_0
  (cert 1 6 0 1 4 4 0 rescueRows12) ∧ (∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 1 4 4 0 r s) rescueRows12=true∨(patMask 0 1 4 4 0 r s).testBit 2=false) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue13:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows13_0:List (Nat×Nat):= [(28, 223928981458196), (504, 185837998006805), (7700, 111070200439577)]
  let rescueRows13:List (Nat×Nat):= rescueRows13_0
  (cert 2 6 0 1 4 4 0 rescueRows13) ∧ (∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 1 4 4 0 r s) rescueRows13=true∨(patMask 0 1 4 4 0 r s).testBit 2=false) := by
  constructor <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
theorem packed_rescue14:
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let rescueRows14_0:List (Nat×Nat):= [(28, 223928981458196), (504, 223926851560916), (7700, 148868074416596)]
  let rescueRows14:List (Nat×Nat):= rescueRows14_0
  (cert 3 6 0 1 4 4 0 rescueRows14) ∧ (∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 1 4 4 0 r s) rescueRows14=true∨(patMask 0 1 4 4 0 r s).testBit 2=false) := by
  constructor <;> decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem packed_four_actual :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  ∀ (m:Fin 4) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
    (S:Finset (Fin 23)) (hS:S.card=10) (hI:C.IsIndepSet (S : Set (Fin 23)))
    (hB:(((univ : Finset (Fin 23))\S).filter (branch C ((univ : Finset (Fin 23))\S))).card=4)
    (hMin:∀ W:Finset (Fin 23),W.card=10→C.IsIndepSet (W : Set (Fin 23))→
      4≤(((univ : Finset (Fin 23))\W).filter (branch C ((univ : Finset (Fin 23))\W))).card), targetGraph m ⊑ Cᶜ := by
  intro targetMask targetGraph branch
  let code (e:Fin 7):Nat:=![0,1,3,7,12,13,30] e
  let pairBit (i j:Fin 4):Nat:=if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5
  let core (e:Fin 7) (i j:Fin 4):Bool:=if i=j then false else (code e).testBit (pairBit i j)
  let need (e:Fin 7) (i:Fin 4):Nat:=![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1],![0,0,0,0]] e i
  let eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    a.val+b.val+c.val+d.val+2*q.val≤9 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val
  letI inst_eligible (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (eligible e a b c d q):=by unfold eligible;infer_instance
  let edge (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (i j:Fin 13):Bool :=
    if i=j then false else
    let u:=(min i j).val
    let v:=(max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else let s:=4+a.val+b.val+c.val+d.val
         decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (decode n) ∧
      ∀ i j:Fin 12,edge e a b c d q (decode n i) (decode n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (good m e a b c d q n):=by unfold good;infer_instance
  let rawPerm (p:Fin 24):Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]] p
  let auto (e:Fin 7) (p:Fin 24):Bool :=
    (List.finRange 4).all fun i=>(List.finRange 4).all fun j=>core e (rawPerm p i) (rawPerm p j)==core e i j
  let key (L:Fin 4→Nat):Nat:=1000*L 0+100*L 1+10*L 2+L 3
  let tag {k:Nat} (p:Fin k→Bool):Nat :=
    (BitVec.ofBoolListLE (List.ofFn p)).toNat
  let sorted (e:Fin 7) (a b c d:Fin 10):Prop :=
    match e.val with
    | 0=>a≤b ∧ b≤c ∧ c≤d
    | 1=>a≤b ∧ c≤d
    | 2=>b≤c
    | 3=>b≤c ∧ c≤d
    | 4=>a≤d ∧ b≤c ∧ (a<b ∨ a=b ∧ c≤d)
    | 5=>a<b ∨ a=b ∧ c≤d
    | _=>a≤b ∧ c≤d ∧ (a<c ∨ a=c ∧ b≤d)
  letI inst_sorted (e:Fin 7) (a b c d:Fin 10):Decidable (sorted e a b c d):=by
    unfold sorted
    split <;> infer_instance

  -- Prove the explicit gate by comparing a few automorphisms, not a large table.
  let alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Prop :=
    Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
      ∀ i j:Fin 11,edge e a b c d q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
  letI inst_alphaBad (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat):Decidable (alphaBad e a b c d q n):=by unfold alphaBad;infer_instance
  let exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Prop :=
    (m,e,a,b,c,d,q) ∈ [(2, 3, 0, 1, 1, 1, 3),(0, 3, 0, 1, 4, 4, 0),(0, 3, 0, 3, 3, 3, 0),(1, 3, 0, 3, 3, 3, 0),(2, 5, 0, 1, 1, 1, 3),(0, 5, 0, 4, 1, 4, 0),(2, 6, 0, 0, 0, 1, 4),(0, 6, 0, 0, 3, 3, 1),(0, 6, 0, 0, 3, 4, 1),(2, 6, 0, 1, 1, 1, 3),(0, 6, 0, 1, 3, 3, 1),(0, 6, 0, 1, 4, 4, 0),(1, 6, 0, 1, 4, 4, 0),(2, 6, 0, 1, 4, 4, 0),(3, 6, 0, 1, 4, 4, 0)]
  letI inst_exceptional (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5):Decidable (exceptional m e a b c d q):=by unfold exceptional;infer_instance
  let coreInd (e:Fin 7) (r:Fin 16):Prop :=
    ∀ i j:Fin 4, core e i j=true→¬(r.val.testBit i.val=true ∧ r.val.testBit j.val=true)
  letI inst_coreInd (e:Fin 7) (r:Fin 16):Decidable (coreInd e r):=by unfold coreInd;infer_instance
  let pat (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16) (i:Fin 13):Bool :=
    if i.val < 4 then r.val.testBit i.val
    else if i.val < 4+a.val then !(r.val.testBit 0)
    else if i.val < 4+a.val+b.val then !(r.val.testBit 1)
    else if i.val < 4+a.val+b.val+c.val then !(r.val.testBit 2)
    else if i.val < 4+a.val+b.val+c.val+d.val then !(r.val.testBit 3)
    else let t:=4+a.val+b.val+c.val+d.val
         if i.val < t+2*q.val then decide ((i.val-t)%2=(s.val.testBit ((i.val-t)/2)).toNat)
         else true
  let patMask (a b c d:Fin 10) (q:Fin 5) (r s:Fin 16):Nat:=tag (pat a b c d q r s)
  let edgeS (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask:Nat) (i j:Fin 14):Bool :=
    if i.val<13 then
      if j.val<13 then edge e a b c d q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
      else mask.testBit i.val
    else if j.val<13 then mask.testBit j.val else false
  let decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
  let goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Prop :=
    Function.Injective (decodeS n) ∧
      ∀ i j:Fin 12,edgeS e a b c d q mask (decodeS n i) (decodeS n j)=true→
        (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_goodS (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (mask n:Nat):Decidable (goodS m e a b c d q mask n):=by unfold goodS;infer_instance
  let subGate (u:Nat) (rows:List (Nat×Nat)):Bool :=
    rows.any (fun z=>(u &&& z.1)==u)
  let cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Prop :=
    rows.all (fun z=>decide (goodS m e a b c d q z.1 z.2))=true
  letI inst_cert (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (rows:List (Nat×Nat)):Decidable (cert m e a b c d q rows):=by unfold cert;infer_instance
  let armsOK (u:Nat):Prop :=
    ¬(u.testBit 1=true∧u.testBit 2=true) ∧
    ¬(u.testBit 1=true∧u.testBit 3=true) ∧
    ¬(u.testBit 2=true∧u.testBit 3=true)
  letI inst_armsOK (u:Nat):Decidable (armsOK u):=by unfold armsOK;infer_instance
  let rescueRows0_0:List (Nat×Nat):= [(2702, 222464145818141), (2716, 222537158034221), (2730, 222532864181021), (2744, 222519978435341), (2758, 222464145818141), (2772, 222451259027981), (2786, 222386835566861), (2801, 222657060874061), (2830, 222464397476381), (2844, 222537409692461)]
  let rescueRows0_1:List (Nat×Nat):= [(2858, 222533115839261), (2872, 222520230093581), (2886, 222464397476381), (2900, 222451510686221), (2914, 222387087225101), (2929, 222588341397581), (3214, 221364634190365), (3228, 221437646406445), (3242, 221433352553245), (3256, 221420466807565)]
  let rescueRows0_2:List (Nat×Nat):= [(3270, 221364634190365), (3284, 221351747400205), (3298, 221287323939085), (3313, 221557549246285), (3342, 221364885848605), (3356, 221437898064685), (3370, 221433604211485), (3384, 221420718465805), (3398, 221364885848605), (3412, 221351999058445)]
  let rescueRows0_3:List (Nat×Nat):= [(3426, 221287575597325), (3441, 221488829769805), (4750, 204871959773725), (4764, 204944971989805), (4778, 204940678136605), (4792, 204927792390925), (4806, 204871959773725), (4820, 204859072983565), (4834, 204794649522445), (4849, 205064874829645)]
  let rescueRows0_4:List (Nat×Nat):= [(4878, 204872211431965), (4892, 204945223648045), (4906, 204940929794845), (4920, 204928044049165), (4934, 204872211431965), (4948, 204859324641805), (4962, 204794901180685), (4977, 204996155353165), (5262, 203772448145949), (5276, 203845460362029)]
  let rescueRows0_5:List (Nat×Nat):= [(5290, 203841166508829), (5304, 203828280763149), (5318, 203772448145949), (5332, 203759561355789), (5346, 203695137894669), (5361, 203965363201869), (5390, 203772699804189), (5404, 203845712020269), (5418, 203841418167069), (5432, 203828532421389)]
  let rescueRows0_6:List (Nat×Nat):= [(5446, 203772699804189), (5460, 203759813014029), (5474, 203695389552909), (5489, 203896643725389)]
  let rescueRows0:List (Nat×Nat):= rescueRows0_0 ++ rescueRows0_1 ++ rescueRows0_2 ++ rescueRows0_3 ++ rescueRows0_4 ++ rescueRows0_5 ++ rescueRows0_6
  let rescueRows1_0:List (Nat×Nat):= [(14, 223928988878081), (28, 223928981458241), (490, 223928979477761), (504, 223928703591440), (7686, 148871272126721), (7700, 148870996243472)]
  let rescueRows1:List (Nat×Nat):= rescueRows1_0
  let rescueRows2_0:List (Nat×Nat):= [(14, 223930308957296), (124, 12823839592781), (906, 154732196011376), (7174, 203991179074976)]
  let rescueRows2:List (Nat×Nat):= rescueRows2_0
  let rescueRows3_0:List (Nat×Nat):= [(14, 181736371151111), (124, 182904597315911), (906, 199332811297031), (7174, 146542613483786)]
  let rescueRows3:List (Nat×Nat):= rescueRows3_0
  let rescueRows4_0:List (Nat×Nat):= [(2716, 222673757017901), (2730, 222403381100861), (2744, 222652481693501), (2773, 222459850920461), (2786, 222391131513101), (2844, 222605037541421), (2858, 222403380117821), (2872, 222583762217021), (2901, 222460102578701), (2914, 222391383171341)]
  let rescueRows4_1:List (Nat×Nat):= [(3228, 221574245390125), (3242, 221303869473085), (3256, 221552970065725), (3285, 221360339292685), (3298, 221291619885325), (3356, 221505525913645), (3370, 221303868490045), (3384, 221484250589245), (3413, 221360590950925), (3426, 221291871543565)]
  let rescueRows4_2:List (Nat×Nat):= [(4764, 205081570973485), (4778, 204811195056445), (4792, 205060295649085), (4821, 204867664876045), (4834, 204798945468685), (4892, 205012851497005), (4906, 204811194073405), (4920, 204991576172605), (4949, 204867916534285), (4962, 204799197126925)]
  let rescueRows4_3:List (Nat×Nat):= [(5276, 203982059345709), (5290, 203711683428669), (5304, 203960784021309), (5333, 203768153248269), (5346, 203699433840909), (5404, 203913339869229), (5418, 203711682445629), (5432, 203892064544829), (5461, 203768404906509), (5474, 203699685499149)]
  let rescueRows4:List (Nat×Nat):= rescueRows4_0 ++ rescueRows4_1 ++ rescueRows4_2 ++ rescueRows4_3
  let rescueRows5_0:List (Nat×Nat):= [(252, 223926824539266), (266, 223928695181352), (504, 223928690005032), (7938, 130103348181288)]
  let rescueRows5:List (Nat×Nat):= rescueRows5_0
  let rescueRows6_0:List (Nat×Nat):= [(2732, 222402559017821), (2739, 222524270195981), (2740, 222515682350381), (2764, 222398264050541), (2771, 222455550719501), (2772, 222446962873901), (2860, 222402558034781), (2867, 222524521854221), (2868, 222515934008621), (2892, 222398263067501)]
  let rescueRows6_1:List (Nat×Nat):= [(2899, 222455802377741), (2900, 222447214532141), (3244, 221303047390045), (3251, 221424758568205), (3252, 221416170722605), (3276, 221298752422765), (3283, 221356039091725), (3284, 221347451246125), (3372, 221303046407005), (3379, 221425010226445)]
  let rescueRows6_2:List (Nat×Nat):= [(3380, 221416422380845), (3404, 221298751439725), (3411, 221356290749965), (3412, 221347702904365), (4780, 204810372973405), (4787, 204932084151565), (4788, 204923496305965), (4812, 204806078006125), (4819, 204863364675085), (4820, 204854776829485)]
  let rescueRows6_3:List (Nat×Nat):= [(4908, 204810371990365), (4915, 204932335809805), (4916, 204923747964205), (4940, 204806077023085), (4947, 204863616333325), (4948, 204855028487725), (5292, 203710861345629), (5299, 203832572523789), (5300, 203823984678189), (5324, 203706566378349)]
  let rescueRows6_4:List (Nat×Nat):= [(5331, 203763853047309), (5332, 203755265201709), (5420, 203710860362589), (5427, 203832824182029), (5428, 203824236336429), (5452, 203706565395309), (5459, 203764104705549), (5460, 203755516859949)]
  let rescueRows6:List (Nat×Nat):= rescueRows6_0 ++ rescueRows6_1 ++ rescueRows6_2 ++ rescueRows6_3 ++ rescueRows6_4
  let rescueRows7_0:List (Nat×Nat):= [(5132, 167633983945946), (5240, 218872227057067), (6020, 215573913238955), (6156, 167633983941851), (6264, 218872227057082), (7044, 215573913238970)]
  let rescueRows7:List (Nat×Nat):= rescueRows7_0
  let rescueRows8_0:List (Nat×Nat):= [(2060, 186398984491211), (2168, 222754460018132), (3972, 111332683208651), (4108, 186398984491196), (4216, 205162273973716), (6020, 111332683208636)]
  let rescueRows8:List (Nat×Nat):= rescueRows8_0
  let rescueRows9_0:List (Nat×Nat):= [(2716, 222480383218301), (2744, 222549101581181), (2772, 222480383218301), (2787, 222412247736701), (2844, 222476088251021), (2872, 222544806613901), (2900, 222476088251021), (2915, 222407952769421), (3228, 221380871590525), (3256, 221449589953405)]
  let rescueRows9_1:List (Nat×Nat):= [(3284, 221380871590525), (3299, 221312736108925), (3356, 221376576623245), (3384, 221445294986125), (3412, 221376576623245), (3427, 221308441141645), (4764, 204888197173885), (4792, 204956915536765), (4820, 204888197173885), (4835, 204820061692285)]
  let rescueRows9_2:List (Nat×Nat):= [(4892, 204883902206605), (4920, 204952620569485), (4948, 204883902206605), (4963, 204815766725005), (5276, 203788685546109), (5304, 203857403908989), (5332, 203788685546109), (5347, 203720550064509), (5404, 203784390578829), (5432, 203853108941709)]
  let rescueRows9_3:List (Nat×Nat):= [(5460, 203784390578829), (5475, 203716255097229)]
  let rescueRows9:List (Nat×Nat):= rescueRows9_0 ++ rescueRows9_1 ++ rescueRows9_2 ++ rescueRows9_3
  let rescueRows10_0:List (Nat×Nat):= [(2076, 221584448035796), (2296, 221553583577876), (3860, 218049742953236), (4124, 203992261991636), (4344, 203961397533716), (5908, 200457556909076)]
  let rescueRows10:List (Nat×Nat):= rescueRows10_0
  let rescueRows11_0:List (Nat×Nat):= [(28, 223928981508116), (504, 223928975283476), (7700, 148871267932436)]
  let rescueRows11:List (Nat×Nat):= rescueRows11_0
  let rescueRows12_0:List (Nat×Nat):= [(28, 223928981508116), (504, 182904596495681), (7700, 117190460226881)]
  let rescueRows12:List (Nat×Nat):= rescueRows12_0
  let rescueRows13_0:List (Nat×Nat):= [(28, 223928981458196), (504, 185837998006805), (7700, 111070200439577)]
  let rescueRows13:List (Nat×Nat):= rescueRows13_0
  let rescueRows14_0:List (Nat×Nat):= [(28, 223928981458196), (504, 223926851560916), (7700, 148868074416596)]
  let rescueRows14:List (Nat×Nat):= rescueRows14_0
  have lift_good : ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat)
      (h:good m e a b c d q n) (C:SimpleGraph (Fin 23)) (x:Fin 13 ↪ Fin 23)
      (he:∀ i j,C.Adj (x i) (x j)→edge e a b c d q i j=true), targetGraph m ⊑ Cᶜ := @packed_lift_good
  have choose_four_ordered : ∀ (C:SimpleGraph (Fin 23)) (T:Finset (Fin 23)) (ht:C.CliqueFree 3)
      (hB:(T.filter (branch C T)).card=4), ∃ (x:Fin 4 ↪ Fin 23) (e:Fin 7),
        (∀ i,x i∈T ∧ branch C T (x i)) ∧
        (∀ w∈T,(∀ i,w≠x i)→¬branch C T w) ∧
        (∀ i j,core e i j=true↔C.Adj (x i) (x j)) ∧
        (let L:=fun i:Fin 4=>((T\univ.image x).filter (C.Adj (x i))).card
         ∀ q:Fin 24,auto e q=true→key L≤key (L ∘ rawPerm q)) := @packed_choose_four_ordered
  have indexed : ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
      (x : Fin 4 ↪ Fin 23) (hx : ∀ i, x i∈T ∧ branch C T (x i))
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
      (e : Fin 7) (hc : ∀ i j : Fin 4, core e i j=true ↔ C.Adj (x i) (x j))
      (hOrd:let L:=fun i:Fin 4=>((T\univ.image x).filter (C.Adj (x i))).card
         ∀ q:Fin 24,auto e q=true→key L≤key (L ∘ rawPerm q)), ∃ (a b c d:Fin 10) (q:Fin 5), eligible e a b c d q ∧ sorted e a b c d ∧
        ∃ g:Fin 13 ↪ Fin 23,univ.image g=T ∧
          ∀ i j,edge e a b c d q i j=true↔C.Adj (g i) (g j) := @packed_indexed
  have direct_rescue : ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (hel:eligible e a b c d q)
      (rows:List (Nat×Nat)) (hcert:cert m e a b c d q rows) (v:Fin 13)
      (hcover:∀ r s:Fin 16,coreInd e r→subGate (patMask a b c d q r s) rows=true∨(patMask a b c d q r s).testBit v.val=false)
      (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
      (S:Finset (Fin 23)) (hS:S.card=10) (hI:C.IsIndepSet (S : Set (Fin 23)))
      (g:Fin 13 ↪ Fin 23) (hg:∀ i,g i∉S) (he:∀ i j,edge e a b c d q i j=true↔C.Adj (g i) (g j)), targetGraph m ⊑ Cᶜ := @packed_direct_rescue
  have rescueCert0 : cert 2 3 0 1 1 1 3 rescueRows0 := packed_rescue0.1
  have rescueCover0 : ∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 1 1 1 3 r s) rescueRows0=true∨(patMask 0 1 1 1 3 r s).testBit 0=false := packed_rescue0.2
  have rescueCert1 : cert 0 3 0 1 4 4 0 rescueRows1 := packed_rescue1.1
  have rescueCover1 : ∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 1 4 4 0 r s) rescueRows1=true∨(patMask 0 1 4 4 0 r s).testBit 2=false := packed_rescue1.2
  have rescueCert2 : cert 0 3 0 3 3 3 0 rescueRows2 := packed_rescue2.1
  have rescueCover2 : ∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 3 3 3 0 r s) rescueRows2=true∨armsOK (patMask 0 3 3 3 0 r s) := packed_rescue2.2
  have rescueCert3 : cert 1 3 0 3 3 3 0 rescueRows3 := packed_rescue3.1
  have rescueCover3 : ∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 3 3 3 0 r s) rescueRows3=true∨armsOK (patMask 0 3 3 3 0 r s) := packed_rescue3.2
  have rescueCert4 : cert 2 5 0 1 1 1 3 rescueRows4 := packed_rescue4.1
  have rescueCover4 : ∀ r s:Fin 16,coreInd 5 r→subGate (patMask 0 1 1 1 3 r s) rescueRows4=true∨(patMask 0 1 1 1 3 r s).testBit 1=false := packed_rescue4.2
  have rescueCert5 : cert 0 5 0 4 1 4 0 rescueRows5 := packed_rescue5.1
  have rescueCover5 : ∀ r s:Fin 16,coreInd 5 r→subGate (patMask 0 4 1 4 0 r s) rescueRows5=true∨(patMask 0 4 1 4 0 r s).testBit 1=false := packed_rescue5.2
  have rescueCert6 : cert 2 6 0 0 0 1 4 rescueRows6 := packed_rescue6.1
  have rescueCover6 : ∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 0 0 1 4 r s) rescueRows6=true∨(patMask 0 0 0 1 4 r s).testBit 0=false := packed_rescue6.2
  have rescueCert7 : cert 0 6 0 0 3 3 1 rescueRows7 := packed_rescue7.1
  have rescueCover7 : ∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 0 3 3 1 r s) rescueRows7=true∨(patMask 0 0 3 3 1 r s).testBit 2=false := packed_rescue7.2
  have rescueCert8 : cert 0 6 0 0 3 4 1 rescueRows8 := packed_rescue8.1
  have rescueCover8 : ∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 0 3 4 1 r s) rescueRows8=true∨(patMask 0 0 3 4 1 r s).testBit 2=false := packed_rescue8.2
  have rescueCert9 : cert 2 6 0 1 1 1 3 rescueRows9 := packed_rescue9.1
  have rescueCover9 : ∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 1 1 1 3 r s) rescueRows9=true∨(patMask 0 1 1 1 3 r s).testBit 1=false := packed_rescue9.2
  have rescueCert10 : cert 0 6 0 1 3 3 1 rescueRows10 := packed_rescue10.1
  have rescueCover10 : ∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 1 3 3 1 r s) rescueRows10=true∨(patMask 0 1 3 3 1 r s).testBit 2=false := packed_rescue10.2
  have rescueCert11 : cert 0 6 0 1 4 4 0 rescueRows11 := packed_rescue11.1
  have rescueCover11 : ∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 1 4 4 0 r s) rescueRows11=true∨(patMask 0 1 4 4 0 r s).testBit 2=false := packed_rescue11.2
  have rescueCert12 : cert 1 6 0 1 4 4 0 rescueRows12 := packed_rescue12.1
  have rescueCover12 : ∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 1 4 4 0 r s) rescueRows12=true∨(patMask 0 1 4 4 0 r s).testBit 2=false := packed_rescue12.2
  have rescueCert13 : cert 2 6 0 1 4 4 0 rescueRows13 := packed_rescue13.1
  have rescueCover13 : ∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 1 4 4 0 r s) rescueRows13=true∨(patMask 0 1 4 4 0 r s).testBit 2=false := packed_rescue13.2
  have rescueCert14 : cert 3 6 0 1 4 4 0 rescueRows14 := packed_rescue14.1
  have rescueCover14 : ∀ r s:Fin 16,coreInd 6 r→subGate (patMask 0 1 4 4 0 r s) rescueRows14=true∨(patMask 0 1 4 4 0 r s).testBit 2=false := packed_rescue14.2
  have star_swap : ∀ (m:Fin 4) (rows:List (Nat×Nat)) (hcert:cert m 3 0 3 3 3 0 rows)
      (hcover:∀ r s:Fin 16,coreInd 3 r→subGate (patMask 0 3 3 3 0 r s) rows=true∨armsOK (patMask 0 3 3 3 0 r s))
      (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (S:Finset (Fin 23)) (hI:C.IsIndepSet (S : Set (Fin 23)))
      (g:Fin 13 ↪ Fin 23) (hg:univ.image g=univ\S)
      (he:∀ i j,edge 3 0 3 3 3 0 i j=true↔C.Adj (g i) (g j))
      (hMin:∀ W:Finset (Fin 23),W.card=10→C.IsIndepSet (W : Set (Fin 23))→
        4≤(((univ : Finset (Fin 23))\W).filter (branch C ((univ : Finset (Fin 23))\W))).card), targetGraph m ⊑ Cᶜ := @packed_star_swap
  have no_alphaBad : ∀ (C:SimpleGraph (Fin 23))
      (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
      (g:Fin 13 ↪ Fin 23) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (n:Nat)
      (he:∀ i j,C.Adj (g i) (g j)→edge e a b c d q i j=true)
      (hn:alphaBad e a b c d q n), False := @packed_no_alphaBad
  have table_cover : ∀ (m:Fin 4) (e:Fin 7) (a b c d:Fin 10) (q:Fin 5) (h:eligible e a b c d q) (hs:sorted e a b c d), (∃ n,alphaBad e a b c d q n) ∨ (∃ n,good m e a b c d q n) ∨ exceptional m e a b c d q := packed_table_cover
  have four_actual (m:Fin 4) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
      (S:Finset (Fin 23)) (hS:S.card=10) (hI:C.IsIndepSet (S : Set (Fin 23)))
      (hB:(((univ : Finset (Fin 23))\S).filter (branch C ((univ : Finset (Fin 23))\S))).card=4)
      (hMin:∀ W:Finset (Fin 23),W.card=10→C.IsIndepSet (W : Set (Fin 23))→
        4≤(((univ : Finset (Fin 23))\W).filter (branch C ((univ : Finset (Fin 23))\W))).card):
      targetGraph m ⊑ Cᶜ := by
    classical
    let T:=(univ : Finset (Fin 23))\S
    have hT:T.card=13:=by simp [T,card_sdiff_of_subset (subset_univ _),hS]
    obtain ⟨x,e,hx,hn,hc,hOrd⟩:=choose_four_ordered C T ht hB
    obtain ⟨a,b,c,d,q,hel,hs,g,hg,he⟩:=indexed C T hT x hx hn e hc hOrd
    rcases table_cover m e a b c d q hel hs with ⟨n,hn⟩|⟨n,hn⟩|hh
    · exact (no_alphaBad C ha g e a b c d q n (fun i j=>(he i j).mpr) hn).elim
    · exact lift_good m e a b c d q n hn C g (fun i j=>(he i j).mpr)
    · have hmem (i:Fin 13):g i∉S:=by
        have h:g i∈T:=hg ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
        exact (mem_sdiff.mp h).2
      simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
      rcases hh with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · exact direct_rescue 2 3 0 1 1 1 3 hel rescueRows0 rescueCert0 0 rescueCover0 C ht ha S hS hI g hmem he
      · exact direct_rescue 0 3 0 1 4 4 0 hel rescueRows1 rescueCert1 2 rescueCover1 C ht ha S hS hI g hmem he
      · exact star_swap 0 rescueRows2 rescueCert2 rescueCover2 C ht S hI g hg he hMin
      · exact star_swap 1 rescueRows3 rescueCert3 rescueCover3 C ht S hI g hg he hMin
      · exact direct_rescue 2 5 0 1 1 1 3 hel rescueRows4 rescueCert4 1 rescueCover4 C ht ha S hS hI g hmem he
      · exact direct_rescue 0 5 0 4 1 4 0 hel rescueRows5 rescueCert5 1 rescueCover5 C ht ha S hS hI g hmem he
      · exact direct_rescue 2 6 0 0 0 1 4 hel rescueRows6 rescueCert6 0 rescueCover6 C ht ha S hS hI g hmem he
      · exact direct_rescue 0 6 0 0 3 3 1 hel rescueRows7 rescueCert7 2 rescueCover7 C ht ha S hS hI g hmem he
      · exact direct_rescue 0 6 0 0 3 4 1 hel rescueRows8 rescueCert8 2 rescueCover8 C ht ha S hS hI g hmem he
      · exact direct_rescue 2 6 0 1 1 1 3 hel rescueRows9 rescueCert9 1 rescueCover9 C ht ha S hS hI g hmem he
      · exact direct_rescue 0 6 0 1 3 3 1 hel rescueRows10 rescueCert10 2 rescueCover10 C ht ha S hS hI g hmem he
      · exact direct_rescue 0 6 0 1 4 4 0 hel rescueRows11 rescueCert11 2 rescueCover11 C ht ha S hS hI g hmem he
      · exact direct_rescue 1 6 0 1 4 4 0 hel rescueRows12 rescueCert12 2 rescueCover12 C ht ha S hS hI g hmem he
      · exact direct_rescue 2 6 0 1 4 4 0 hel rescueRows13 rescueCert13 2 rescueCover13 C ht ha S hS hI g hmem he
      · exact direct_rescue 3 6 0 1 4 4 0 hel rescueRows14 rescueCert14 2 rescueCover14 C ht ha S hS hI g hmem he
  exact four_actual
/-- Minimum exterior branch count exactly five. -/
def H1 : Prop :=
  ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤10) →
    (∃ (S : Finset (Fin 23)), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      ∀ x y : Fin 23, x∉S → y∉S → x≠y →
        ¬ (((S.filter (C.Adj x)).card≤3 ∧ (S.filter (C.Adj y)).card≤4) ∨
          ((S.filter (C.Adj y)).card≤3 ∧ (S.filter (C.Adj x)).card≤4) ∨
          (¬C.Adj x y ∧
           ((min (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card =
              (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card ∧
             max (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card≤5) ∨
            ((S.filter (C.Adj x)).card=4 ∧ (S.filter (C.Adj y)).card=4 ∧
              3≤(S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card))))) →
    (∀ S : Finset (Fin 23), S.card=10 → C.IsIndepSet (S : Set (Fin 23)) →
      let T := (univ : Finset (Fin 23)) \ S
      5≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)) →
    (∃ S : Finset (Fin 23), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      (let T := (univ : Finset (Fin 23)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=5)) →
    (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

/-- Every independent ten-set leaves at least six exterior branches. -/
def H2 : Prop :=
  ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤10) →
    (∃ (S : Finset (Fin 23)), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      ∀ x y : Fin 23, x∉S → y∉S → x≠y →
        ¬ (((S.filter (C.Adj x)).card≤3 ∧ (S.filter (C.Adj y)).card≤4) ∨
          ((S.filter (C.Adj y)).card≤3 ∧ (S.filter (C.Adj x)).card≤4) ∨
          (¬C.Adj x y ∧
           ((min (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card =
              (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card ∧
             max (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card≤5) ∨
            ((S.filter (C.Adj x)).card=4 ∧ (S.filter (C.Adj y)).card=4 ∧
              3≤(S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card))))) →
    (∀ S : Finset (Fin 23), S.card=10 → C.IsIndepSet (S : Set (Fin 23)) →
      let T := (univ : Finset (Fin 23)) \ S
      6≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)) →
    (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1.H2 := by
  classical
  intro h1 h2 m C ht ha hgate hmin
  by_cases hfour : ∃ S : Finset (Fin 23), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      (let T := (univ : Finset (Fin 23)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=4)
  · obtain ⟨S,hS,hI,hB⟩:=hfour
    let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
        ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
    let T:=(univ : Finset (Fin 23))\S
    have hEq (U:Finset (Fin 23)):U.filter (branch C U)=U.filter (fun a=>2≤(U.filter (C.Adj a)).card):=by
      rw [←OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1.branch_count_eq C U]
    have hB':(T.filter (branch C T)).card=4:=by
      rw [hEq]
      exact hB
    apply packed_four_actual m C ht ha S hS hI hB'
    intro W hW hWi
    let U:=(univ : Finset (Fin 23))\W
    have h:=hmin W hW hWi
    change 4≤(U.filter (branch C U)).card
    rw [hEq]
    exact h
  have h5 (S : Finset (Fin 23)) (hS:S.card=10) (hI:C.IsIndepSet (S : Set (Fin 23))) :
      let T := (univ : Finset (Fin 23))\S
      5≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card) := by
    have hh:=hmin S hS hI
    dsimp at hh ⊢
    by_contra h
    exact hfour ⟨S,hS,hI,by dsimp;omega⟩
  by_cases hfive : ∃ S : Finset (Fin 23), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      (let T := (univ : Finset (Fin 23))\S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=5)
  · exact h1 m C ht ha hgate h5 hfive
  · apply h2 m C ht ha hgate
    intro S hS hI
    have hh:=h5 S hS hI
    dsimp at hh ⊢
    by_contra h
    exact hfive ⟨S,hS,hI,by dsimp;omega⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1
