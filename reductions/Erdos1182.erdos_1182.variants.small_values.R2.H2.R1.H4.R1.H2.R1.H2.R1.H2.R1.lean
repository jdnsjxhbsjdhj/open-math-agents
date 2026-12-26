import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! For six branch vertices, the nonbranch components are leaves,
matching edges and isolates. Padding the last matching to maximum size
closes seven explicit sparse core types, including all four three-edge
triangle-free types. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_partition :
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
    (x : Fin 6 ↪ Fin 23)
    (hx : ∀ i, x i∈T)
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w), let B := univ.image x
    let U := T\B
    let L := fun i : Fin 6 => U.filter (C.Adj (x i))
    let R := U\(L 0∪L 1∪L 2∪L 3∪L 4∪L 5)
    (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
    (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4∪L 5, ∀ v∈U, ¬C.Adj w v) ∧
    (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
    (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
  intro branch
  have partition (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
      (x : Fin 6 ↪ Fin 23)
      (hx : ∀ i, x i∈T)
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w) :
      let B := univ.image x
      let U := T\B
      let L := fun i : Fin 6 => U.filter (C.Adj (x i))
      let R := U\(L 0∪L 1∪L 2∪L 3∪L 4∪L 5)
      (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4∪L 5, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
      (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
    classical
    dsimp
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 6 => U.filter (C.Adj (x i))
    let R := U\(L 0∪L 1∪L 2∪L 3∪L 4∪L 5)
    have hU (w : Fin 23) (hw : w∈U) : w∈T ∧ ∀ i, w≠x i := by
      refine ⟨(mem_sdiff.mp hw).1,?_⟩
      intro i h
      exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
    have hL (i : Fin 6) (w : Fin 23) (hw : w∈L i) :
        w∈U ∧ C.Adj (x i) w := mem_filter.mp hw
    change (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4∪L 5, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro w hwi hwj
      have hw := hU w (hL i w hwi).1
      exact (x.injective.ne hij) (OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1.packed_no_branch C T w (x i) (x j) (hn w hw.1 hw.2)
        (hx i) (hx j) (hL i w hwi).2.symm (hL j w hwj).2.symm)
    · intro w hw v hv hadj
      have hex : ∃ i : Fin 6, w∈L i := by
        rcases mem_union.mp hw with h|h
        · rcases mem_union.mp h with h|h
          · rcases mem_union.mp h with h|h
            · rcases mem_union.mp h with h|h
              · rcases mem_union.mp h with h|h
                · exact ⟨0,h⟩
                · exact ⟨1,h⟩
              · exact ⟨2,h⟩
            · exact ⟨3,h⟩
          · exact ⟨4,h⟩
        · exact ⟨5,h⟩
      obtain ⟨i,hi⟩:=hex
      have hh := hU w (hL i w hi).1
      exact (hU v hv).2 i (OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1.packed_no_branch C T w v (x i) (hn w hh.1 hh.2)
        (hU v hv).1 (hx i) hadj (hL i w hi).2.symm)
    · intro w hw i hadj
      have hh : w∈L i := mem_filter.mpr ⟨(mem_sdiff.mp hw).1,hadj⟩
      apply (mem_sdiff.mp hw).2
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hh)))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hh)))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hh))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hh)))
      · exact mem_union_left _ (mem_union_right _ (hh))
      · exact mem_union_right _ (hh)
    · intro w y z hw hy hz hwy hwz
      have hh := hU w (mem_sdiff.mp hw).1
      exact OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1.packed_no_branch C T w y z (hn w hh.1 hh.2)
        (hU y (mem_sdiff.mp hy).1).1 (hU z (mem_sdiff.mp hz).1).1 hwy hwz
  exact @partition

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_indexed :
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
    (x : Fin 6 ↪ Fin 23) (hx : ∀ i, x i∈T ∧ branch C T (x i))
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
    (e : Fin 7) (hc : ∀ i j : Fin 6, core e i j=true ↔ C.Adj (x i) (x j)), let B := univ.image x
    let U := T\B
    let L := fun i : Fin 6 => U.filter (C.Adj (x i))
    ∃ a b c d f q : Fin 8, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧ q.val=(L 5).card ∧
        ∃ qM:Fin 4, eligible e a b c d f q qM ∧ qM.val=(7-a.val-b.val-c.val-d.val-f.val-q.val)/2 ∧
        ∃ g : Fin 13 ↪ Fin 23, ∀ i j, C.Adj (g i) (g j) → edge e a b c d f q qM i j=true := by
  intro branch pairBit code core need eligible edge
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  have partition : ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
      (x : Fin 6 ↪ Fin 23)
      (hx : ∀ i, x i∈T)
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w), let B := univ.image x
      let U := T\B
      let L := fun i : Fin 6 => U.filter (C.Adj (x i))
      let R := U\(L 0∪L 1∪L 2∪L 3∪L 4∪L 5)
      (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4∪L 5, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
      (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := @packed_partition
  have indexed (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
      (x : Fin 6 ↪ Fin 23) (hx : ∀ i, x i∈T ∧ branch C T (x i))
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
      (e : Fin 7) (hc : ∀ i j : Fin 6, core e i j=true ↔ C.Adj (x i) (x j)) :
      let B := univ.image x
      let U := T\B
      let L := fun i : Fin 6 => U.filter (C.Adj (x i))
      ∃ a b c d f q : Fin 8, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧ q.val=(L 5).card ∧
          ∃ qM:Fin 4, eligible e a b c d f q qM ∧ qM.val=(7-a.val-b.val-c.val-d.val-f.val-q.val)/2 ∧
          ∃ g : Fin 13 ↪ Fin 23, ∀ i j, C.Adj (g i) (g j) → edge e a b c d f q qM i j=true := by
    classical
    dsimp
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 6 => U.filter (C.Adj (x i))
    let V := L 0∪L 1∪L 2∪L 3∪L 4∪L 5
    let R := U\V
    obtain ⟨hdis,hleaf,hres,hm⟩ := partition C T x (fun i=>(hx i).1) hn
    change (∀ i j, i≠j → Disjoint (L i) (L j)) at hdis
    change (∀ w∈V,∀ v∈U, ¬ C.Adj w v) at hleaf
    change (∀ w∈R, ∀ i, ¬ C.Adj (x i) w) at hres
    change (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) at hm
    have hB : B.card=6 := by simp [B,card_image_of_injective _ x.injective]
    have hBT : B⊆T := by
      intro u hu
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      exact (hx i).1
    have hU : U.card=7 := by rw [card_sdiff_of_subset hBT,hB,hT]
    have hLU (i : Fin 6) : L i⊆U := filter_subset _ _
    have hVU : V⊆U := union_subset (union_subset (union_subset (union_subset (union_subset (hLU 0) (hLU 1)) (hLU 2)) (hLU 3)) (hLU 4)) (hLU 5)
    have hV : V.card=(L 0).card+(L 1).card+(L 2).card+(L 3).card+(L 4).card+(L 5).card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 5 (by decide),hdis 1 5 (by decide)⟩,hdis 2 5 (by decide)⟩,hdis 3 5 (by decide)⟩,hdis 4 5 (by decide)⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 4 (by decide),hdis 1 4 (by decide)⟩,hdis 2 4 (by decide)⟩,hdis 3 4 (by decide)⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 3 (by decide),hdis 1 3 (by decide)⟩,hdis 2 3 (by decide)⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis 0 2 (by decide),hdis 1 2 (by decide)⟩),
        card_union_of_disjoint (hdis 0 1 (by decide))]
    have hR : R.card=7-V.card := by rw [card_sdiff_of_subset hVU,hU]
    have hsum : (L 0).card+(L 1).card+(L 2).card+(L 3).card+(L 4).card+(L 5).card ≤ 7 := by
      have h:=card_le_card hVU
      omega
    let a : Fin 8 := ⟨(L 0).card,by omega⟩
    let b : Fin 8 := ⟨(L 1).card,by omega⟩
    let c : Fin 8 := ⟨(L 2).card,by omega⟩
    let d : Fin 8 := ⟨(L 3).card,by omega⟩
    let f : Fin 8 := ⟨(L 4).card,by omega⟩
    let q : Fin 8 := ⟨(L 5).card,by omega⟩
    have hdeg (i : Fin 6) :
        2 ≤ (L i).card+((univ : Finset (Fin 6)).filter (fun j=>core e i j=true)).card := by
      let D := (univ : Finset (Fin 6)).filter (fun j=>core e i j=true)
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
    have hcard : ∀ (e : Fin 7) (i : Fin 6) (n : Fin 8),
        2≤n.val+((univ : Finset (Fin 6)).filter (fun j=>core e i j=true)).card →
        need e i≤n.val := by decide
    obtain ⟨r,Q,hrn,hr,hQ,hord⟩:=OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1.packed_exact_pair_order C R hm
    have hrl:r.length=R.card:=by rw [←List.toFinset_card_of_nodup hrn,hr]
    let qM:Fin 4:=⟨(7-a.val-b.val-c.val-d.val-f.val-q.val)/2,by omega⟩
    have hqQ:Q≤qM.val:=by
      change Q≤(7-a.val-b.val-c.val-d.val-f.val-q.val)/2
      dsimp [a,b,c,d,f,q]
      omega
    have hel:eligible e a b c d f q qM := by
      refine ⟨?_,hcard e 0 a (hdeg 0),hcard e 1 b (hdeg 1),hcard e 2 c (hdeg 2),hcard e 3 d (hdeg 3),hcard e 4 f (hdeg 4),hcard e 5 q (hdeg 5)⟩
      change a.val+b.val+c.val+d.val+f.val+q.val+2*((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)≤7
      dsimp [a,b,c,d,f,q]
      omega
    have hrmem (u : Fin 23) : u∈r ↔ u∈R := by rw [←hr,List.mem_toFinset]
    have hbmem (u : Fin 23) : u∈B ↔ ∃ i : Fin 6, x i=u := by simp [B]
    have hUB (u : Fin 23) (hu : u∈U) : u∉B := (mem_sdiff.mp hu).2
    have hLR (i : Fin 6) (u : Fin 23) (hu : u∈L i) : u∉R := by
      intro h
      apply (mem_sdiff.mp h).2
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hu)))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hu)))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hu))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hu)))
      · exact mem_union_left _ (mem_union_right _ (hu))
      · exact mem_union_right _ (hu)
    let p := [x 0,x 1,x 2,x 3,x 4,x 5]
    let p0 := p++(L 0).toList
    let p1 := p0++(L 1).toList
    let p2 := p1++(L 2).toList
    let p3 := p2++(L 3).toList
    let p4 := p3++(L 4).toList
    let p5 := p4++(L 5).toList
    let l := p5++r
    have hp : p.length=6 := rfl
    have hp0 : p0.length=6+a.val := by simp [p0,hp,a]
    have hp1 : p1.length=6+a.val+b.val := by simp [p1,hp0,b]
    have hp2 : p2.length=6+a.val+b.val+c.val := by simp [p2,hp1,c]
    have hp3 : p3.length=6+a.val+b.val+c.val+d.val := by simp [p3,hp2,d]
    have hp4 : p4.length=6+a.val+b.val+c.val+d.val+f.val := by simp [p4,hp3,f]
    have hp5 : p5.length=6+a.val+b.val+c.val+d.val+f.val+q.val := by simp [p5,hp4,q]
    have hl : l.length=13 := by
      simp only [l,List.length_append,hp5,hrl,hR,hV,a,b,c,d,f,q]
      omega
    have hpn : p.Nodup := by
      simp [p,x.injective.ne (show (0:Fin 6)≠1 by decide),
        x.injective.ne (show (0:Fin 6)≠2 by decide),x.injective.ne (show (1:Fin 6)≠2 by decide),x.injective.ne (show (0:Fin 6)≠3 by decide),x.injective.ne (show (1:Fin 6)≠3 by decide),x.injective.ne (show (2:Fin 6)≠3 by decide),x.injective.ne (show (0:Fin 6)≠4 by decide),x.injective.ne (show (1:Fin 6)≠4 by decide),x.injective.ne (show (2:Fin 6)≠4 by decide),x.injective.ne (show (3:Fin 6)≠4 by decide),x.injective.ne (show (0:Fin 6)≠5 by decide),x.injective.ne (show (1:Fin 6)≠5 by decide),x.injective.ne (show (2:Fin 6)≠5 by decide),x.injective.ne (show (3:Fin 6)≠5 by decide),x.injective.ne (show (4:Fin 6)≠5 by decide)]
    have hpmem (u : Fin 23) (hu : u∈p) : u∈B := by
      simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    have pL (i : Fin 6) (u : Fin 23) (hu : u∈p) (v : Fin 23) (hv : v∈(L i).toList) : u≠v := by
      intro h
      exact hUB v (hLU i (mem_toList.mp hv)) (h ▸ hpmem u hu)
    have LL (i j : Fin 6) (hne : i≠j) (u : Fin 23) (hu : u∈(L i).toList)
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
    have hp4n : p4.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp3n,(L 4).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · rcases List.mem_append.mp h with h|h
            · exact pL 4 u h v hv
            · exact LL 0 4 (by decide) u h v hv
          · exact LL 1 4 (by decide) u h v hv
        · exact LL 2 4 (by decide) u h v hv
      · exact LL 3 4 (by decide) u h v hv
    have hp5n : p5.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp4n,(L 5).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · rcases List.mem_append.mp h with h|h
            · rcases List.mem_append.mp h with h|h
              · exact pL 5 u h v hv
              · exact LL 0 5 (by decide) u h v hv
            · exact LL 1 5 (by decide) u h v hv
          · exact LL 2 5 (by decide) u h v hv
        · exact LL 3 5 (by decide) u h v hv
      · exact LL 4 5 (by decide) u h v hv
    have hln : l.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp5n,hrn,?_⟩
      intro u hu v hv he
      have hvr: v∈R := (hrmem v).mp hv
      subst v
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · rcases List.mem_append.mp h with h|h
            · rcases List.mem_append.mp h with h|h
              · rcases List.mem_append.mp h with h|h
                · exact hUB u (mem_sdiff.mp hvr).1 (hpmem u h)
                · exact hLR 0 u (mem_toList.mp h) hvr
              · exact hLR 1 u (mem_toList.mp h) hvr
            · exact hLR 2 u (mem_toList.mp h) hvr
          · exact hLR 3 u (mem_toList.mp h) hvr
        · exact hLR 4 u (mem_toList.mp h) hvr
      · exact hLR 5 u (mem_toList.mp h) hvr
    let g : Fin 13 ↪ Fin 23 := ⟨fun i=>l[i.val]'(by omega),fun i j hh=>Fin.ext (hln.getElem_inj_iff.mp hh)⟩
    have g0 (i : Fin 13) (hi : i.val < 6) : g i=x ⟨i.val,hi⟩ := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),
        List.getElem_append_left (show i.val < p.length by omega)]
      interval_cases hv : i.val  <;> simp [p,hv]
    have gL0 (i : Fin 13) (h0 : 6 ≤ i.val) (h1 : i.val < 6+a.val) : g i∈L 0 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),
        List.getElem_append_right (show p.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL1 (i : Fin 13) (h0 : 6+a.val ≤ i.val) (h1 : i.val < 6+a.val+b.val) : g i∈L 1 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_right (show p0.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL2 (i : Fin 13) (h0 : 6+a.val+b.val ≤ i.val) (h1 : i.val < 6+a.val+b.val+c.val) : g i∈L 2 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_right (show p1.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL3 (i : Fin 13) (h0 : 6+a.val+b.val+c.val ≤ i.val) (h1 : i.val < 6+a.val+b.val+c.val+d.val) : g i∈L 3 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_right (show p2.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL4 (i : Fin 13) (h0 : 6+a.val+b.val+c.val+d.val ≤ i.val) (h1 : i.val < 6+a.val+b.val+c.val+d.val+f.val) : g i∈L 4 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_right (show p3.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL5 (i : Fin 13) (h0 : 6+a.val+b.val+c.val+d.val+f.val ≤ i.val) (h1 : i.val < 6+a.val+b.val+c.val+d.val+f.val+q.val) : g i∈L 5 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p5.length by omega),
        List.getElem_append_right (show p4.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have hsuml : l.length=p5.length+r.length := List.length_append
    have hrl' : r.length=13-(6+a.val+b.val+c.val+d.val+f.val+q.val) := by omega
    have gR (i : Fin 13) (h0 : 6+a.val+b.val+c.val+d.val+f.val+q.val ≤ i.val) :
        g i=r[i.val-(6+a.val+b.val+c.val+d.val+f.val+q.val)]'(by omega) := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_right (show p5.length ≤ i.val by omega)]
      congr 1
      omega
    have gRm (i : Fin 13) (h0 : 6+a.val+b.val+c.val+d.val+f.val+q.val ≤ i.val) : g i∈R := by
      rw [gR i h0]
      exact (hrmem _).mp (List.getElem_mem _)
    have gU (i : Fin 13) (hi : 6 ≤ i.val) : g i∈U := by
      by_cases h0 : i.val < 6+a.val
      · exact hLU _ (gL0 i hi h0)
      by_cases h1 : i.val < 6+a.val+b.val
      · exact hLU _ (gL1 i (by omega) h1)
      by_cases h2 : i.val < 6+a.val+b.val+c.val
      · exact hLU _ (gL2 i (by omega) h2)
      by_cases h3 : i.val < 6+a.val+b.val+c.val+d.val
      · exact hLU _ (gL3 i (by omega) h3)
      by_cases h4 : i.val < 6+a.val+b.val+c.val+d.val+f.val
      · exact hLU _ (gL4 i (by omega) h4)
      by_cases h5 : i.val < 6+a.val+b.val+c.val+d.val+f.val+q.val
      · exact hLU _ (gL5 i (by omega) h5)
      exact (mem_sdiff.mp (gRm i (by omega))).1
    refine ⟨a,b,c,d,f,q,rfl,rfl,rfl,rfl,rfl,rfl,qM,hel,rfl,g,?_⟩
    have symm : ∀ i j : Fin 13, edge e a b c d f q qM i j=edge e a b c d f q qM j i := by
      intro i j
      by_cases h : i=j
      · subst j; rfl
      · simp only [edge,if_neg h,if_neg (Ne.symm h)]
        rw [min_comm j i,max_comm j i]
    suffices hh : ∀ i j : Fin 13, i < j → C.Adj (g i) (g j) → edge e a b c d f q qM i j=true by
      intro i j hadj
      rcases lt_trichotomy i j with hi|rfl|hj
      · exact hh i j hi hadj
      · exact (hadj.ne rfl).elim
      · rw [symm]
        exact hh j i hj hadj.symm
    intro i j hij ha
    have hv : i.val < j.val := hij
    have hne : i≠j := ne_of_lt hij
    simp only [edge,if_neg hne,min_eq_left (le_of_lt hij),max_eq_right (le_of_lt hij)]
    by_cases hj : j.val < 6
    · rw [if_pos hj]
      have hi : i.val < 6 := by omega
      rw [g0 i hi,g0 j hj] at ha
      have hfi : Fin.ofNat 6 i.val = (⟨i.val,hi⟩ : Fin 6) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hi]
      have hfj : Fin.ofNat 6 j.val = (⟨j.val,hj⟩ : Fin 6) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hj]
      rw [hfi,hfj]
      exact (hc _ _).mpr ha
    rw [if_neg hj]
    by_cases hi : i.val < 6
    · have had : C.Adj (x ⟨i.val,hi⟩) (g j) := by simpa only [g0 i hi] using ha
      have hLj : g j∈L ⟨i.val,hi⟩ := mem_filter.mpr ⟨gU j (by omega),had⟩
      have f0 (k : Fin 6) (h : g j∈L k) (u : Fin 6) (hu : g j∈L u) : k=u := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdis k u hne) h hu
      by_cases h0 : j.val < 6+a.val
      · have he := f0 _ hLj 0 (gL0 j (by omega) h0)
        have eq0 := congrArg Fin.val he
        change i.val=0 at eq0
        simp [eq0,h0]
      by_cases h1 : j.val < 6+a.val+b.val
      · have he := f0 _ hLj 1 (gL1 j (by omega) h1)
        have eq1 := congrArg Fin.val he
        change i.val=1 at eq1
        simp [eq1,h0,h1]
        omega
      by_cases h2 : j.val < 6+a.val+b.val+c.val
      · have he := f0 _ hLj 2 (gL2 j (by omega) h2)
        have eq2 := congrArg Fin.val he
        change i.val=2 at eq2
        simp [eq2,h0,h1,h2]
        omega
      by_cases h3 : j.val < 6+a.val+b.val+c.val+d.val
      · have he := f0 _ hLj 3 (gL3 j (by omega) h3)
        have eq3 := congrArg Fin.val he
        change i.val=3 at eq3
        simp [eq3,h0,h1,h2,h3]
        omega
      by_cases h4 : j.val < 6+a.val+b.val+c.val+d.val+f.val
      · have he := f0 _ hLj 4 (gL4 j (by omega) h4)
        have eq4 := congrArg Fin.val he
        change i.val=4 at eq4
        simp [eq4,h0,h1,h2,h3,h4]
        omega
      by_cases h5 : j.val < 6+a.val+b.val+c.val+d.val+f.val+q.val
      · have he := f0 _ hLj 5 (gL5 j (by omega) h5)
        have eq5 := congrArg Fin.val he
        change i.val=5 at eq5
        simp [eq5,h0,h1,h2,h3,h4,h5]
        omega
      · exact (hres _ (gRm j (by omega)) _ had).elim
    have hji : 6 ≤ j.val := by omega
    have hi3 : 6 ≤ i.val := by omega
    have hiR : 6+a.val+b.val+c.val+d.val+f.val+q.val ≤ i.val := by
      by_contra hh
      by_cases h0 : i.val < 6+a.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (gL0 i hi3 h0)))))) _ (gU j hji) ha
      by_cases h1 : i.val < 6+a.val+b.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL1 i (by omega) h1)))))) _ (gU j hji) ha
      by_cases h2 : i.val < 6+a.val+b.val+c.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL2 i (by omega) h2))))) _ (gU j hji) ha
      by_cases h3 : i.val < 6+a.val+b.val+c.val+d.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL3 i (by omega) h3)))) _ (gU j hji) ha
      by_cases h4 : i.val < 6+a.val+b.val+c.val+d.val+f.val
      · exact hleaf _ (mem_union_left _ (mem_union_right _ (gL4 i (by omega) h4))) _ (gU j hji) ha
      exact hleaf _ (mem_union_right _ (gL5 i (by omega) (by omega))) _ (gU j hji) ha
    have hjR : 6+a.val+b.val+c.val+d.val+f.val+q.val ≤ j.val := by omega
    have ha' := ha
    rw [gR i hiR,gR j hjR] at ha'
    have hpair := (hord _ _ _ _).mp ha' 
    simp [show i.val≠0 by omega,show i.val≠1 by omega,show i.val≠2 by omega,show i.val≠3 by omega,show i.val≠4 by omega,show i.val≠5 by omega,hiR,hjR,hpair.2.2.2]
    omega
  exact @indexed

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_mem_grid :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∀ (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (h:eligible e a b c d f q qM) (hq:qM.val=(7-a.val-b.val-c.val-d.val-f.val-q.val)/2), (b,c,d,f,q)∈grid e a := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have mem_grid (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (h:eligible e a b c d f q qM) (hq:qM.val=(7-a.val-b.val-c.val-d.val-f.val-q.val)/2):
      (b,c,d,f,q)∈grid e a := by
    have hq':qMax a b c d f q=qM:=by
      apply Fin.ext
      exact (Nat.mod_eq_of_lt (by rw [←hq];exact qM.isLt)).trans hq.symm
    unfold grid
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true (hq'.symm ▸ h)⟩
    simp only [List.mem_flatMap,List.mem_range,List.mem_map]
    obtain ⟨hs,ha,hb,hc,hd,hf,hq⟩:=h
    refine ⟨b.val-need e 1,by omega,c.val-need e 2,by omega,d.val-need e 3,by omega,f.val-need e 4,by omega,q.val-need e 5,by omega,?_⟩
    have hb':Fin.ofNat 8 (need e 1+(b.val-need e 1))=b:=by apply Fin.ext;rw [Nat.add_sub_of_le hb];simp [Fin.ofNat,Nat.mod_eq_of_lt b.isLt]
    have hc':Fin.ofNat 8 (need e 2+(c.val-need e 2))=c:=by apply Fin.ext;rw [Nat.add_sub_of_le hc];simp [Fin.ofNat,Nat.mod_eq_of_lt c.isLt]
    have hd':Fin.ofNat 8 (need e 3+(d.val-need e 3))=d:=by apply Fin.ext;rw [Nat.add_sub_of_le hd];simp [Fin.ofNat,Nat.mod_eq_of_lt d.isLt]
    have hf':Fin.ofNat 8 (need e 4+(f.val-need e 4))=f:=by apply Fin.ext;rw [Nat.add_sub_of_le hf];simp [Fin.ofNat,Nat.mod_eq_of_lt f.isLt]
    have hq':Fin.ofNat 8 (need e 5+(q.val-need e 5))=q:=by apply Fin.ext;rw [Nat.add_sub_of_le hq];simp [Fin.ofNat,Nat.mod_eq_of_lt q.isLt]
    rw [hb',hc',hd',hf',hq']
  exact @mem_grid

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat, (grid 0 a).all (fun z=>decide (certCheck 0 a row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked0 (a:Fin 8) : ∃ row:Nat→Fin 4→Nat, (grid 0 a).all (fun z=>decide (certCheck 0 a row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(4690,![143663537046453,154727382062880,223719017505328,151125477113013])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    refine ⟨row,?_⟩
    fin_cases a <;> decide
  exact @checked0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat, (grid 1 a).all (fun z=>decide (certCheck 1 a row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked1 (a:Fin 8) : ∃ row:Nat→Fin 4→Nat, (grid 1 a).all (fun z=>decide (certCheck 1 a row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(4682,![167956426503333,220531371783333,221520280511024,166446131006373]),(4683,![143736819925908,223451698176073,205100896383808,159922142791098]),(4690,![143809834361748,152377325454450,186336177906224,153325054016148]),(4746,![178994206446723,186393466438514,167653070168640,188509426108803]),(5194,![180093718201458,185225235333779,149098811450176,188651160029298]),(8778,![180093752800353,184065862599059,130407113851712,188651162191713]),(37450,![186236092531893,116146771838133,223864014668608,185204938591413])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    refine ⟨row,?_⟩
    fin_cases a <;> decide
  exact @checked1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat, (grid 2 a).all (fun z=>decide (certCheck 2 a row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked2 (a:Fin 8) : ∃ row:Nat→Fin 4→Nat, (grid 2 a).all (fun z=>decide (certCheck 2 a row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(594,![117202354509616,223916379674416,218423053366576,183089246196016]),(595,![212859756783031,119534195836321,223889283581458,142332545026906]),(602,![177894696453271,117197785203841,186368768062994,195109101263176]),(658,![135967000561185,154720446776865,149218514748705,201848605397025]),(1106,![118374797744176,137123965769776,130535407076656,200748827431216]),(4690,![153559169852161,137130693690721,223851722060833,166806000648976]),(33362,![135967000584720,154718316336480,223855748654128,167905243841025])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    refine ⟨row,?_⟩
    fin_cases a <;> decide
  exact @checked2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat, (grid 3 a).all (fun z=>decide (certCheck 3 a row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked3 (a:Fin 8) : ∃ row:Nat→Fin 4→Nat, (grid 3 a).all (fun z=>decide (certCheck 3 a row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(4682,![133841315856899,218913314341379,221527624126979,133752988706819]),(4683,![219353527264694,172305886492064,223901318064388,7089141857114]),(4690,![133914296746499,183729227465219,186347563782659,133821188089859]),(4746,![132814768349700,166132746461700,167655866241540,132721408027140]),(5194,![117421513376039,185247740211734,149204506428676,204523818471719]),(8778,![152605885399574,184079509106984,130513362404612,204524354294294]),(37450,![185591292651824,189902384097584,223864551777088,202798198969904])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    refine ⟨row,?_⟩
    fin_cases a <;> decide
  exact @checked3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked4 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat, (grid 4 a).all (fun z=>decide (certCheck 4 a row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked4 (a:Fin 8) : ∃ row:Nat→Fin 4→Nat, (grid 4 a).all (fun z=>decide (certCheck 4 a row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(586,![144763428234258,113850013946881,186379223135248,151129795806738]),(587,![144453385299093,223907503547793,218219157295936,142332578712213]),(588,![149161374888961,184210185987073,186379223135248,107222792906041]),(594,![144836440581138,221566547420178,218221745640256,152229575738898]),(595,![215058779448753,119507619628456,167977095857594,26884696320858]),(602,![180093719118993,117197785203841,167618789724944,30184051190088]),(650,![128343765246738,220403148153618,218354889622576,134779123545618]),(651,![216085008328113,119507604026791,149285700175290,25926633401178]),(658,![117421590712983,116166811714651,186580025697539,135664153145417]),(714,![163601044894593,116042707436401,149133233706000,30394503538743]),(1098,![162428624593938,219234864681498,130333947286336,169890481128978]),(1099,![167926093300742,115012106695681,130331258364736,64410642777633]),(1106,![127317230228073,134788074800131,130334099350336,170990256145953]),(1162,![128416724161128,133619843703556,130467243332656,153539803952673]),(1610,![186325014905867,149081725969156,130407164105536,130522120557376]),(4682,![221802180929313,223907788711713,218293637632832,222667035932193]),(4683,![145935861138273,119513776407977,223897592305168,109490669229498]),(4690,![162501558281313,117177384141827,186312938664449,170990256145953]),(4746,![146008882946913,116009153045252,167625538056705,153539803952673]),(5194,![163601051161458,114878996167232,149150351201296,65578872641298]),(8778,![163601083671393,119514066139712,130405991404352,65578874672673]),(33354,![186245027493138,118350182380818,218409884693778,186383401178898]),(33355,![162114191275173,119522903664033,205138047501328,159993746443173]),(33362,![162501541524498,117181947540498,186377362125584,170990255097618]),(33418,![146008866190098,116018548273938,167823103407120,153539802904338]),(33866,![180093725537298,114850264797723,149097044620096,188651160487698]),(37450,![117421607516193,119523188766753,223897610253328,118282420258593]),(66122,![204936910767378,119518599087378,130517943502098,205142476216338])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    refine ⟨row,?_⟩
    fin_cases a <;> decide
  exact @checked4

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 5 0).all (fun z=>decide (certCheck 5 0 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked5_0 : ∃ row:Nat→Fin 4→Nat, (grid 5 0).all (fun z=>decide (certCheck 5 0 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(74,![218357674747712,221566283884352,219218261332769,220703695794752]),(75,![215059066694432,134809463629184,167541494936353,47707095041432]),(76,![127098227696642,204826026127393,219515966268824,218943279310232]),(77,![223928961679393,204826026127393,186233192477473,223928462344993]),(82,![135967231718433,114880885101570,148849803481889,133915560395313]),(83,![196294168647078,223914769192338,218332701107460,125772777409113]),(84,![7324408459799,223928340981568,149215958345129,29041588117575]),(90,![161329108317318,221578358559858,218260459639920,178549333645383]),(91,![167633413217114,116003510637690,167607712619429,46608005400647]),(98,![186400697102369,186400697102369,148849235284769,149214354342689]),(138,![118375078183712,148897026081554,130299839730720,116323376378432]),(139,![196220886750632,223923609666962,220531454813459,108322308438617]),(140,![27115601048070,223928862058033,130533120026025,11586839978294]),(146,![49178776002632,221596014228482,221561710159379,189541866229832]),(147,![47786775363752,164964517171994,167823632938259,114489144327002]),(154,![45953325478278,134763933009030,130368534172800,200254790850888]),(202,![143736923251577,220423280788322,221485963301729,178759769216822]),(203,![148886150450010,167607543747434,148851909200805,46818457753398]),(210,![43754350395497,185199733969769,186301859713889,203549850752822]),(266,![167635985252640,167635985252640,130436425274400,130522387452960]),(586,![144763428234242,113369056641796,186301911950113,203906347484192]),(587,![215132097984032,223902957577622,217710671332501,114846430407257]),(588,![132670657135378,223928979435553,205142879518738,153290695458961]),(594,![220702658803233,221596014097953,217817577714436,189684972737313]),(595,![114050059190808,116003786413066,167827666416914,117045469061192]),(602,![113903813239323,186415938154529,186381657092114,133490347946251]),(650,![219603179619872,220427816486432,217748589745171,189612478387232]),(651,![116249064686087,114831530873626,149140265874690,117187201933623]),(658,![183392288281607,117215441925121,186347563287314,201629448821056]),(714,![117129065304587,167655571341600,167625538056450,185162814275611]),(1098,![162428624593922,219230353658372,219260417816836,169890481128962]),(1099,![130297305500506,137123293906336,129750026392741,169890744582182]),(1106,![132814788059673,134788075238401,129861227741956,170990256144422]),(1162,![135013793554952,133619844268816,129792239772691,153539803951398]),(1610,![25062620504836,133137751057156,148896253819396,24969001646596]),(4170,![216231594965793,117181684983872,186301911827233,203979362845233]),(4171,![137066772345618,222739263788403,217885913100377,82230193324593]),(4172,![144763328640002,205032150926098,186301911827233,114489944159657]),(4178,![137139724911378,217885196173623,218401026389252,189684972737298]),(4179,![135893952566178,118349867009312,167608621703969,143432073431898]),(4186,![133914238915458,116013448012802,167610204705569,196208629668168]),(4234,![216304626251553,220403053536018,218226040668992,222740049457713]),(4235,![110751516274983,119543036315042,149285699192250,152371571930898]),(4242,![116322086433063,117215441925122,149201461273860,200605719875657]),(4298,![146008866165618,116042707436402,149128938738720,47986689579063]),(4682,![216304626251553,220403053339158,218354052387872,222740048413473]),(4683,![132741756862998,119518357628327,223889821239073,132580329071898]),(4690,![132814693700118,117181947540482,186370537976609,200603452855353]),(4746,![166899648463638,116047244117792,167556818645250,135947616856083]),(5194,![151506485735958,114845753778692,148476041536561,171131988883218]),(8266,![110751578136888,217860527518008,219255995519552,222740048536083]),(8267,![213732726711737,119518329570722,129929547333722,152371572979218]),(8274,![109725000176132,129894940586057,130509085197572,183083479681323]),(8330,![110824542318888,133619843803712,130338394379072,153539803952658]),(8778,![110824542318888,119518646323232,130466406159392,171131989931538]),(12362,![135691854228032,119518612761152,148891815858752,130376092983872])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked5_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 5 1).all (fun z=>decide (certCheck 5 1 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked5_1 : ∃ row:Nat→Fin 4→Nat, (grid 5 1).all (fun z=>decide (certCheck 5 1 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(32842,![215132100053792,117186248386353,186374925218848,203906349449792]),(32843,![154658940564482,222734700381572,217885629002073,64638008324672]),(32844,![128270654288658,205100852581378,186374925218848,113394711836073]),(32850,![215205131274272,221566452802562,218286170215473,222598316589632]),(32851,![109652021297192,119534195840418,167977093830074,169822024058882]),(32858,![162501541430402,117197785207938,167610199790369,47776237226312]),(32906,![172324079170562,217885179326537,218401578923283,189612478387202]),(32907,![171005041771682,118354682000673,149058657952800,125981604461402]),(32914,![114123094573097,114879013405458,186584318567699,200747485253943]),(32970,![185591284302962,114850317177618,149128943653920,196419065239607]),(33354,![215205131339552,221498001629702,218285618123553,222667033973792]),(33355,![133841250730502,119522903270823,223894098450208,133606843032842]),(33362,![184491799909382,117215441729313,186244219252754,135805883001092]),(33418,![135013699191302,116018548273938,167820574225440,200603169739592]),(33866,![152605979603462,114850317177363,148549055976256,188651160487682]),(36938,![127244251441472,219436417459202,219530867684672,134706108994112]),(36939,![166826599695362,135942270748052,204958460231713,65398487024192]),(36946,![148207856751378,113435904393528,186368771207969,200749094818578]),(37002,![184491722572802,129928561963082,167818808439840,201776111047682]),(37450,![127317232404512,134705572000262,223650376007713,135874604344352]),(41034,![128416679076153,113407208161593,149235406390592,118355432927763])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked5_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 5 2).all (fun z=>decide (certCheck 5 2 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked5_2 : ∃ row:Nat→Fin 4→Nat, (grid 5 2).all (fun z=>decide (certCheck 5 2 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(65610,![109652066443337,217855964115017,219251985764913,222667034157572]),(65611,![213737289131448,119522891863458,129929263235418,169890744583682]),(65618,![109725047341097,134788074973233,130398523925553,170990256145922]),(65674,![110824510882323,129899772358968,130509637731603,165633010776107]),(66122,![109725047406632,119523192944673,130397971895073,188651161536002]),(69706,![109725013844042,147487505215562,130539701060913,153466789585412])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked5_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 5 3).all (fun z=>decide (certCheck 5 3 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked5_3 : ∃ row:Nat→Fin 4→Nat, (grid 5 3).all (fun z=>decide (certCheck 5 3 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(98378,![135696417630513,119523176163633,148887806104113,130449107423793])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked5_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_4 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 5 4).all (fun z=>decide (certCheck 5 4 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked5_4 : ∃ row:Nat→Fin 4→Nat, (grid 5 4).all (fun z=>decide (certCheck 5 4 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked5_4

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_5 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 5 5).all (fun z=>decide (certCheck 5 5 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked5_5 : ∃ row:Nat→Fin 4→Nat, (grid 5 5).all (fun z=>decide (certCheck 5 5 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked5_5

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_6 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 5 6).all (fun z=>decide (certCheck 5 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked5_6 : ∃ row:Nat→Fin 4→Nat, (grid 5 6).all (fun z=>decide (certCheck 5 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked5_6

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5_7 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 5 7).all (fun z=>decide (certCheck 5 7 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked5_7 : ∃ row:Nat→Fin 4→Nat, (grid 5 7).all (fun z=>decide (certCheck 5 7 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked5_7

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked5 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat,(grid 5 a).all (fun z=>decide (certCheck 5 a row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked5_0 : ∃ row:Nat→Fin 4→Nat, (grid 5 0).all (fun z=>decide (certCheck 5 0 row z))=true := @packed_checked5_0
  have checked5_1 : ∃ row:Nat→Fin 4→Nat, (grid 5 1).all (fun z=>decide (certCheck 5 1 row z))=true := @packed_checked5_1
  have checked5_2 : ∃ row:Nat→Fin 4→Nat, (grid 5 2).all (fun z=>decide (certCheck 5 2 row z))=true := @packed_checked5_2
  have checked5_3 : ∃ row:Nat→Fin 4→Nat, (grid 5 3).all (fun z=>decide (certCheck 5 3 row z))=true := @packed_checked5_3
  have checked5_4 : ∃ row:Nat→Fin 4→Nat, (grid 5 4).all (fun z=>decide (certCheck 5 4 row z))=true := @packed_checked5_4
  have checked5_5 : ∃ row:Nat→Fin 4→Nat, (grid 5 5).all (fun z=>decide (certCheck 5 5 row z))=true := @packed_checked5_5
  have checked5_6 : ∃ row:Nat→Fin 4→Nat, (grid 5 6).all (fun z=>decide (certCheck 5 6 row z))=true := @packed_checked5_6
  have checked5_7 : ∃ row:Nat→Fin 4→Nat, (grid 5 7).all (fun z=>decide (certCheck 5 7 row z))=true := @packed_checked5_7
  have checked5 (a:Fin 8):∃ row:Nat→Fin 4→Nat,(grid 5 a).all (fun z=>decide (certCheck 5 a row z))=true := by
    fin_cases a
    · exact checked5_0
    · exact checked5_1
    · exact checked5_2
    · exact checked5_3
    · exact checked5_4
    · exact checked5_5
    · exact checked5_6
    · exact checked5_7
  exact @checked5

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat, (grid 6 a).all (fun z=>decide (certCheck 6 a row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have checked6 (a:Fin 8) : ∃ row:Nat→Fin 4→Nat, (grid 6 a).all (fun z=>decide (certCheck 6 a row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(37449,![223830174181140,221768589879060,221790004184340,165488323033620]),(37450,![222858992457763,223889784608803,223924033492003,201626193529123]),(37457,![207401655834659,205340071532579,205370058933539,183007227250979]),(37513,![189745313724180,186652937271060,186674351637780,165487787211540]),(37961,![172089240041236,167966071437076,167983207613716,148037066652436]),(41545,![154432897919267,149278937164067,149300385023267,130517626624547]),(70217,![135677078710563,130523117955363,130540255188003,115197225507363])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    refine ⟨row,?_⟩
    fin_cases a <;> decide
  exact @checked6

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_easy_cover :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  ∀ (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4)
    (h:eligible e a b c d f q qM) (hq:qM.val=(7-a.val-b.val-c.val-d.val-f.val-q.val)/2), ∃ n,good m e a b c d f q qM n := by
  intro targetMask pairBit code core need eligible edge decode good
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  let Key := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  let qMax (a b c d f q:Fin 8):Fin 4:=Fin.ofNat 4 ((7-a.val-b.val-c.val-d.val-f.val-q.val)/2)
  let codeKey (a b c d f q:Fin 8):Nat:=a.val*32768+b.val*4096+c.val*512+d.val*64+f.val*8+q.val
  let grid (e:Fin 7) (a:Fin 8):List Key:=
    let n:=8-a.val-(need e 1+need e 2+need e 3+need e 4+need e 5)
    (((List.range n).flatMap fun b=>
      (List.range (n-b)).flatMap fun c=>
      (List.range (n-b-c)).flatMap fun d=>
      (List.range (n-b-c-d)).flatMap fun f=>
      (List.range (n-b-c-d-f)).map fun q=>
       (Fin.ofNat 8 (need e 1+b),Fin.ofNat 8 (need e 2+c),Fin.ofNat 8 (need e 3+d),Fin.ofNat 8 (need e 4+f),Fin.ofNat 8 (need e 5+q)))).filter
      (fun z=>decide (eligible e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 7) (a:Fin 8) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e a row z):=by unfold certCheck;infer_instance
  have mem_grid : ∀ (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (h:eligible e a b c d f q qM) (hq:qM.val=(7-a.val-b.val-c.val-d.val-f.val-q.val)/2), (b,c,d,f,q)∈grid e a := @packed_mem_grid
  have checked0 : ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat, (grid 0 a).all (fun z=>decide (certCheck 0 a row z))=true := @packed_checked0
  have checked1 : ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat, (grid 1 a).all (fun z=>decide (certCheck 1 a row z))=true := @packed_checked1
  have checked2 : ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat, (grid 2 a).all (fun z=>decide (certCheck 2 a row z))=true := @packed_checked2
  have checked3 : ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat, (grid 3 a).all (fun z=>decide (certCheck 3 a row z))=true := @packed_checked3
  have checked4 : ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat, (grid 4 a).all (fun z=>decide (certCheck 4 a row z))=true := @packed_checked4
  have checked5 : ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat,(grid 5 a).all (fun z=>decide (certCheck 5 a row z))=true := @packed_checked5
  have checked6 : ∀ (a:Fin 8), ∃ row:Nat→Fin 4→Nat, (grid 6 a).all (fun z=>decide (certCheck 6 a row z))=true := @packed_checked6
  have easy_cover (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4)
      (h:eligible e a b c d f q qM) (hq:qM.val=(7-a.val-b.val-c.val-d.val-f.val-q.val)/2):∃ n,good m e a b c d f q qM n := by
    have he : ∃ row:Nat→Fin 4→Nat,(grid e a).all (fun z=>decide (certCheck e a row z))=true := by
      fin_cases e
      · exact checked0 a
      · exact checked1 a
      · exact checked2 a
      · exact checked3 a
      · exact checked4 a
      · exact checked5 a
      · exact checked6 a
    obtain ⟨row,hr⟩:=he
    have hm:=mem_grid e a b c d f q qM h hq
    have hh:=of_decide_eq_true (List.all_eq_true.mp hr _ hm)
    have hq':qMax a b c d f q=qM:=by
      apply Fin.ext
      exact (Nat.mod_eq_of_lt (by rw [←hq];exact qM.isLt)).trans hq.symm
    unfold certCheck at hh
    simpa [hq'] using (show ∃ n,good m e a b c d f q (qMax a b c d f q) n from ⟨_,hh m⟩)
  exact @easy_cover

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_easy_actual :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let code (e : Fin 7) : Nat := ![7,15,37,44,45,106,656] e
  let core (e : Fin 7) (i j : Fin 6) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  ∀ (m:Fin 4) (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (hS:S.card=10)
    (x:Fin 6 ↪ Fin 23) (e:Fin 7)
    (hB:(((univ:Finset (Fin 23))\S).filter (branch C ((univ:Finset (Fin 23))\S))).card=6)
    (hx:∀ i,x i∉S ∧ branch C ((univ:Finset (Fin 23))\S) (x i))
    (hc:∀ i j,core e i j=true↔C.Adj (x i) (x j)), targetGraph m ⊑ Cᶜ := by
  intro targetMask targetGraph branch pairBit code core
  let need (e : Fin 7) : Fin 6→Nat := ![![0,1,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,2,2],![0,1,1,1,1,2],![0,0,1,1,1,2],![0,0,0,1,1,2],![1,1,1,1,1,1]] e
  let eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Prop :=
    a.val+b.val+c.val+d.val+f.val+q.val+2*qM.val≤7 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val ∧ need e 5≤q.val
  let edge (e : Fin 7) (a b c d f q : Fin 8) (qM:Fin 4) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<6 then core e (Fin.ofNat 6 u) (Fin.ofNat 6 v)
    else if u=0 then decide (v<6+a.val)
    else if u=1 then decide (6+a.val≤v ∧ v<6+a.val+b.val)
    else if u=2 then decide (6+a.val+b.val≤v ∧ v<6+a.val+b.val+c.val)
    else if u=3 then decide (6+a.val+b.val+c.val≤v ∧ v<6+a.val+b.val+c.val+d.val)
    else if u=4 then decide (6+a.val+b.val+c.val+d.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val)
    else if u=5 then decide (6+a.val+b.val+c.val+d.val+f.val≤v ∧ v<6+a.val+b.val+c.val+d.val+f.val+q.val)
    else
      let s := 6+a.val+b.val+c.val+d.val+f.val+q.val
      decide (s≤u ∧ v<s+2*qM.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4):Decidable (eligible e a b c d f q qM):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q qM (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4) (n:Nat):Decidable (good m e a b c d f q qM n):=by unfold good;infer_instance
  have indexed : ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
      (x : Fin 6 ↪ Fin 23) (hx : ∀ i, x i∈T ∧ branch C T (x i))
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
      (e : Fin 7) (hc : ∀ i j : Fin 6, core e i j=true ↔ C.Adj (x i) (x j)), let B := univ.image x
      let U := T\B
      let L := fun i : Fin 6 => U.filter (C.Adj (x i))
      ∃ a b c d f q : Fin 8, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧ q.val=(L 5).card ∧
          ∃ qM:Fin 4, eligible e a b c d f q qM ∧ qM.val=(7-a.val-b.val-c.val-d.val-f.val-q.val)/2 ∧
          ∃ g : Fin 13 ↪ Fin 23, ∀ i j, C.Adj (g i) (g j) → edge e a b c d f q qM i j=true := @packed_indexed
  have easy_cover : ∀ (m:Fin 4) (e:Fin 7) (a b c d f q:Fin 8) (qM:Fin 4)
      (h:eligible e a b c d f q qM) (hq:qM.val=(7-a.val-b.val-c.val-d.val-f.val-q.val)/2), ∃ n,good m e a b c d f q qM n := @packed_easy_cover
  have easy_actual (m:Fin 4) (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (hS:S.card=10)
      (x:Fin 6 ↪ Fin 23) (e:Fin 7)
      (hB:(((univ:Finset (Fin 23))\S).filter (branch C ((univ:Finset (Fin 23))\S))).card=6)
      (hx:∀ i,x i∉S ∧ branch C ((univ:Finset (Fin 23))\S) (x i))
      (hc:∀ i j,core e i j=true↔C.Adj (x i) (x j)):targetGraph m ⊑ Cᶜ := by
    classical
    let T:Finset (Fin 23):=univ\S
    have hT:T.card=13:=by simp [T,card_sdiff_of_subset (subset_univ S),hS]
    have hxT (i:Fin 6):x i∈T∧branch C T (x i):=⟨mem_sdiff.mpr ⟨mem_univ _,(hx i).1⟩,(hx i).2⟩
    have hsub:univ.image x⊆T.filter (branch C T):=by
      intro v hv
      obtain ⟨i,_,rfl⟩:=mem_image.mp hv
      exact mem_filter.mpr (hxT i)
    have hcard:(univ.image x).card=6:=by simp [card_image_of_injective _ x.injective]
    have heq:univ.image x=T.filter (branch C T):=eq_of_subset_of_card_le hsub (by rw [hcard]; exact hB.le)
    have hn:∀ w∈T,(∀ i,w≠x i)→¬branch C T w:=by
      intro w hw hne hb
      have hm:w∈univ.image x:=heq.symm ▸ mem_filter.mpr ⟨hw,hb⟩
      obtain ⟨i,_,hi⟩:=mem_image.mp hm
      exact hne i hi.symm
    obtain ⟨a,b,c,d,f,q,_,_,_,_,_,_,qM,hel,hq,g,hg⟩:=indexed C T hT x hxT hn e hc
    obtain ⟨n,hn⟩:=easy_cover m e a b c d f q qM hel hq
    let F:Fin 12 ↪ Fin 23:=⟨g ∘ decode n,g.injective.comp hn.1⟩
    refine ⟨⟨⟨F,?_⟩,F.injective⟩⟩
    intro i j h
    exact ⟨F.injective.ne h.1,fun ha=>Bool.noConfusion (h.2.symm.trans (hn.2 i j (hg _ _ ha)))⟩
  exact @easy_actual
def H1 : Prop :=
  ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23),
  let T (S : Finset (Fin 23)) := univ\S
  let B (S : Finset (Fin 23)) := (T S).filter (fun a=>2≤((T S).filter (C.Adj a)).card)
  let d (S : Finset (Fin 23)) (x : Fin 23) := (S.filter (C.Adj x)).card
  let j (S : Finset (Fin 23)) (x y : Fin 23) := (S.filter (fun u=>C.Adj x u∧C.Adj y u)).card
  let I (S : Finset (Fin 23)) := S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23))
  C.CliqueFree 3 →
  (∀ S : Finset (Fin 23), C.IsIndepSet (S:Set (Fin 23))→S.card≤10) →
  (∃ S:Finset (Fin 23), S.card=10 ∧ C.IsIndepSet (S:Set (Fin 23)) ∧ ∀ x y, x∉S→y∉S→x≠y→
    ¬((d S x≤3∧d S y≤4)∨(d S y≤3∧d S x≤4)∨(¬C.Adj x y∧
      ((min (d S x) (d S y)=j S x y∧max (d S x) (d S y)≤5)∨
       (d S x=4∧d S y=4∧3≤j S x y))))) →
  (∀ S:Finset (Fin 23), S.card=10→C.IsIndepSet (S:Set (Fin 23))→6≤(B S).card) →
  (∃ S,I S∧(B S).card=6) →
  (∀ S:Finset (Fin 23), S.card=10→C.IsIndepSet (S:Set (Fin 23))→(B S).card=6→
    ∀ (x:Fin 6 ↪ Fin 23) (e:Fin 7),
    (∀ i,x i∉S∧2≤((T S).filter (C.Adj (x i))).card)→
    (∀ i j,(if i=j then false else ((![7,15,37,44,45,106,656]:Fin 7→Nat) e).testBit ((Fin.ofNat 15 ((min i j).val*(11-(min i j).val)/2+(max i j).val-(min i j).val-1)).val))=true↔C.Adj (x i) (x j))→False) →
    (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

/-- Every maximum independent ten-set has at least seven exterior branch vertices. -/
def H2 : Prop :=
  ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23),
  let T (S : Finset (Fin 23)) := univ\S
  let B (S : Finset (Fin 23)) := (T S).filter (fun a=>2≤((T S).filter (C.Adj a)).card)
  let d (S : Finset (Fin 23)) (x : Fin 23) := (S.filter (C.Adj x)).card
  let j (S : Finset (Fin 23)) (x y : Fin 23) := (S.filter (fun u=>C.Adj x u∧C.Adj y u)).card
  let I (S : Finset (Fin 23)) := S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23))
  C.CliqueFree 3 →
  (∀ S : Finset (Fin 23), C.IsIndepSet (S:Set (Fin 23))→S.card≤10) →
  (∃ S:Finset (Fin 23), S.card=10 ∧ C.IsIndepSet (S:Set (Fin 23)) ∧ ∀ x y, x∉S→y∉S→x≠y→
    ¬((d S x≤3∧d S y≤4)∨(d S y≤3∧d S x≤4)∨(¬C.Adj x y∧
      ((min (d S x) (d S y)=j S x y∧max (d S x) (d S y)≤5)∨
       (d S x=4∧d S y=4∧3≤j S x y))))) →
  (∀ S:Finset (Fin 23), S.card=10→C.IsIndepSet (S:Set (Fin 23))→7≤(B S).card) →
    (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  classical
  intro h1 h2 m C ht ha hgate hmin
  by_contra hno
  by_cases hex : (∃ S:Finset (Fin 23), (S.card=10 ∧ C.IsIndepSet (S:Set (Fin 23))) ∧
      (let T:=(univ:Finset (Fin 23))\S; let B:=T.filter (fun a=>2≤(T.filter (C.Adj a)).card)
       B.card=6))
  · have hneasy : (∀ (S:Finset (Fin 23)), S.card=10→C.IsIndepSet (S:Set (Fin 23))→
      (let T:=(univ:Finset (Fin 23))\S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=6)→
      ∀ (x:Fin 6 ↪ Fin 23) (e:Fin 7),
        (∀ i,x i∉S ∧ 2≤(((univ:Finset (Fin 23))\S).filter (C.Adj (x i))).card) →
        (∀ i j,(if i=j then false else ((![7,15,37,44,45,106,656]:Fin 7→Nat) e).testBit ((Fin.ofNat 15 ((min i j).val*(11-(min i j).val)/2+(max i j).val-(min i j).val-1)).val))=true ↔ C.Adj (x i) (x j)) → False) := by
      intro S hS hI hB x e hx hc
      let T:=(univ:Finset (Fin 23))\S
      have hEq: T.filter (branch C T)=T.filter (fun a=>2≤(T.filter (C.Adj a)).card):=by
        rw [←OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1.branch_count_eq C T]
        try (ext u; simp [branch])
      have hB':(T.filter (branch C T)).card=6:=by rw [hEq];exact hB
      have hx' (i:Fin 6):x i∉S∧branch C T (x i):=by
        refine ⟨(hx i).1,?_⟩
        have hm:x i∈T.filter (fun a=>2≤(T.filter (C.Adj a)).card):=mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(hx i).1⟩,(hx i).2⟩
        rw [←hEq] at hm
        exact (mem_filter.mp hm).2
      exact hno (packed_easy_actual m C S hS x e hB' hx' hc)
    exact hno (h1 m C ht ha hgate hmin hex hneasy)
  · have hlarge (S:Finset (Fin 23)) (hS:S.card=10) (hI:C.IsIndepSet (S:Set (Fin 23))):
        7≤(((univ:Finset (Fin 23))\S).filter (fun a=>2≤(((univ:Finset (Fin 23))\S).filter (C.Adj a)).card)).card := by
      have hm:=hmin S hS hI
      by_contra! hsmall
      exact hex ⟨S,⟨hS,hI⟩,by omega⟩
    exact hno (h2 m C ht ha hgate hlarge)
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
