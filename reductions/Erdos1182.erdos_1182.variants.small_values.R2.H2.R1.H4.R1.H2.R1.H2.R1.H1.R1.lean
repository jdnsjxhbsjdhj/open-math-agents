import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! For the five branch vertices, the nonbranch components are leaves,
matching edges and isolates. Padding the last matching to maximum size
suffices to close the sparse five-core types of at most two edges,
the three-edge star and the four-vertex path. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_partition :
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
    (x : Fin 5 ↪ Fin 23)
    (hx : ∀ i, x i∈T)
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w), let B := univ.image x
    let U := T\B
    let L := fun i : Fin 5 => U.filter (C.Adj (x i))
    let R := U\(L 0∪L 1∪L 2∪L 3∪L 4)
    (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
    (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4, ∀ v∈U, ¬C.Adj w v) ∧
    (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
    (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
  intro branch
  have partition (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
      (x : Fin 5 ↪ Fin 23)
      (hx : ∀ i, x i∈T)
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w) :
      let B := univ.image x
      let U := T\B
      let L := fun i : Fin 5 => U.filter (C.Adj (x i))
      let R := U\(L 0∪L 1∪L 2∪L 3∪L 4)
      (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
      (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
    classical
    dsimp
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 5 => U.filter (C.Adj (x i))
    let R := U\(L 0∪L 1∪L 2∪L 3∪L 4)
    have hU (w : Fin 23) (hw : w∈U) : w∈T ∧ ∀ i, w≠x i := by
      refine ⟨(mem_sdiff.mp hw).1,?_⟩
      intro i h
      exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
    have hL (i : Fin 5) (w : Fin 23) (hw : w∈L i) :
        w∈U ∧ C.Adj (x i) w := mem_filter.mp hw
    change (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro w hwi hwj
      have hw := hU w (hL i w hwi).1
      exact (x.injective.ne hij) (OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1.packed_no_branch C T w (x i) (x j) (hn w hw.1 hw.2)
        (hx i) (hx j) (hL i w hwi).2.symm (hL j w hwj).2.symm)
    · intro w hw v hv hadj
      have hex : ∃ i : Fin 5, w∈L i := by
        rcases mem_union.mp hw with h|h
        · rcases mem_union.mp h with h|h
          · rcases mem_union.mp h with h|h
            · rcases mem_union.mp h with h|h
              · exact ⟨0,h⟩
              · exact ⟨1,h⟩
            · exact ⟨2,h⟩
          · exact ⟨3,h⟩
        · exact ⟨4,h⟩
      obtain ⟨i,hi⟩:=hex
      have hh := hU w (hL i w hi).1
      exact (hU v hv).2 i (OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1.packed_no_branch C T w v (x i) (hn w hh.1 hh.2)
        (hU v hv).1 (hx i) hadj (hL i w hi).2.symm)
    · intro w hw i hadj
      have hh : w∈L i := mem_filter.mpr ⟨(mem_sdiff.mp hw).1,hadj⟩
      apply (mem_sdiff.mp hw).2
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hh)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hh)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hh))
      · exact mem_union_left _ (mem_union_right _ hh)
      · exact mem_union_right _ hh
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
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
    (x : Fin 5 ↪ Fin 23) (hx : ∀ i, x i∈T ∧ branch C T (x i))
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
    (e : Fin 14) (hc : ∀ i j : Fin 5, core e i j=true ↔ C.Adj (x i) (x j)), let B := univ.image x
    let U := T\B
    let L := fun i : Fin 5 => U.filter (C.Adj (x i))
    ∃ a b c d f : Fin 9, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧
        ∃ q:Fin 5, eligible e a b c d f q ∧ q.val=(8-a.val-b.val-c.val-d.val-f.val)/2 ∧
        ∃ g : Fin 13 ↪ Fin 23, ∀ i j, C.Adj (g i) (g j) → edge e a b c d f q i j=true := by
  intro branch pairBit code core need eligible edge
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  have partition : ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
      (x : Fin 5 ↪ Fin 23)
      (hx : ∀ i, x i∈T)
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w), let B := univ.image x
      let U := T\B
      let L := fun i : Fin 5 => U.filter (C.Adj (x i))
      let R := U\(L 0∪L 1∪L 2∪L 3∪L 4)
      (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
      (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := @packed_partition
  have indexed (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
      (x : Fin 5 ↪ Fin 23) (hx : ∀ i, x i∈T ∧ branch C T (x i))
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
      (e : Fin 14) (hc : ∀ i j : Fin 5, core e i j=true ↔ C.Adj (x i) (x j)) :
      let B := univ.image x
      let U := T\B
      let L := fun i : Fin 5 => U.filter (C.Adj (x i))
      ∃ a b c d f : Fin 9, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧
          ∃ q:Fin 5, eligible e a b c d f q ∧ q.val=(8-a.val-b.val-c.val-d.val-f.val)/2 ∧
          ∃ g : Fin 13 ↪ Fin 23, ∀ i j, C.Adj (g i) (g j) → edge e a b c d f q i j=true := by
    classical
    dsimp
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 5 => U.filter (C.Adj (x i))
    let V := L 0∪L 1∪L 2∪L 3∪L 4
    let R := U\V
    obtain ⟨hdis,hleaf,hres,hm⟩ := partition C T x (fun i=>(hx i).1) hn
    change (∀ i j, i≠j → Disjoint (L i) (L j)) at hdis
    change (∀ w∈V,∀ v∈U, ¬ C.Adj w v) at hleaf
    change (∀ w∈R, ∀ i, ¬ C.Adj (x i) w) at hres
    change (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) at hm
    have hB : B.card=5 := by simp [B,card_image_of_injective _ x.injective]
    have hBT : B⊆T := by
      intro u hu
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      exact (hx i).1
    have hU : U.card=8 := by rw [card_sdiff_of_subset hBT,hB,hT]
    have hLU (i : Fin 5) : L i⊆U := filter_subset _ _
    have hVU : V⊆U := union_subset (union_subset (union_subset (union_subset (hLU 0) (hLU 1)) (hLU 2)) (hLU 3)) (hLU 4)
    have hV : V.card=(L 0).card+(L 1).card+(L 2).card+(L 3).card+(L 4).card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 4 (by decide),hdis 1 4 (by decide)⟩,hdis 2 4 (by decide)⟩,hdis 3 4 (by decide)⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 3 (by decide),hdis 1 3 (by decide)⟩,hdis 2 3 (by decide)⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis 0 2 (by decide),hdis 1 2 (by decide)⟩),
        card_union_of_disjoint (hdis 0 1 (by decide))]
    have hR : R.card=8-V.card := by rw [card_sdiff_of_subset hVU,hU]
    have hsum : (L 0).card+(L 1).card+(L 2).card+(L 3).card+(L 4).card ≤ 8 := by
      have h:=card_le_card hVU
      omega
    let a : Fin 9 := ⟨(L 0).card,by omega⟩
    let b : Fin 9 := ⟨(L 1).card,by omega⟩
    let c : Fin 9 := ⟨(L 2).card,by omega⟩
    let d : Fin 9 := ⟨(L 3).card,by omega⟩
    let f : Fin 9 := ⟨(L 4).card,by omega⟩
    have hdeg (i : Fin 5) :
        2 ≤ (L i).card+((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card := by
      let D := (univ : Finset (Fin 5)).filter (fun j=>core e i j=true)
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
    have hcard : ∀ (e : Fin 14) (i : Fin 5) (n : Fin 9),
        2≤n.val+((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card →
        need e i≤n.val := by decide
    obtain ⟨r,Q,hrn,hr,hQ,hord⟩:=OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1.packed_exact_pair_order C R hm
    have hrl:r.length=R.card:=by rw [←List.toFinset_card_of_nodup hrn,hr]
    let q:Fin 5:=⟨(8-a.val-b.val-c.val-d.val-f.val)/2,by omega⟩
    have hqQ:Q≤q.val:=by
      change Q≤(8-a.val-b.val-c.val-d.val-f.val)/2
      dsimp [a,b,c,d,f]
      omega
    have hel:eligible e a b c d f q := by
      refine ⟨?_,hcard e 0 a (hdeg 0),hcard e 1 b (hdeg 1),hcard e 2 c (hdeg 2),hcard e 3 d (hdeg 3),hcard e 4 f (hdeg 4)⟩
      change a.val+b.val+c.val+d.val+f.val+2*((8-a.val-b.val-c.val-d.val-f.val)/2)≤8
      dsimp [a,b,c,d,f]
      omega
    have hrmem (u : Fin 23) : u∈r ↔ u∈R := by rw [←hr,List.mem_toFinset]
    have hbmem (u : Fin 23) : u∈B ↔ ∃ i : Fin 5, x i=u := by simp [B]
    have hUB (u : Fin 23) (hu : u∈U) : u∉B := (mem_sdiff.mp hu).2
    have hLR (i : Fin 5) (u : Fin 23) (hu : u∈L i) : u∉R := by
      intro h
      apply (mem_sdiff.mp h).2
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hu)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hu)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hu))
      · exact mem_union_left _ (mem_union_right _ hu)
      · exact mem_union_right _ hu
    let p := [x 0,x 1,x 2,x 3,x 4]
    let p0 := p++(L 0).toList
    let p1 := p0++(L 1).toList
    let p2 := p1++(L 2).toList
    let p3 := p2++(L 3).toList
    let p4 := p3++(L 4).toList
    let l := p4++r
    have hp : p.length=5 := rfl
    have hp0 : p0.length=5+a.val := by simp [p0,hp,a]
    have hp1 : p1.length=5+a.val+b.val := by simp [p1,hp0,b]
    have hp2 : p2.length=5+a.val+b.val+c.val := by simp [p2,hp1,c]
    have hp3 : p3.length=5+a.val+b.val+c.val+d.val := by simp [p3,hp2,d]
    have hp4 : p4.length=5+a.val+b.val+c.val+d.val+f.val := by simp [p4,hp3,f]
    have hl : l.length=13 := by
      simp only [l,List.length_append,hp4,hrl,hR,hV,a,b,c,d,f]
      omega
    have hpn : p.Nodup := by
      simp [p,x.injective.ne (show (0:Fin 5)≠1 by decide),
        x.injective.ne (show (0:Fin 5)≠2 by decide),x.injective.ne (show (1:Fin 5)≠2 by decide),x.injective.ne (show (0:Fin 5)≠3 by decide),x.injective.ne (show (1:Fin 5)≠3 by decide),x.injective.ne (show (2:Fin 5)≠3 by decide),x.injective.ne (show (0:Fin 5)≠4 by decide),x.injective.ne (show (1:Fin 5)≠4 by decide),x.injective.ne (show (2:Fin 5)≠4 by decide),x.injective.ne (show (3:Fin 5)≠4 by decide)]
    have hpmem (u : Fin 23) (hu : u∈p) : u∈B := by
      simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    have pL (i : Fin 5) (u : Fin 23) (hu : u∈p) (v : Fin 23) (hv : v∈(L i).toList) : u≠v := by
      intro h
      exact hUB v (hLU i (mem_toList.mp hv)) (h ▸ hpmem u hu)
    have LL (i j : Fin 5) (hne : i≠j) (u : Fin 23) (hu : u∈(L i).toList)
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
    have hln : l.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp4n,hrn,?_⟩
      intro u hu v hv he
      have hvr: v∈R := (hrmem v).mp hv
      subst v
      rcases List.mem_append.mp hu with h|h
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
    let g : Fin 13 ↪ Fin 23 := ⟨fun i=>l[i.val]'(by omega),fun i j hh=>Fin.ext (hln.getElem_inj_iff.mp hh)⟩
    have g0 (i : Fin 13) (hi : i.val < 5) : g i=x ⟨i.val,hi⟩ := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),
        List.getElem_append_left (show i.val < p.length by omega)]
      interval_cases hv : i.val  <;> simp [p,hv]
    have gL0 (i : Fin 13) (h0 : 5 ≤ i.val) (h1 : i.val < 5+a.val) : g i∈L 0 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),
        List.getElem_append_right (show p.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL1 (i : Fin 13) (h0 : 5+a.val ≤ i.val) (h1 : i.val < 5+a.val+b.val) : g i∈L 1 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_right (show p0.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL2 (i : Fin 13) (h0 : 5+a.val+b.val ≤ i.val) (h1 : i.val < 5+a.val+b.val+c.val) : g i∈L 2 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_right (show p1.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL3 (i : Fin 13) (h0 : 5+a.val+b.val+c.val ≤ i.val) (h1 : i.val < 5+a.val+b.val+c.val+d.val) : g i∈L 3 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_right (show p2.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL4 (i : Fin 13) (h0 : 5+a.val+b.val+c.val+d.val ≤ i.val) (h1 : i.val < 5+a.val+b.val+c.val+d.val+f.val) : g i∈L 4 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_right (show p3.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have hsuml : l.length=p4.length+r.length := List.length_append
    have hrl' : r.length=13-(5+a.val+b.val+c.val+d.val+f.val) := by omega
    have gR (i : Fin 13) (h0 : 5+a.val+b.val+c.val+d.val+f.val ≤ i.val) :
        g i=r[i.val-(5+a.val+b.val+c.val+d.val+f.val)]'(by omega) := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_right (show p4.length ≤ i.val by omega)]
      congr 1
      omega
    have gRm (i : Fin 13) (h0 : 5+a.val+b.val+c.val+d.val+f.val ≤ i.val) : g i∈R := by
      rw [gR i h0]
      exact (hrmem _).mp (List.getElem_mem _)
    have gU (i : Fin 13) (hi : 5 ≤ i.val) : g i∈U := by
      by_cases h0 : i.val < 5+a.val
      · exact hLU _ (gL0 i hi h0)
      by_cases h1 : i.val < 5+a.val+b.val
      · exact hLU _ (gL1 i (by omega) h1)
      by_cases h2 : i.val < 5+a.val+b.val+c.val
      · exact hLU _ (gL2 i (by omega) h2)
      by_cases h3 : i.val < 5+a.val+b.val+c.val+d.val
      · exact hLU _ (gL3 i (by omega) h3)
      by_cases h4 : i.val < 5+a.val+b.val+c.val+d.val+f.val
      · exact hLU _ (gL4 i (by omega) h4)
      exact (mem_sdiff.mp (gRm i (by omega))).1
    refine ⟨a,b,c,d,f,rfl,rfl,rfl,rfl,rfl,q,hel,rfl,g,?_⟩
    have symm : ∀ i j : Fin 13, edge e a b c d f q i j=edge e a b c d f q j i := by
      intro i j
      by_cases h : i=j
      · subst j; rfl
      · simp only [edge,if_neg h,if_neg (Ne.symm h)]
        rw [min_comm j i,max_comm j i]
    suffices hh : ∀ i j : Fin 13, i < j → C.Adj (g i) (g j) → edge e a b c d f q i j=true by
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
    by_cases hj : j.val < 5
    · rw [if_pos hj]
      have hi : i.val < 5 := by omega
      rw [g0 i hi,g0 j hj] at ha
      have hfi : Fin.ofNat 5 i.val = (⟨i.val,hi⟩ : Fin 5) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hi]
      have hfj : Fin.ofNat 5 j.val = (⟨j.val,hj⟩ : Fin 5) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hj]
      rw [hfi,hfj]
      exact (hc _ _).mpr ha
    rw [if_neg hj]
    by_cases hi : i.val < 5
    · have had : C.Adj (x ⟨i.val,hi⟩) (g j) := by simpa only [g0 i hi] using ha
      have hLj : g j∈L ⟨i.val,hi⟩ := mem_filter.mpr ⟨gU j (by omega),had⟩
      have f0 (k : Fin 5) (h : g j∈L k) (u : Fin 5) (hu : g j∈L u) : k=u := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdis k u hne) h hu
      by_cases h0 : j.val < 5+a.val
      · have he := f0 _ hLj 0 (gL0 j (by omega) h0)
        have eq0 := congrArg Fin.val he
        change i.val=0 at eq0
        simp [eq0,h0]
      by_cases h1 : j.val < 5+a.val+b.val
      · have he := f0 _ hLj 1 (gL1 j (by omega) h1)
        have eq1 := congrArg Fin.val he
        change i.val=1 at eq1
        simp [eq1,h0,h1]
        omega
      by_cases h2 : j.val < 5+a.val+b.val+c.val
      · have he := f0 _ hLj 2 (gL2 j (by omega) h2)
        have eq2 := congrArg Fin.val he
        change i.val=2 at eq2
        simp [eq2,h0,h1,h2]
        omega
      by_cases h3 : j.val < 5+a.val+b.val+c.val+d.val
      · have he := f0 _ hLj 3 (gL3 j (by omega) h3)
        have eq3 := congrArg Fin.val he
        change i.val=3 at eq3
        simp [eq3,h0,h1,h2,h3]
        omega
      by_cases h4 : j.val < 5+a.val+b.val+c.val+d.val+f.val
      · have he := f0 _ hLj 4 (gL4 j (by omega) h4)
        have eq4 := congrArg Fin.val he
        change i.val=4 at eq4
        simp [eq4,h0,h1,h2,h3,h4]
        omega
      · exact (hres _ (gRm j (by omega)) _ had).elim
    have hji : 5 ≤ j.val := by omega
    have hi3 : 5 ≤ i.val := by omega
    have hiR : 5+a.val+b.val+c.val+d.val+f.val ≤ i.val := by
      by_contra hh
      by_cases h0 : i.val < 5+a.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (gL0 i hi3 h0))))) _ (gU j hji) ha
      by_cases h1 : i.val < 5+a.val+b.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL1 i (by omega) h1))))) _ (gU j hji) ha
      by_cases h2 : i.val < 5+a.val+b.val+c.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL2 i (by omega) h2)))) _ (gU j hji) ha
      by_cases h3 : i.val < 5+a.val+b.val+c.val+d.val
      · exact hleaf _ (mem_union_left _ (mem_union_right _ (gL3 i (by omega) h3))) _ (gU j hji) ha
      exact hleaf _ (mem_union_right _ (gL4 i (by omega) (by omega))) _ (gU j hji) ha
    have hjR : 5+a.val+b.val+c.val+d.val+f.val ≤ j.val := by omega
    have ha' := ha
    rw [gR i hiR,gR j hjR] at ha'
    have hpair := (hord _ _ _ _).mp ha' 
    simp [show i.val≠0 by omega,show i.val≠1 by omega,show i.val≠2 by omega,show i.val≠3 by omega,show i.val≠4 by omega,hiR,hjR,hpair.2.2.2]
    omega
  exact @indexed

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_mem_grid :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∀ (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (h:eligible e a b c d f q) (hq:q.val=(8-a.val-b.val-c.val-d.val-f.val)/2), (a,b,c,d,f)∈grid e := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have mem_grid (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (h:eligible e a b c d f q) (hq:q.val=(8-a.val-b.val-c.val-d.val-f.val)/2):
      (a,b,c,d,f)∈grid e := by
    have hq':qMax a b c d f=q:=by
      apply Fin.ext
      exact (Nat.mod_eq_of_lt (by rw [←hq];exact q.isLt)).trans hq.symm
    unfold grid
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true (hq'.symm ▸ h)⟩
    simp only [List.mem_flatMap,List.mem_range,List.mem_map]
    have hs:=h.1
    refine ⟨a.val,by omega,b.val,by omega,c.val,by omega,d.val,by omega,f.val,by omega,?_⟩
    have ha:Fin.ofNat 9 a.val=a:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt a.isLt]
    have hb:Fin.ofNat 9 b.val=b:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt b.isLt]
    have hc:Fin.ofNat 9 c.val=c:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt c.isLt]
    have hd:Fin.ofNat 9 d.val=d:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt d.isLt]
    have hf:Fin.ofNat 9 f.val=f:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt f.isLt]
    rw [ha,hb,hc,hd,hf]
  exact @mem_grid

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked_easy_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 0).all (fun z=>decide (certCheck 0 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked_easy_0 : ∃ row:Nat→Fin 4→Nat, (grid 0).all (fun z=>decide (certCheck 0 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked_easy_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked_easy_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 1).all (fun z=>decide (certCheck 1 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked_easy_1 : ∃ row:Nat→Fin 4→Nat, (grid 1).all (fun z=>decide (certCheck 1 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(7472,![158910143382452,117168186835892,223842999378689,166372041178292])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked_easy_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked_easy_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 2).all (fun z=>decide (certCheck 2 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked_easy_2 : ∃ row:Nat→Fin 4→Nat, (grid 2).all (fun z=>decide (certCheck 2 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(830,![107233467015828,117217311544321,186190246916384,113599801141908]),(831,![107233467015828,223898341225623,217736457900436,113599801141908]),(839,![107452776678003,221561879217018,217748857180531,116899157977203]),(832,![111777744531975,223928978314784,149213271827625,100514121584791]),(848,![111631512211979,186400695981600,223842590008199,98305959006331]),(840,![218047322825911,119503595254951,223914180020339,25712153615178]),(911,![177675225625698,223893847045218,217327378805762,185068325390178]),(1559,![178774737380433,223898678879313,219526133560321,185210059310673]),(912,![212859504403638,96105205023242,129780107923876,114699580943178]),(920,![177894444073878,96118327816712,129792507203971,117998935812408]),(1560,![213958998336693,130121346007306,111088410260132,97249128749898]),(1568,![178993938006933,130134468800776,111100809540227,100548483619128]),(992,![142563860636283,137123444904961,148888434197761,203760287368998]),(2288,![126071186411883,119526695470082,130128017049602,203970739717653]),(1640,![148061418517083,147711059575051,149230420608001,201844310426896]),(7391,![148783783654308,98412405109668,217163771909028,148853942205348]),(7392,![124898551181988,101921555297448,167569697513760,132360479452068]),(7400,![125117860844163,99585093288843,223644755788064,135659836287363]),(7472,![195340309791858,101917061121138,149218498298896,203829003700338]),(8120,![196439821546593,101921892955233,130535390561312,203970737620833]),(13952,![167475650151348,99580805039028,111679644672948,167612748807348])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked_easy_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked_easy_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 3).all (fun z=>decide (certCheck 3 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked_easy_3 : ∃ row:Nat→Fin 4→Nat, (grid 3).all (fun z=>decide (certCheck 3 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(821,![130612993364868,218190170985348,219175311655200,129444968806788]),(822,![107306749895283,134809444689030,167571046355504,135590714684568]),(823,![107306749895283,181873804407299,219513279751320,218054188573848]),(824,![223928942733104,181873804407299,186263260975664,223928948711984]),(830,![107379764331123,114880884069121,148806853804320,115799378045043]),(902,![142564136416098,148897025053185,130123746066736,150983750137698]),(1550,![143663648170833,147728793956610,111569487348272,151125484058193]),(831,![107233467015828,223898341225623,218328410334211,113599801141908]),(903,![142344556225428,223903172994198,220527165088770,147684376394388]),(1551,![143370785104788,223903207527573,220531193652225,146726313474708]),(832,![111777744531975,184004108182274,149213271827625,99410315513911]),(904,![146962099843846,182904595513859,130522111030441,99547753418790]),(1552,![149161106387717,181942521856259,111839004341417,134732124463125]),(839,![107452776678003,221561879217018,218277638456176,116899157977203]),(983,![160229333758818,220398748385898,221507437085280,169675716048738]),(2279,![161328844530513,219230568661338,221451586781520,169886169380433]),(840,![167628587666250,116020422067066,167632928770980,29011507632183]),(984,![148868190440266,167628749095530,148885397572516,29221959980838]),(2280,![130120926628682,166473671328090,130125299190692,46814144988693]),(848,![186400695981600,186400695981600,148806285607200,149210059333920]),(1064,![167635983866416,167635983866416,130131482591536,130518092194096]),(3008,![148871272016432,148871272016432,111714377613872,111826125300272]),(911,![107452774584963,219220957368963,217061662421507,116899157846403]),(1559,![90960099250563,218057558102403,219191966195971,99448705653123]),(1631,![92059611005298,218062389936498,221390720950530,99590439573618]),(912,![212713241683128,165308114485770,167819343213570,147684376263498]),(1560,![213739470562488,164346040828170,167823371777025,146726313343818]),(1632,![214838964495543,146886998835466,149135971169281,129275861150538]),(920,![177894444073878,134780843393926,130385712989056,117998935812408]),(992,![142710123356793,185220939317865,186323333497440,170775492048678]),(1568,![178993938006933,117197515719557,111702606300032,100548483619128]),(1712,![162501263782533,116042437952117,111646755996272,100758935967783]),(2288,![126217449132393,184065861550425,186267483193680,170985944397333]),(2360,![127316943065448,166482533876056,167584376504656,153535492204053]),(1640,![185591007449973,166597929730635,186210660606210,186592379892000]),(7382,![148828234883988,96213386044308,186336272278064,148207802923668]),(7383,![148783785747348,100748867306643,217198131065673,148853942336148]),(7384,![124971834061443,181598846128184,186336272278064,96077386855593]),(7391,![183968157832323,100748867310723,217301210739843,184038314428803]),(7463,![186167181149298,100748869469298,217305507738738,186237354461298]),(8111,![186172012983393,100753701303393,217306061321313,186379088381793]),(7392,![124898551181988,101921555297448,167569697513760,132360479452068]),(7464,![160009640391588,101926387066023,148886589776176,166445054704548]),(8112,![161035869270948,101926421599398,130332331057712,165486991784868]),(7400,![125117860844163,99585093288843,167571549929760,135659836287363]),(7544,![177894417924978,98421962457723,148892720382256,188436394358898]),(8840,![178993928696673,97253782733163,130407164363312,188646847690593]),(7472,![125117858751123,97244171444883,186263146955040,135659836156563]),(8120,![108625183416723,96080772178323,186396290937360,118209383963283]),(8192,![109724695171458,96085604012418,167842032218896,118351117883778]),(13943,![167562899010468,97381880345508,218083157949348,165303652858788]),(13944,![167475652244388,101917267236003,111718298731338,167612748938148]),(13952,![202660024329363,101917267240083,111817083503763,202797121030803]),(14024,![204859047646338,101917269398658,111821380502658,204996161063298]),(14672,![204863879480433,101922101232753,111821934085233,205137894983793]),(20504,![186253271286708,98550296003508,130126791195828,182898792742068])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked_easy_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked_easy_5 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, (grid 5).all (fun z=>decide (certCheck 5 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked_easy_5 : ∃ row:Nat→Fin 4→Nat, (grid 5).all (fun z=>decide (certCheck 5 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(7382,![146962182600210,152352635254290,186323388862979,151507728099090]),(7383,![201761928418470,153520860898455,220427944243785,96077387336340]),(7384,![106280186655015,205032176911619,205151199635459,147827427685545]),(7391,![97557171893778,221576192816658,217182347170578,146942833800978]),(7463,![114049845204227,220412256621827,218208844481027,130450158266627]),(8111,![148134704551171,219252615386371,220339148255491,115056995408131]),(13943,![164627377850130,218088679180050,221378530271250,98564323018770]),(7392,![219456539370678,101937176913063,167655681081930,148852070497098]),(7464,![221582295540917,119524781667497,149101138264906,133386178407242]),(8112,![221509046215861,154709135865001,130409442755402,115794529164106]),(13944,![220336269468855,172310162384040,111649580368458,97244817001290]),(7400,![184491479040918,99600766280583,186394346211090,201628626733368]),(7544,![170197843669637,116020157821562,167629919308291,204854431336487]),(8840,![152605707952501,167628484850026,148870324242947,204855235594006]),(20504,![133914028036200,184065593122905,130123077208338,203966427973125]),(7472,![95430994718777,117215173485317,186600500216850,200602230210617]),(8120,![97630000144441,152399528727301,186609089037345,202728222244921]),(14024,![135013377593640,186415652864535,167926533833776,204854750101800]),(14672,![170197749617175,185247421759785,149235389809712,204855285924375]),(8192,![176794939758210,184032181203240,167562859671811,188363382024210]),(13952,![142710063695251,147684409913401,186194427666450,153320742869251])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked_easy_5

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_0_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=0)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_0_0 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=0)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(92,![98437642740227,114871797810465,148793964794369,96385588995587]),(93,![99369380184692,221561720550512,217739049996615,88761468266612]),(94,![100636564427280,167571046605569,148793394508289,111057700623495]),(95,![118376956764929,204963497452289,186177359999489,111057968993415]),(96,![118376956764929,204963497452289,186177359999489,118376956768769]),(101,![117202350723858,219261188985618,217160969786371,115150569288978]),(102,![188524186600593,98456884884496,129782415860040,25063074376008]),(103,![23743866314806,222729885594752,217317027329176,99822362370438]),(104,![223928896656944,223928896656944,205135291045379,111058232255640]),(110,![153559126270833,96120466932481,148871278313505,28362429245238]),(111,![154280246535033,220388384195433,217228900738051,29453619373878]),(112,![95285070508560,100747195135126,148890713115465,28972851857206]),(119,![169907944949025,153552754574625,217128201061216,97614199791978]),(120,![167632613153610,167632613153610,148868015332260,123499931528100]),(128,![171006920754465,154720448808225,167631076933665,186399109435425]),(173,![99610163638787,218092957889027,219355696960530,97558383175427]),(174,![188450938324112,133641240126465,111159991312456,6371091626312]),(175,![8350703460645,222734700586113,219511502845080,135006733348997]),(176,![223928915461409,223928915461409,205130997069074,95729509704856]),(182,![153559143023477,148484613640485,149055957476370,98731173488432]),(183,![154366145856377,220405565113097,220385161942290,99822363617072]),(184,![8423651848485,135927540622485,149211478148265,128649349478985]),(191,![119547348128343,218091086164503,218052462946051,185575125239073]),(192,![111850776180496,114855136346881,111744790279171,118037589100336]),(200,![149307196526610,186400696042785,111648116085616,111826655871751]),(254,![135966991602272,147728793956880,130123746066736,10770242352677]),(255,![136890192384617,219216129704537,220522871104530,11861432481317]),(256,![146962100171521,153519709889685,130131117067081,11586823198245]),(263,![172323871523717,221595745788677,221552859063570,183366961547312]),(264,![167925835506945,165308115075600,167815049229330,171020303492385]),(272,![115222337114640,165307591914000,186368503756050,167901754582305]),(335,![152242727688496,135956255742256,221457242878545,166878852165722]),(336,![148868190440266,148868190440266,130125030755236,107286143720356]),(344,![111923771707651,148871272077616,186277165822545,186592908501525]),(416,![153341435058736,137123681540656,148891849408816,167634128904496])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_0_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_0_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=1)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_0_1 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=1)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(821,![219456917952033,221566552266273,217165263770627,220703680062753]),(822,![215058779450193,99584935670912,167554365895169,100552371475608]),(823,![109505773281813,222730145281157,217292633257112,218054188573848]),(824,![135969140777729,204963481727504,186246080332289,205160983126529]),(830,![135966963278673,97248473662217,149081725903905,133915543614753]),(831,![199592434046118,223914499708053,217233194722307,129067017321033]),(832,![113976768049680,100753100715152,149191629587625,88384047921737]),(839,![164627373716358,221578089075573,217198145278832,181843573557303]),(840,![149234171338770,97248471630602,167634122022945,99380251821872]),(848,![149307195459105,186400696000530,167635974438945,149210059333665]),(902,![215131782388578,96807661695842,130317019595536,203975049070098]),(903,![101882130837798,222734985864273,217019198370452,64637988472338]),(904,![97484076724486,184072780722704,130534192714921,135629774202512]),(911,![101955067674918,219259317269013,217061662421507,189680141943078]),(912,![100709328757158,98432806765322,130436484871171,147684376263498]),(920,![98729615106438,134780843393926,130385712989056,200460932499768]),(983,![127243985183253,219230621041173,216649077068642,222735737648673]),(984,![146854533358202,97239076389482,148868819585956,99590704142118]),(992,![147108170130032,97286558921312,148851962591491,183968528087403]),(1064,![167635984200976,167635984200976,130453605139216,185094077952107])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_0_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_0_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=2)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_0_2 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=2)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(1550,![215131814898513,99625095824387,111681153311747,203975051101473]),(1551,![137066502861333,222734969017458,218048816188052,64637990503713]),(1552,![196263744607397,118345545335957,111808504972457,88452230593097]),(1559,![137139439698453,218091086164263,218091766790147,189680677765653]),(1560,![135893684064933,98416968024842,111749084263427,146726313343818]),(1568,![133913970414213,116009151996677,111718311961472,199502869580088]),(1631,![215204846184273,220398741791253,218092454033522,222735737713953]),(1632,![109651736207703,119527064478887,111535086863012,152367260182293]),(1640,![116321817928023,117191593173767,111581845881347,129417777522992]),(1712,![144909086102133,116023362204272,111100541051762,100758935967783])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_0_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_0_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=3)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_0_3 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=3)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(2279,![109651798085928,218062389932328,219238798870787,222735736792338]),(2280,![146854457553572,130096767437642,130088154471332,152367261230613]),(2288,![147108126953987,130096787274032,130135400040707,183079184644443]),(2360,![109724762251608,116571792708482,130136103991682,153535492204053])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_0_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_0_4 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=4)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_0_4 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=4)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(3008,![203845720515587,119526919414787,148870324242947,200495557528067])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_0_4

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_0_5 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=5)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_0_5 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=5)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_0_5

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_0_6 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=6)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_0_6 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=6)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_0_6

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_0_7 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=7)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_0_7 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=7)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_0_7

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_0_8 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=8)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_0_8 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=8)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_0_8

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=1)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_1 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=1)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(6653,![218357406258992,221561988863792,217169559720978,220703678952752]),(6654,![213959285582672,99589499004033,167618789356304,100479358141592]),(6655,![125998447633157,222734690923653,217297212322968,219149420897432]),(6656,![118376954802704,205032184423169,186310503793424,205156671386384]),(6662,![214032271674227,94677357920883,148871278313985,203833315215107]),(6663,![101882096300087,222730170872912,217092178215828,47045802485507]),(6664,![95285070180375,185240978268929,149217299465385,153221958088593]),(6671,![143736660456197,220393751876357,216718065033843,222525285304112]),(6672,![164244587508618,98411330880378,167628916923300,99380251789367]),(6680,![186400696050945,186400696050945,148870710116865,115829425578363]),(6734,![118374809743952,96085074395673,130398618231856,116323359597872]),(6735,![199519152149672,223923340182677,217237223285778,111616548350537]),(6736,![148061611733761,100757915706513,130504779482281,89625008192073]),(6743,![101955048923192,221595745788677,217198564381458,189538376564792]),(6744,![100563064991912,96105205023258,167815048246290,114695285975882]),(6752,![182292490650513,99622970598273,186368501724690,133387251885707]),(6815,![147035188650617,220423011304037,217130247881313,182054009128742]),(6816,![130542456901891,96085339750938,148886589776176,99590704166433]),(6824,![96530640023657,185220670886505,186323332448865,203755992401702]),(6896,![130615480949296,167635983900931,148892720382256,130518092194096]),(7382,![113976833890352,117177389963312,186314800910849,116323358246192]),(7383,![199434594981032,118345617835157,218092054687817,129208729414292]),(7384,![143663548576517,204894773866514,205142343447809,114696085746857]),(7391,![97557171889953,221576192812833,217186642072353,146942834849313]),(7392,![218357028725943,101941740311718,167630095491585,147825556536138]),(7400,![183391968396183,99605329679238,167631679537665,200602112772408]),(7463,![114049845188912,220412256606512,218226024088112,130450162459952]),(7464,![217184251978937,119542766830757,149079863304976,129275844373322]),(7472,![95430994718777,117215173485317,186194427543585,200602230210617]),(7544,![164700288479882,116042437952117,149150418420496,199713305151527]),(8111,![92059612047393,217168926450198,217327819207713,99590439667233]),(8112,![147035138802198,100758184137858,130135688921162,65261030315553]),(8120,![147108059910678,96118327816488,130521953321987,199645288219158]),(8192,![92132576208993,98421940138518,130338377798192,100758936061473]),(8840,![127316882252073,96085604008233,148891799078192,100758935139858])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=2)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_2 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=2)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(13214,![214032319986512,99625096934418,111685449262098,203902037706032]),(13215,![154658671080197,222730405610627,218053395315348,47045805503792]),(13216,![197298563355813,118350090978453,111813084038313,89624739822153]),(13223,![214105351206992,221562141057797,218091917224323,222594004845872]),(13224,![108552241229912,119526543406248,111608066708388,169817712310277]),(13232,![161401761366917,117191593108353,111169529016963,100548483615032]),(13295,![172323793957637,218091069317177,218092320372498,189608183415557]),(13296,![171004773270437,97253568758298,111753112826898,129275844373322]),(13304,![114122826068057,114855131099673,111718747841298,164602147649313]),(13376,![185591015801717,114846021161493,111650414563953,199713305151527]),(13943,![126144471390512,219432105714437,219530851103792,134701797250352]),(13944,![166826330211077,135937975977107,111581146104138,47806284203312]),(13952,![126217452271952,134769711428357,111706809803553,135801575216432]),(14024,![184491437359877,130134451953722,111839398118418,201771816076037]),(14672,![126217418791472,149132350501637,149235389809712,135870292600112])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=3)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_3 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=3)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(19775,![108552286392377,218057826529337,219239084083218,222662722413827]),(19776,![164381950653348,130101313018698,130092733598628,169886432835077]),(19784,![108625267273817,114441488933523,130135567182483,170985944397317]),(19856,![182292497990418,130101619046433,130135953623058,165628715739227]),(20504,![108625233793082,147689367629882,130127372175393,153462477841667])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_4 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=4)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_4 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=4)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[(26336,![204945232204818,119526920524818,148870609455378,200499869272338])]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_4

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_5 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=5)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_5 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=5)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_5

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_6 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=6)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_6 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=6)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_6

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_7 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=7)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_7 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=7)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_7

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked6_8 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=8)).all (fun z=>decide (certCheck 6 row z))=true := by
  intro targetMask pairBit code core need eligible edge decode good Key qMax codeKey grid certCheck
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have checked6_8 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=8)).all (fun z=>decide (certCheck 6 row z))=true := by
    let rs:List (Nat×(Fin 4→Nat)):=[]
    let row (n:Nat):Fin 4→Nat:=((rs.find? (fun p=>p.1==n)).getD (0,fun _=>0)).2
    exact ⟨row,by decide⟩
  exact @checked6_8

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_easy_cover :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  ∀ (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5)
    (h:eligible e a b c d f q) (hq:q.val=(8-a.val-b.val-c.val-d.val-f.val)/2)
    (he:e.val∈([0,1,2,3,5,6]:List Nat)), ∃ n, good m e a b c d f q n := by
  intro targetMask pairBit code core need eligible edge decode good
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  let Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
  let qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
  let codeKey (a b c d f:Fin 9):Nat:=a.val*6561+b.val*729+c.val*81+d.val*9+f.val
  let grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
  let certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Prop:=
    ∀ m:Fin 4,good m e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (row (codeKey z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) m)
  letI inst_certCheck (e:Fin 14) (row:Nat→Fin 4→Nat) (z:Key):Decidable (certCheck e row z):=by unfold certCheck;infer_instance
  have mem_grid : ∀ (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (h:eligible e a b c d f q) (hq:q.val=(8-a.val-b.val-c.val-d.val-f.val)/2), (a,b,c,d,f)∈grid e := @packed_mem_grid
  have checked_easy_0 : ∃ row:Nat→Fin 4→Nat, (grid 0).all (fun z=>decide (certCheck 0 row z))=true := @packed_checked_easy_0
  have checked_easy_1 : ∃ row:Nat→Fin 4→Nat, (grid 1).all (fun z=>decide (certCheck 1 row z))=true := @packed_checked_easy_1
  have checked_easy_2 : ∃ row:Nat→Fin 4→Nat, (grid 2).all (fun z=>decide (certCheck 2 row z))=true := @packed_checked_easy_2
  have checked_easy_3 : ∃ row:Nat→Fin 4→Nat, (grid 3).all (fun z=>decide (certCheck 3 row z))=true := @packed_checked_easy_3
  have checked_easy_5 : ∃ row:Nat→Fin 4→Nat, (grid 5).all (fun z=>decide (certCheck 5 row z))=true := @packed_checked_easy_5
  have checked6_0_0 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=0)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_0_0
  have checked6_0_1 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=1)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_0_1
  have checked6_0_2 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=2)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_0_2
  have checked6_0_3 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=3)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_0_3
  have checked6_0_4 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=4)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_0_4
  have checked6_0_5 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=5)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_0_5
  have checked6_0_6 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=6)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_0_6
  have checked6_0_7 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=7)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_0_7
  have checked6_0_8 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=0 ∧ z.2.1=8)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_0_8
  have checked6_1 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=1)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_1
  have checked6_2 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=2)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_2
  have checked6_3 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=3)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_3
  have checked6_4 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=4)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_4
  have checked6_5 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=5)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_5
  have checked6_6 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=6)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_6
  have checked6_7 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=7)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_7
  have checked6_8 : ∃ row:Nat→Fin 4→Nat, ((grid 6).filter (fun z=>z.1=8)).all (fun z=>decide (certCheck 6 row z))=true := @packed_checked6_8
  have easy_cover (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5)
      (h:eligible e a b c d f q) (hq:q.val=(8-a.val-b.val-c.val-d.val-f.val)/2)
      (he:e.val∈([0,1,2,3,5,6]:List Nat)):∃ n, good m e a b c d f q n := by
    have he' : ∃ row:Nat→Fin 4→Nat, ((grid e).filter (fun z=>z.1=a ∧ z.2.1=b)).all (fun z=>decide (certCheck e row z))=true := by
      fin_cases e
      · obtain ⟨row,hh⟩:=checked_easy_0
        refine ⟨row,List.all_eq_true.mpr ?_⟩
        intro z hz
        exact List.all_eq_true.mp hh z (List.mem_filter.mp hz).1
      · obtain ⟨row,hh⟩:=checked_easy_1
        refine ⟨row,List.all_eq_true.mpr ?_⟩
        intro z hz
        exact List.all_eq_true.mp hh z (List.mem_filter.mp hz).1
      · obtain ⟨row,hh⟩:=checked_easy_2
        refine ⟨row,List.all_eq_true.mpr ?_⟩
        intro z hz
        exact List.all_eq_true.mp hh z (List.mem_filter.mp hz).1
      · obtain ⟨row,hh⟩:=checked_easy_3
        refine ⟨row,List.all_eq_true.mpr ?_⟩
        intro z hz
        exact List.all_eq_true.mp hh z (List.mem_filter.mp hz).1
      · simp at he
      · obtain ⟨row,hh⟩:=checked_easy_5
        refine ⟨row,List.all_eq_true.mpr ?_⟩
        intro z hz
        exact List.all_eq_true.mp hh z (List.mem_filter.mp hz).1
      · fin_cases a
        · fin_cases b
          · exact checked6_0_0
          · exact checked6_0_1
          · exact checked6_0_2
          · exact checked6_0_3
          · exact checked6_0_4
          · exact checked6_0_5
          · exact checked6_0_6
          · exact checked6_0_7
          · exact checked6_0_8
        · obtain ⟨row,hh⟩:=checked6_1
          refine ⟨row,List.all_eq_true.mpr ?_⟩
          intro z hz
          obtain ⟨hm,heq⟩:=List.mem_filter.mp hz
          exact List.all_eq_true.mp hh z (List.mem_filter.mpr ⟨hm,by have h:=of_decide_eq_true heq; exact decide_eq_true h.1⟩)
        · obtain ⟨row,hh⟩:=checked6_2
          refine ⟨row,List.all_eq_true.mpr ?_⟩
          intro z hz
          obtain ⟨hm,heq⟩:=List.mem_filter.mp hz
          exact List.all_eq_true.mp hh z (List.mem_filter.mpr ⟨hm,by have h:=of_decide_eq_true heq; exact decide_eq_true h.1⟩)
        · obtain ⟨row,hh⟩:=checked6_3
          refine ⟨row,List.all_eq_true.mpr ?_⟩
          intro z hz
          obtain ⟨hm,heq⟩:=List.mem_filter.mp hz
          exact List.all_eq_true.mp hh z (List.mem_filter.mpr ⟨hm,by have h:=of_decide_eq_true heq; exact decide_eq_true h.1⟩)
        · obtain ⟨row,hh⟩:=checked6_4
          refine ⟨row,List.all_eq_true.mpr ?_⟩
          intro z hz
          obtain ⟨hm,heq⟩:=List.mem_filter.mp hz
          exact List.all_eq_true.mp hh z (List.mem_filter.mpr ⟨hm,by have h:=of_decide_eq_true heq; exact decide_eq_true h.1⟩)
        · obtain ⟨row,hh⟩:=checked6_5
          refine ⟨row,List.all_eq_true.mpr ?_⟩
          intro z hz
          obtain ⟨hm,heq⟩:=List.mem_filter.mp hz
          exact List.all_eq_true.mp hh z (List.mem_filter.mpr ⟨hm,by have h:=of_decide_eq_true heq; exact decide_eq_true h.1⟩)
        · obtain ⟨row,hh⟩:=checked6_6
          refine ⟨row,List.all_eq_true.mpr ?_⟩
          intro z hz
          obtain ⟨hm,heq⟩:=List.mem_filter.mp hz
          exact List.all_eq_true.mp hh z (List.mem_filter.mpr ⟨hm,by have h:=of_decide_eq_true heq; exact decide_eq_true h.1⟩)
        · obtain ⟨row,hh⟩:=checked6_7
          refine ⟨row,List.all_eq_true.mpr ?_⟩
          intro z hz
          obtain ⟨hm,heq⟩:=List.mem_filter.mp hz
          exact List.all_eq_true.mp hh z (List.mem_filter.mpr ⟨hm,by have h:=of_decide_eq_true heq; exact decide_eq_true h.1⟩)
        · obtain ⟨row,hh⟩:=checked6_8
          refine ⟨row,List.all_eq_true.mpr ?_⟩
          intro z hz
          obtain ⟨hm,heq⟩:=List.mem_filter.mp hz
          exact List.all_eq_true.mp hh z (List.mem_filter.mpr ⟨hm,by have h:=of_decide_eq_true heq; exact decide_eq_true h.1⟩)
      · simp at he
      · simp at he
      · simp at he
      · simp at he
      · simp at he
      · simp at he
      · simp at he

    obtain ⟨row,hr⟩:=he'
    have hm:=mem_grid e a b c d f q h hq
    have hm' : (a,b,c,d,f)∈(grid e).filter (fun z=>z.1=a ∧ z.2.1=b):=List.mem_filter.mpr ⟨hm,by simp⟩
    have hh:=of_decide_eq_true (List.all_eq_true.mp hr _ hm')
    have hq':qMax a b c d f=q:=by
      apply Fin.ext
      exact (Nat.mod_eq_of_lt (by rw [←hq];exact q.isLt)).trans hq.symm
    unfold certCheck at hh
    exact ⟨_,hq' ▸ hh m⟩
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
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  ∀ (m:Fin 4) (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (hS:S.card=10)
    (x:Fin 5 ↪ Fin 23) (e:Fin 14) (he:e.val∈([0,1,2,3,5,6]:List Nat))
    (hB:(((univ:Finset (Fin 23))\S).filter (branch C ((univ:Finset (Fin 23))\S))).card=5)
    (hx:∀ i,x i∉S ∧ branch C ((univ:Finset (Fin 23))\S) (x i))
    (hc:∀ i j,core e i j=true↔C.Adj (x i) (x j)), targetGraph m ⊑ Cᶜ := by
  intro targetMask targetGraph branch pairBit code core
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  let decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
  let good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Prop:=
    Function.Injective (decode n) ∧ ∀ i j:Fin 12,edge e a b c d f q (decode n i) (decode n j)=true→
      (targetMask m).testBit ((min i j).val*12+(max i j).val)=true
  letI inst_good (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5) (n:Nat):Decidable (good m e a b c d f q n):=by unfold good;infer_instance
  have indexed : ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
      (x : Fin 5 ↪ Fin 23) (hx : ∀ i, x i∈T ∧ branch C T (x i))
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
      (e : Fin 14) (hc : ∀ i j : Fin 5, core e i j=true ↔ C.Adj (x i) (x j)), let B := univ.image x
      let U := T\B
      let L := fun i : Fin 5 => U.filter (C.Adj (x i))
      ∃ a b c d f : Fin 9, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧
          ∃ q:Fin 5, eligible e a b c d f q ∧ q.val=(8-a.val-b.val-c.val-d.val-f.val)/2 ∧
          ∃ g : Fin 13 ↪ Fin 23, ∀ i j, C.Adj (g i) (g j) → edge e a b c d f q i j=true := @packed_indexed
  have easy_cover : ∀ (m:Fin 4) (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5)
      (h:eligible e a b c d f q) (hq:q.val=(8-a.val-b.val-c.val-d.val-f.val)/2)
      (he:e.val∈([0,1,2,3,5,6]:List Nat)), ∃ n, good m e a b c d f q n := @packed_easy_cover
  have easy_actual (m:Fin 4) (C:SimpleGraph (Fin 23)) (S:Finset (Fin 23)) (hS:S.card=10)
      (x:Fin 5 ↪ Fin 23) (e:Fin 14) (he:e.val∈([0,1,2,3,5,6]:List Nat))
      (hB:(((univ:Finset (Fin 23))\S).filter (branch C ((univ:Finset (Fin 23))\S))).card=5)
      (hx:∀ i,x i∉S ∧ branch C ((univ:Finset (Fin 23))\S) (x i))
      (hc:∀ i j,core e i j=true↔C.Adj (x i) (x j)):targetGraph m ⊑ Cᶜ := by
    classical
    let T:Finset (Fin 23):=univ\S
    have hT:T.card=13:=by simp [T,card_sdiff_of_subset (subset_univ S),hS]
    have hxT (i:Fin 5):x i∈T∧branch C T (x i):=⟨mem_sdiff.mpr ⟨mem_univ _,(hx i).1⟩,(hx i).2⟩
    have hsub:univ.image x⊆T.filter (branch C T):=by
      intro v hv
      obtain ⟨i,_,rfl⟩:=mem_image.mp hv
      exact mem_filter.mpr (hxT i)
    have hcard:(univ.image x).card=5:=by simp [card_image_of_injective _ x.injective]
    have heq:univ.image x=T.filter (branch C T):=eq_of_subset_of_card_le hsub (by rw [hcard]; exact hB.le)
    have hn:∀ w∈T,(∀ i,w≠x i)→¬branch C T w:=by
      intro w hw hne hb
      have hm:w∈univ.image x:=heq.symm ▸ mem_filter.mpr ⟨hw,hb⟩
      obtain ⟨i,_,hi⟩:=mem_image.mp hm
      exact hne i hi.symm
    obtain ⟨a,b,c,d,f,_,_,_,_,_,q,hel,hq,g,hg⟩:=indexed C T hT x hxT hn e hc
    obtain ⟨n,hn⟩:=easy_cover m e a b c d f q hel hq he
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
  let c (i j : Fin 5) := (Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)).val
  C.CliqueFree 3 →
  (∀ S : Finset (Fin 23), C.IsIndepSet (S:Set (Fin 23))→S.card≤10) →
  (∃ S, I S ∧ ∀ x y, x∉S→y∉S→x≠y→
    ¬((d S x≤3∧d S y≤4)∨(d S y≤3∧d S x≤4)∨(¬C.Adj x y∧
      ((min (d S x) (d S y)=j S x y∧max (d S x) (d S y)≤5)∨
       (d S x=4∧d S y=4∧3≤j S x y))))) →
  (∀ S:Finset (Fin 23), S.card=10→C.IsIndepSet (S:Set (Fin 23))→5≤(B S).card) →
  (∃ S,I S∧(B S).card=5) →
  (∀ S:Finset (Fin 23),S.card=10→C.IsIndepSet (S:Set (Fin 23))→(B S).card=5→
    ∀ (x:Fin 5 ↪ Fin 23) (e:Fin 14),e.val∈([0,1,2,3,5,6]:List Nat)→
    (∀ i,x i∉S∧2≤((T S).filter (C.Adj (x i))).card)→
    (∀ i j,(if i=j then false else ((![0,1,3,7,15,20,21,28,29,54,58,62,126,220]:Fin 14→Nat) e).testBit (c i j))=true↔C.Adj (x i) (x j))→False) →
  ¬(∃ S,I S∧(B S).card=5∧10≤∑ v∈B S,((B S).filter (C.Adj v)).card) →
    (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

def H2 : Prop :=
  ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23),
  let T (S : Finset (Fin 23)) := univ\S
  let B (S : Finset (Fin 23)) := (T S).filter (fun a=>2≤((T S).filter (C.Adj a)).card)
  let d (S : Finset (Fin 23)) (x : Fin 23) := (S.filter (C.Adj x)).card
  let j (S : Finset (Fin 23)) (x y : Fin 23) := (S.filter (fun u=>C.Adj x u∧C.Adj y u)).card
  let I (S : Finset (Fin 23)) := S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23))
  let c (i j : Fin 5) := (Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)).val
  C.CliqueFree 3 →
  (∀ S : Finset (Fin 23), C.IsIndepSet (S:Set (Fin 23))→S.card≤10) →
  (∃ S, I S ∧ ∀ x y, x∉S→y∉S→x≠y→
    ¬((d S x≤3∧d S y≤4)∨(d S y≤3∧d S x≤4)∨(¬C.Adj x y∧
      ((min (d S x) (d S y)=j S x y∧max (d S x) (d S y)≤5)∨
       (d S x=4∧d S y=4∧3≤j S x y))))) →
  (∀ S:Finset (Fin 23), S.card=10→C.IsIndepSet (S:Set (Fin 23))→5≤(B S).card) →
  (∃ S,I S∧(B S).card=5) →
  (∀ S:Finset (Fin 23),S.card=10→C.IsIndepSet (S:Set (Fin 23))→(B S).card=5→
    ∀ (x:Fin 5 ↪ Fin 23) (e:Fin 14),e.val∈([0,1,2,3,5,6]:List Nat)→
    (∀ i,x i∉S∧2≤((T S).filter (C.Adj (x i))).card)→
    (∀ i j,(if i=j then false else ((![0,1,3,7,15,20,21,28,29,54,58,62,126,220]:Fin 14→Nat) e).testBit (c i j))=true↔C.Adj (x i) (x j))→False) →
  (∃ S,I S∧(B S).card=5∧10≤∑ v∈B S,((B S).filter (C.Adj v)).card) →
    (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  classical
  intro h1 h2 m C ht ha hgate hmin hex
  by_contra hno
  have hneasy : (∀ (S:Finset (Fin 23)), S.card=10→C.IsIndepSet (S:Set (Fin 23))→
      (let T:=(univ:Finset (Fin 23))\S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=5)→
      ∀ (x:Fin 5 ↪ Fin 23) (e:Fin 14), e.val∈([0,1,2,3,5,6]:List Nat) →
        (∀ i,x i∉S ∧ 2≤(((univ:Finset (Fin 23))\S).filter (C.Adj (x i))).card) →
        (∀ i j,(if i=j then false else ((![0,1,3,7,15,20,21,28,29,54,58,62,126,220]:Fin 14→Nat) e).testBit
          (Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)).val)=true ↔ C.Adj (x i) (x j)) → False) := by
    intro S hS hI hB x e he hx hc
    let T:=(univ:Finset (Fin 23))\S
    have hEq: T.filter (branch C T)=T.filter (fun a=>2≤(T.filter (C.Adj a)).card):=by
      rw [←OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1.branch_count_eq C T]
      try (ext u; simp [branch])
    have hB':(T.filter (branch C T)).card=5:=by rw [hEq];exact hB
    have hx' (i:Fin 5):x i∉S∧branch C T (x i):=by
      refine ⟨(hx i).1,?_⟩
      have hm:x i∈T.filter (fun a=>2≤(T.filter (C.Adj a)).card):=mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(hx i).1⟩,(hx i).2⟩
      rw [←hEq] at hm
      exact (mem_filter.mp hm).2
    exact hno (packed_easy_actual m C S hS x e he hB' hx' hc)
  obtain ⟨W,hW,hWI,hWG⟩:=hgate
  obtain ⟨V,hV,hVI,hVB⟩:=hex
  by_cases h: (∃ S:Finset (Fin 23), (S.card=10 ∧ C.IsIndepSet (S:Set (Fin 23))) ∧
      (let T:=(univ:Finset (Fin 23))\S; let B:=T.filter (fun a=>2≤(T.filter (C.Adj a)).card)
       B.card=5 ∧ 10≤∑ v∈B,(B.filter (C.Adj v)).card))
  · exact hno (h2 m C ht ha ⟨W,⟨hW,hWI⟩,hWG⟩ hmin ⟨V,⟨hV,hVI⟩,hVB⟩ hneasy h)
  · exact hno (h1 m C ht ha ⟨W,⟨hW,hWI⟩,hWG⟩ hmin ⟨V,⟨hV,hVI⟩,hVB⟩ hneasy h)
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

