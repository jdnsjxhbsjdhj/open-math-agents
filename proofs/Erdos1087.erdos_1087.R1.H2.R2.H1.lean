import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R2

open Erdos1087
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R1_H2_R2.H1 := by
  intro S hS hr
  unfold HasRepeatedDistance distinctDistances at hr
  rw [← Sym2.card_image_offDiag] at hr
  let length : Sym2 ℝ² → ℝ := Sym2.lift ⟨dist, dist_comm⟩
  have maps : Set.MapsTo length ↑(S.offDiag.image (Function.uncurry Sym2.mk))
      ↑(distanceSet S) := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  obtain ⟨e, he, f, hf, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hr maps
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨⟨c,d⟩, hcd, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hab
  obtain ⟨hc,hd,hcd⟩ := Finset.mem_offDiag.mp hcd
  change dist a b = dist c d at heq
  change Sym2.mk a b ≠ Sym2.mk c d at hne
  rw [Ne, Sym2.eq_iff] at hne
  have cover (x y z w : ℝ²) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
      (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w)
      (zw : z ≠ w) : S = {x,y,z,w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hx, hy, hz, hw]
    · simp [hS, Finset.card_insert_of_notMem, xy, xz, xw, yz, yw, zw]
  by_contra bad
  have shared (x y z : ℝ²) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (xy : x ≠ y) (xz : x ≠ z) (eq : dist x y = dist x z) : y = z := by
    by_contra yz
    have lt : ({x,y,z} : Finset ℝ²).card < S.card := by
      simp [hS, Finset.card_insert_of_notMem, xy, xz, yz]
    obtain ⟨w, hw, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨wx, wy, wz⟩ := hn
    exact bad ⟨x,y,z,w,cover x y z w hx hy hz hw xy xz (Ne.symm wx) yz (Ne.symm wy) (Ne.symm wz),
      xy,xz,(Ne.symm wx),yz,(Ne.symm wy),(Ne.symm wz),Or.inl eq⟩
  by_cases ac : a = c
  · subst c
    exact hne (.inl ⟨rfl, shared a b d ha hb hd hab hcd heq⟩)
  by_cases ad : a = d
  · subst d
    exact hne (.inr ⟨rfl, shared a b c ha hb hc hab ac (heq.trans (dist_comm _ _))⟩)
  by_cases bc : b = c
  · subst c
    exact hne (.inr ⟨shared b a d hb ha hd hab.symm hcd ((dist_comm _ _).trans heq), rfl⟩)
  by_cases bd : b = d
  · subst d
    exact hne (.inl ⟨shared b a c hb ha hc hab.symm bc
      ((dist_comm _ _).trans (heq.trans (dist_comm _ _))), rfl⟩)
  exact bad ⟨a,b,c,d,cover a b c d ha hb hc hd hab ac ad bc bd hcd,
    hab,ac,ad,bc,bd,hcd,Or.inr heq⟩
