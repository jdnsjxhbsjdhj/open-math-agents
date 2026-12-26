import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1
import Mathlib

-- Step mo-196319.R1.H4.R1.H3.R1.H2: hypothesis H2 of reduction mo-196319.R1.H4.R1.H3.R1
-- Credit: @tanaeem-moosa

private lemma ten_color_of_three_non_edges
    (F : Finset (OMA.S_mo_196319.Space 9)) (hF13 : F.card = 13)
    {a1 b1 a2 b2 a3 b3 : OMA.S_mo_196319.Space 9}
    (ha1 : a1 ∈ F) (hb1 : b1 ∈ F) (ha2 : a2 ∈ F) (hb2 : b2 ∈ F) (ha3 : a3 ∈ F) (hb3 : b3 ∈ F)
    (h1 : dist a1 b1 ≠ 1) (h2 : dist a2 b2 ≠ 1) (h3 : dist a3 b3 ≠ 1)
    (hdisj : ({a1, b1, a2, b2, a3, b3} : Finset _).card = 6) :
    ∃ c : OMA.S_mo_196319.Space 9 → Fin 10,
      ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y := by
  classical
  let S : Finset (OMA.S_mo_196319.Space 9) := {a1, b1, a2, b2, a3, b3}
  have hSF : S ⊆ F := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  let R : Finset (OMA.S_mo_196319.Space 9) := F \ S
  have hRcard : Fintype.card R = 7 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hSF, hF13, hdisj]
  let eR : R ≃ Fin 7 := Fintype.equivFinOfCardEq hRcard
  refine ⟨fun x =>
    if x = a1 ∨ x = b1 then ⟨0, by omega⟩
    else if x = a2 ∨ x = b2 then ⟨1, by omega⟩
    else if x = a3 ∨ x = b3 then ⟨2, by omega⟩
    else if hx : x ∈ R then ⟨3 + (eR ⟨x, hx⟩).1, by omega⟩
    else ⟨0, by omega⟩, ?_⟩
  intro x hxF y hyF hxy
  have hne_xy : x ≠ y := by
    intro h
    rw [h, dist_self] at hxy
    norm_num at hxy
  by_cases hx1 : x = a1 ∨ x = b1 <;> by_cases hy1 : y = a1 ∨ y = b1
  · rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
    · exact False.elim (hne_xy rfl)
    · exact False.elim (h1 hxy)
    · exact False.elim (h1 (by rwa [dist_comm]))
    · exact False.elim (hne_xy rfl)
  · simp only [if_pos hx1, if_neg hy1]
    by_cases hy2 : y = a2 ∨ y = b2
    · simp only [if_pos hy2]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
    · by_cases hy3 : y = a3 ∨ y = b3
      · simp only [if_neg hy2, if_pos hy3]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
      · have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyF, by
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h | h | h)
          · exact hy1 (Or.inl h)
          · exact hy1 (Or.inr h)
          · exact hy2 (Or.inl h)
          · exact hy2 (Or.inr h)
          · exact hy3 (Or.inl h)
          · exact hy3 (Or.inr h)⟩
        simp only [if_neg hy2, if_neg hy3, dif_pos hyR]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
  · simp only [if_neg hx1, if_pos hy1]
    by_cases hx2 : x = a2 ∨ x = b2
    · simp only [if_pos hx2]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
    · by_cases hx3 : x = a3 ∨ x = b3
      · simp only [if_neg hx2, if_pos hx3]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxF, by
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h | h | h)
          · exact hx1 (Or.inl h)
          · exact hx1 (Or.inr h)
          · exact hx2 (Or.inl h)
          · exact hx2 (Or.inr h)
          · exact hx3 (Or.inl h)
          · exact hx3 (Or.inr h)⟩
        simp only [if_neg hx2, if_neg hx3, dif_pos hxR]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
  · simp only [if_neg hx1, if_neg hy1]
    by_cases hx2 : x = a2 ∨ x = b2 <;> by_cases hy2 : y = a2 ∨ y = b2
    · rcases hx2 with hxa2 | hxb2 <;> rcases hy2 with hya2 | hyb2
      · exact False.elim (hne_xy (hxa2.trans hya2.symm))
      · rw [hxa2, hyb2] at hxy; exact False.elim (h2 hxy)
      · rw [hxb2, hya2, dist_comm] at hxy; exact False.elim (h2 hxy)
      · exact False.elim (hne_xy (hxb2.trans hyb2.symm))
    · simp only [if_pos hx2, if_neg hy2]
      by_cases hy3 : y = a3 ∨ y = b3
      · simp only [if_pos hy3]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
      · have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyF, by
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h | h | h)
          · exact hy1 (Or.inl h)
          · exact hy1 (Or.inr h)
          · exact hy2 (Or.inl h)
          · exact hy2 (Or.inr h)
          · exact hy3 (Or.inl h)
          · exact hy3 (Or.inr h)⟩
        simp only [if_neg hy3, dif_pos hyR]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
    · simp only [if_neg hx2, if_pos hy2]
      by_cases hx3 : x = a3 ∨ x = b3
      · simp only [if_pos hx3]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxF, by
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h | h | h)
          · exact hx1 (Or.inl h)
          · exact hx1 (Or.inr h)
          · exact hx2 (Or.inl h)
          · exact hx2 (Or.inr h)
          · exact hx3 (Or.inl h)
          · exact hx3 (Or.inr h)⟩
        simp only [if_neg hx3, dif_pos hxR]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
    · simp only [if_neg hx2, if_neg hy2]
      by_cases hx3 : x = a3 ∨ x = b3 <;> by_cases hy3 : y = a3 ∨ y = b3
      · rcases hx3 with hxa3 | hxb3 <;> rcases hy3 with hya3 | hyb3
        · exact False.elim (hne_xy (hxa3.trans hya3.symm))
        · rw [hxa3, hyb3] at hxy; exact False.elim (h3 hxy)
        · rw [hxb3, hya3, dist_comm] at hxy; exact False.elim (h3 hxy)
        · exact False.elim (hne_xy (hxb3.trans hyb3.symm))
      · have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyF, by
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h | h | h)
          · exact hy1 (Or.inl h)
          · exact hy1 (Or.inr h)
          · exact hy2 (Or.inl h)
          · exact hy2 (Or.inr h)
          · exact hy3 (Or.inl h)
          · exact hy3 (Or.inr h)⟩
        simp only [if_pos hx3, if_neg hy3, dif_pos hyR]
        intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxF, by
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h | h | h)
          · exact hx1 (Or.inl h)
          · exact hx1 (Or.inr h)
          · exact hx2 (Or.inl h)
          · exact hx2 (Or.inr h)
          · exact hx3 (Or.inl h)
          · exact hx3 (Or.inr h)⟩
        simp only [if_neg hx3, if_pos hy3, dif_pos hxR]
        intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxF, by
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h | h | h)
          · exact hx1 (Or.inl h)
          · exact hx1 (Or.inr h)
          · exact hx2 (Or.inl h)
          · exact hx2 (Or.inr h)
          · exact hx3 (Or.inl h)
          · exact hx3 (Or.inr h)⟩
        have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyF, by
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h | h | h)
          · exact hy1 (Or.inl h)
          · exact hy1 (Or.inr h)
          · exact hy2 (Or.inl h)
          · exact hy2 (Or.inr h)
          · exact hy3 (Or.inl h)
          · exact hy3 (Or.inr h)⟩
        simp only [if_neg hx3, if_neg hy3, dif_pos hxR, dif_pos hyR]
        intro heq
        have hval : (eR ⟨x, hxR⟩).1 = (eR ⟨y, hyR⟩).1 := by
          have h := congrArg Fin.val heq; simp only at h; omega
        have hsub : (⟨x, hxR⟩ : R) = ⟨y, hyR⟩ := eR.injective (Fin.ext hval)
        exact hne_xy (congrArg Subtype.val hsub)

private lemma ten_color_of_tri_and_pair
    (F : Finset (OMA.S_mo_196319.Space 9)) (hF13 : F.card = 13)
    {a b c d e : OMA.S_mo_196319.Space 9}
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F) (he : e ∈ F)
    (hab : dist a b ≠ 1) (hac : dist a c ≠ 1) (hbc : dist b c ≠ 1) (hde : dist d e ≠ 1)
    (hcard5 : ({a, b, c, d, e} : Finset _).card = 5) :
    ∃ col : OMA.S_mo_196319.Space 9 → Fin 10,
      ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → col x ≠ col y := by
  classical
  let S : Finset (OMA.S_mo_196319.Space 9) := {a, b, c, d, e}
  have hSF : S ⊆ F := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  let R : Finset (OMA.S_mo_196319.Space 9) := F \ S
  have hRcard : Fintype.card R = 8 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hSF, hF13, hcard5]
  let eR : R ≃ Fin 8 := Fintype.equivFinOfCardEq hRcard
  refine ⟨fun x =>
    if x = a ∨ x = b ∨ x = c then ⟨0, by omega⟩
    else if x = d ∨ x = e then ⟨1, by omega⟩
    else if hx : x ∈ R then ⟨2 + (eR ⟨x, hx⟩).1, by omega⟩
    else ⟨0, by omega⟩, ?_⟩
  intro x hxF y hyF hxy
  have hne_xy : x ≠ y := by
    intro h
    rw [h, dist_self] at hxy
    norm_num at hxy
  by_cases hx1 : x = a ∨ x = b ∨ x = c <;> by_cases hy1 : y = a ∨ y = b ∨ y = c
  · rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
    · exact False.elim (hne_xy rfl)
    · exact False.elim (hab hxy)
    · exact False.elim (hac hxy)
    · exact False.elim (hab (by rwa [dist_comm]))
    · exact False.elim (hne_xy rfl)
    · exact False.elim (hbc hxy)
    · exact False.elim (hac (by rwa [dist_comm]))
    · exact False.elim (hbc (by rwa [dist_comm]))
    · exact False.elim (hne_xy rfl)
  · simp only [if_pos hx1, if_neg hy1]
    by_cases hy2 : y = d ∨ y = e
    · simp only [if_pos hy2]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
    · have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyF, by
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h | h)
        · exact hy1 (Or.inl h)
        · exact hy1 (Or.inr (Or.inl h))
        · exact hy1 (Or.inr (Or.inr h))
        · exact hy2 (Or.inl h)
        · exact hy2 (Or.inr h)⟩
      simp only [if_neg hy2, dif_pos hyR]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
  · simp only [if_neg hx1, if_pos hy1]
    by_cases hx2 : x = d ∨ x = e
    · simp only [if_pos hx2]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
    · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxF, by
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h | h)
        · exact hx1 (Or.inl h)
        · exact hx1 (Or.inr (Or.inl h))
        · exact hx1 (Or.inr (Or.inr h))
        · exact hx2 (Or.inl h)
        · exact hx2 (Or.inr h)⟩
      simp only [if_neg hx2, dif_pos hxR]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
  · simp only [if_neg hx1, if_neg hy1]
    by_cases hx2 : x = d ∨ x = e <;> by_cases hy2 : y = d ∨ y = e
    · rcases hx2 with hxd | hxe <;> rcases hy2 with hyd | hye
      · exact False.elim (hne_xy (hxd.trans hyd.symm))
      · rw [hxd, hye] at hxy; exact False.elim (hde hxy)
      · rw [hxe, hyd, dist_comm] at hxy; exact False.elim (hde hxy)
      · exact False.elim (hne_xy (hxe.trans hye.symm))
    · have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyF, by
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h | h)
        · exact hy1 (Or.inl h)
        · exact hy1 (Or.inr (Or.inl h))
        · exact hy1 (Or.inr (Or.inr h))
        · exact hy2 (Or.inl h)
        · exact hy2 (Or.inr h)⟩
      simp only [if_pos hx2, if_neg hy2, dif_pos hyR]
      intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
    · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxF, by
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h | h)
        · exact hx1 (Or.inl h)
        · exact hx1 (Or.inr (Or.inl h))
        · exact hx1 (Or.inr (Or.inr h))
        · exact hx2 (Or.inl h)
        · exact hx2 (Or.inr h)⟩
      simp only [if_neg hx2, if_pos hy2, dif_pos hxR]
      intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
    · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxF, by
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h | h)
        · exact hx1 (Or.inl h)
        · exact hx1 (Or.inr (Or.inl h))
        · exact hx1 (Or.inr (Or.inr h))
        · exact hx2 (Or.inl h)
        · exact hx2 (Or.inr h)⟩
      have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyF, by
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h | h)
        · exact hy1 (Or.inl h)
        · exact hy1 (Or.inr (Or.inl h))
        · exact hy1 (Or.inr (Or.inr h))
        · exact hy2 (Or.inl h)
        · exact hy2 (Or.inr h)⟩
      simp only [if_neg hx2, if_neg hy2, dif_pos hxR, dif_pos hyR]
      intro heq
      have hval : (eR ⟨x, hxR⟩).1 = (eR ⟨y, hyR⟩).1 := by
        have h := congrArg Fin.val heq; simp only at h; omega
      have hsub : (⟨x, hxR⟩ : R) = ⟨y, hyR⟩ := eR.injective (Fin.ext hval)
      exact hne_xy (congrArg Subtype.val hsub)

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1.H2 := by
  intro F hcard11 hcard13 hdeg hndom hω hnotcol
  classical
  let Nc : OMA.S_mo_196319.Space 9 → Finset (OMA.S_mo_196319.Space 9) :=
    fun x => F.filter (fun y => y ≠ x ∧ dist x y ≠ 1)
  have hNc_le : ∀ x ∈ F, (Nc x).card ≤ F.card - 11 := by
    intro x hx
    let A := F.filter (fun y => dist x y = 1)
    let B := Nc x
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro y hyA hyB
      exact (Finset.mem_filter.mp hyB).2.2 (Finset.mem_filter.mp hyA).2
    have hxA : x ∉ A := by
      intro h
      have := (Finset.mem_filter.mp h).2
      rw [dist_self] at this
      norm_num at this
    have hxB : x ∉ B := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hunion : insert x (A ∪ B) = F := by
      ext y
      simp only [Finset.mem_insert, Finset.mem_union, A, B, Nc, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hyF, _⟩ | ⟨hyF, _⟩) <;> assumption
      · intro hyF
        by_cases hyx : y = x
        · exact Or.inl hyx
        · by_cases hd : dist x y = 1
          · exact Or.inr (Or.inl ⟨hyF, hd⟩)
          · exact Or.inr (Or.inr ⟨hyF, hyx, hd⟩)
    have hcard_eq : F.card = 1 + A.card + B.card := by
      rw [← hunion, Finset.card_insert_of_notMem (by simp [hxA, hxB]),
        Finset.card_union_of_disjoint hdisj]
      omega
    have hA10 : 10 ≤ A.card := hdeg x hx
    change B.card ≤ F.card - 11
    omega
  have hNc_ne_one : ∀ x ∈ F, (Nc x).card ≠ 1 := by
    intro x hx h1
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
    have ha_mem : a ∈ Nc x := ha_eq ▸ Finset.mem_singleton_self a
    have haF : a ∈ F := (Finset.mem_filter.mp ha_mem).1
    have hax : a ≠ x := (Finset.mem_filter.mp ha_mem).2.1
    have hdist_xa : dist x a ≠ 1 := (Finset.mem_filter.mp ha_mem).2.2
    refine hndom a haF x hx hax ?_
    intro z hzF haz
    have hzx : z ≠ x := by
      intro h
      rw [h, dist_comm] at haz
      exact hdist_xa haz
    have hza : z ≠ a := by
      intro h
      rw [h, dist_self] at haz
      norm_num at haz
    by_contra hxz
    have hz_mem : z ∈ Nc x := Finset.mem_filter.mpr ⟨hzF, hzx, hxz⟩
    rw [ha_eq, Finset.mem_singleton] at hz_mem
    exact hza hz_mem
  have hF13 : F.card = 13 := by
    by_contra hne13
    have hle12 : F.card ≤ 12 := by omega
    have hclique : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → dist x y = 1 := by
      intro x hx y hy hxy
      have h0 : (Nc x).card = 0 := by
        have hle := hNc_le x hx
        have hne1 := hNc_ne_one x hx
        omega
      by_contra hne
      have hym : y ∈ Nc x := Finset.mem_filter.mpr ⟨hy, hxy.symm, hne⟩
      have hpos : 0 < (Nc x).card := Finset.card_pos.mpr ⟨y, hym⟩
      omega
    have hle10 := hω F Finset.Subset.rfl hclique
    omega
  have hNc_zero_or_two : ∀ x ∈ F, (Nc x).card = 0 ∨ (Nc x).card = 2 := by
    intro x hx
    have hle := hNc_le x hx
    have hne1 := hNc_ne_one x hx
    omega
  let I : Finset (OMA.S_mo_196319.Space 9) := F.filter (fun x => (Nc x).card = 0)
  let U : Finset (OMA.S_mo_196319.Space 9) := F \ I
  have hI_sub : I ⊆ F := Finset.filter_subset _ F
  have hU_sub : U ⊆ F := Finset.sdiff_subset
  have hI_adj : ∀ x ∈ I, ∀ y ∈ F, x ≠ y → dist x y = 1 := by
    intro x hxI y hyF hxy
    have hxF : x ∈ F := (Finset.mem_filter.mp hxI).1
    have h0 : (Nc x).card = 0 := (Finset.mem_filter.mp hxI).2
    by_contra hne
    have hym : y ∈ Nc x := Finset.mem_filter.mpr ⟨hyF, hxy.symm, hne⟩
    have hpos : 0 < (Nc x).card := Finset.card_pos.mpr ⟨y, hym⟩
    omega
  have hU_deg2 : ∀ x ∈ U, (Nc x).card = 2 := by
    intro x hxU
    have hxF : x ∈ F := (Finset.mem_sdiff.mp hxU).1
    have hxnotI : x ∉ I := (Finset.mem_sdiff.mp hxU).2
    rcases hNc_zero_or_two x hxF with h0 | h2
    · exact False.elim (hxnotI (Finset.mem_filter.mpr ⟨hxF, h0⟩))
    · exact h2
  have hNc_in_U : ∀ x ∈ U, ∀ y ∈ Nc x, y ∈ U := by
    intro x hxU y hy
    have hxF : x ∈ F := (Finset.mem_sdiff.mp hxU).1
    have hyF : y ∈ F := (Finset.mem_filter.mp hy).1
    have hyx : y ≠ x := (Finset.mem_filter.mp hy).2.1
    have hdist : dist x y ≠ 1 := (Finset.mem_filter.mp hy).2.2
    refine Finset.mem_sdiff.mpr ⟨hyF, fun hyI => ?_⟩
    exact hdist (by rw [dist_comm]; exact hI_adj y hyI x hxF hyx)
  have hno_tri : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
      a ≠ b → a ≠ c → b ≠ c → dist a b ≠ 1 → dist a c ≠ 1 → dist b c ≠ 1 → False := by
    intro a ha b hb c hc hab hac hbc hdab hdac hdbc
    have hNca : Nc a = {b, c} := by
      have hsub : ({b, c} : Finset _) ⊆ Nc a := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hb, hab.symm, hdab⟩
        · exact Finset.mem_filter.mpr ⟨hc, hac.symm, hdac⟩
      have hcard2 : ({b, c} : Finset _).card = 2 := Finset.card_pair hbc
      have hle2 : (Nc a).card ≤ 2 := by have := hNc_le a ha; omega
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    let R : Finset (OMA.S_mo_196319.Space 9) := F \ {a, b, c}
    have hsub3 : ({a, b, c} : Finset _) ⊆ F := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a, b, c} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hRcard : R.card = 10 := by
      rw [Finset.card_sdiff_of_subset hsub3, hF13, hcard3]
    by_cases hRcl : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y = 1
    · have haR : a ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
      have h11 : (insert a R).card = 11 := by rw [Finset.card_insert_of_notMem haR, hRcard]
      have h11_sub : insert a R ⊆ F := Finset.insert_subset ha Finset.sdiff_subset
      have h11_cl : ∀ x ∈ insert a R, ∀ y ∈ insert a R, x ≠ y → dist x y = 1 := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxa | hxR <;>
          rcases Finset.mem_insert.mp hy with hya | hyR
        · exact False.elim (hxy (hxa.trans hya.symm))
        · have hyF : y ∈ F := (Finset.mem_sdiff.mp hyR).1
          have hynot : y ∉ ({a, b, c} : Finset _) := (Finset.mem_sdiff.mp hyR).2
          by_contra hne
          have hym : y ∈ Nc a := Finset.mem_filter.mpr ⟨hyF, (hxa ▸ hxy).symm, hxa ▸ hne⟩
          rw [hNca] at hym
          simp only [Finset.mem_insert, Finset.mem_singleton] at hym hynot
          rcases hym with rfl | rfl <;> exact hynot (by simp)
        · have hxF : x ∈ F := (Finset.mem_sdiff.mp hxR).1
          have hxnot : x ∉ ({a, b, c} : Finset _) := (Finset.mem_sdiff.mp hxR).2
          by_contra hne
          have hxm : x ∈ Nc a := Finset.mem_filter.mpr ⟨hxF, hya ▸ hxy, by rw [dist_comm]; exact hya ▸ hne⟩
          rw [hNca] at hxm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxm hxnot
          rcases hxm with rfl | rfl <;> exact hxnot (by simp)
        · exact hRcl x hxR y hyR hxy
      have hle10 := hω (insert a R) h11_sub h11_cl
      omega
    · push_neg at hRcl
      obtain ⟨d, hdR, e, heR, hde, hdde⟩ := hRcl
      have hdF : d ∈ F := (Finset.mem_sdiff.mp hdR).1
      have heF : e ∈ F := (Finset.mem_sdiff.mp heR).1
      have hdnot : d ∉ ({a, b, c} : Finset _) := (Finset.mem_sdiff.mp hdR).2
      have henot : e ∉ ({a, b, c} : Finset _) := (Finset.mem_sdiff.mp heR).2
      have hcard5 : ({a, b, c, d, e} : Finset _).card = 5 := by
        have h1 : ({a, b, c, d, e} : Finset _) = insert d (insert e ({a, b, c} : Finset _)) := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_assoc, or_left_comm, or_comm]
        rw [h1, Finset.card_insert_of_notMem (by simp [hde, hdnot]),
          Finset.card_insert_of_notMem henot, hcard3]
      exact hnotcol (ten_color_of_tri_and_pair F hF13 ha hb hc hdF heF hdab hdac hdbc hdde hcard5)
  have hUne : U.Nonempty := by
    by_contra hUemp
    rw [Finset.not_nonempty_iff_eq_empty] at hUemp
    have hIF : I = F := by
      have := Finset.sdiff_eq_empty_iff_subset.mp hUemp
      exact Finset.Subset.antisymm hI_sub this
    have hcl : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → dist x y = 1 :=
      fun x hx y hy hxy => hI_adj x (hIF ▸ hx) y hy hxy
    have := hω F Finset.Subset.rfl hcl
    omega
  obtain ⟨a, haU⟩ := hUne
  have haF : a ∈ F := (Finset.mem_sdiff.mp haU).1
  obtain ⟨b, c, hbc, hNca⟩ := Finset.card_eq_two.mp (hU_deg2 a haU)
  have hb_in : b ∈ Nc a := hNca ▸ by simp
  have hc_in : c ∈ Nc a := hNca ▸ by simp
  have hbU : b ∈ U := hNc_in_U a haU b hb_in
  have hcU : c ∈ U := hNc_in_U a haU c hc_in
  have hbF : b ∈ F := (Finset.mem_sdiff.mp hbU).1
  have hcF : c ∈ F := (Finset.mem_sdiff.mp hcU).1
  have hab : a ≠ b := (Finset.mem_filter.mp hb_in).2.1.symm
  have hac : a ≠ c := (Finset.mem_filter.mp hc_in).2.1.symm
  have hdab : dist a b ≠ 1 := (Finset.mem_filter.mp hb_in).2.2
  have hdac : dist a c ≠ 1 := (Finset.mem_filter.mp hc_in).2.2
  have hdbc_eq : dist b c = 1 := by
    by_contra hne
    exact hno_tri a haF b hbF c hcF hab hac hbc hdab hdac hne
  have ha_in_Ncb : a ∈ Nc b := Finset.mem_filter.mpr ⟨haF, hab, by rwa [dist_comm]⟩
  have hNcb_erase : ((Nc b).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha_in_Ncb, hU_deg2 b hbU]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hNcb_erase
  have hd_in_Ncb : d ∈ Nc b := Finset.mem_of_mem_erase (hd_eq ▸ Finset.mem_singleton_self d)
  have hda : d ≠ a := Finset.ne_of_mem_erase (hd_eq ▸ Finset.mem_singleton_self d)
  have hdU : d ∈ U := hNc_in_U b hbU d hd_in_Ncb
  have hdF : d ∈ F := (Finset.mem_sdiff.mp hdU).1
  have hdb : d ≠ b := (Finset.mem_filter.mp hd_in_Ncb).2.1
  have hdbd : dist b d ≠ 1 := (Finset.mem_filter.mp hd_in_Ncb).2.2
  have hdc : d ≠ c := by
    intro h
    rw [h] at hdbd
    exact hdbd hdbc_eq
  have hNcb : Nc b = {a, d} := by
    have h1 : insert a ((Nc b).erase a) = Nc b := Finset.insert_erase ha_in_Ncb
    rw [hd_eq] at h1
    exact h1.symm
  have hdad : dist a d = 1 := by
    by_contra hne
    have hdm : d ∈ Nc a := Finset.mem_filter.mpr ⟨hdF, hda, hne⟩
    rw [hNca] at hdm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdm
    rcases hdm with h | h
    · exact hdb h
    · exact hdc h
  have hno_3match_outside : ∀ w1 ∈ U, ∀ w2 ∈ U,
      w1 ∉ ({a, b, c, d} : Finset _) → w2 ∉ ({a, b, c, d} : Finset _) →
      w1 ≠ w2 → dist w1 w2 ≠ 1 → False := by
    intro w1 hw1U w2 hw2U hw1not hw2not hw12 hdw12
    have hw1F : w1 ∈ F := (Finset.mem_sdiff.mp hw1U).1
    have hw2F : w2 ∈ F := (Finset.mem_sdiff.mp hw2U).1
    have hcard4 : ({a, b, c, d} : Finset _).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, hda.symm]),
        Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]), Finset.card_pair hdc.symm]
    have hcard6 : ({a, c, b, d, w1, w2} : Finset _).card = 6 := by
      have h1 : ({a, c, b, d, w1, w2} : Finset _) =
          insert w1 (insert w2 ({a, b, c, d} : Finset _)) := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_assoc, or_left_comm, or_comm]
      rw [h1, Finset.card_insert_of_notMem (by simp [hw12, hw1not]),
        Finset.card_insert_of_notMem hw2not, hcard4]
    exact hnotcol (ten_color_of_three_non_edges F hF13 haF hcF hbF hdF hw1F hw2F
      hdac hdbd hdw12 hcard6)
  have hU_card5 : U.card = 5 := by
    by_cases hdcd : dist c d ≠ 1
    · exfalso
      have hNcc : Nc c = {a, d} := by
        have hsub : ({a, d} : Finset _) ⊆ Nc c := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨haF, hac, by rwa [dist_comm]⟩
          · exact Finset.mem_filter.mpr ⟨hdF, hdc, hdcd⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hda.symm, hU_deg2 c hcU])).symm
      have hNcd : Nc d = {b, c} := by
        have hsub : ({b, c} : Finset _) ⊆ Nc d := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hbF, hdb.symm, by rwa [dist_comm]⟩
          · exact Finset.mem_filter.mpr ⟨hcF, hdc.symm, by rwa [dist_comm]⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hbc, hU_deg2 d hdU])).symm
      by_cases hU4 : U = {a, b, c, d}
      · have hcard4 : U.card = 4 := by
          rw [hU4, Finset.card_insert_of_notMem (by simp [hab, hac, hda.symm]),
            Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]), Finset.card_pair hdc.symm]
        have hIcard : I.card = 9 := by
          have := Finset.card_sdiff_of_subset hI_sub
          change U.card = F.card - I.card at this
          have hle : I.card ≤ F.card := Finset.card_le_card hI_sub
          omega
        have haI : a ∉ I := (Finset.mem_sdiff.mp haU).2
        have hdI : d ∉ I := (Finset.mem_sdiff.mp hdU).2
        have h11_card : (insert a (insert d I)).card = 11 := by
          rw [Finset.card_insert_of_notMem (by simp [hda.symm, haI]),
            Finset.card_insert_of_notMem hdI, hIcard]
        have h11_sub : insert a (insert d I) ⊆ F :=
          Finset.insert_subset haF (Finset.insert_subset hdF hI_sub)
        have h11_cl : ∀ x ∈ insert a (insert d I), ∀ y ∈ insert a (insert d I), x ≠ y → dist x y = 1 := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with hxa | hx1 <;>
            rcases Finset.mem_insert.mp hy with hya | hy1
          · exact False.elim (hxy (hxa.trans hya.symm))
          · rcases Finset.mem_insert.mp hy1 with hyd | hyI
            · rw [hxa, hyd]; exact hdad
            · rw [dist_comm]; exact hI_adj y hyI x (hxa ▸ haF) hxy.symm
          · rcases Finset.mem_insert.mp hx1 with hxd | hxI
            · rw [hxd, hya, dist_comm]; exact hdad
            · exact hI_adj x hxI y (hya ▸ haF) hxy
          · rcases Finset.mem_insert.mp hx1 with hxd | hxI <;>
              rcases Finset.mem_insert.mp hy1 with hyd | hyI
            · exact False.elim (hxy (hxd.trans hyd.symm))
            · rw [dist_comm]; exact hI_adj y hyI x (hxd ▸ hdF) hxy.symm
            · exact hI_adj x hxI y (hyd ▸ hdF) hxy
            · exact hI_adj x hxI y (hI_sub hyI) hxy
        have hle10 := hω (insert a (insert d I)) h11_sub h11_cl
        omega
      · have hsub4 : ({a, b, c, d} : Finset _) ⊆ U := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hne_diff : (U \ {a, b, c, d}).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hU4 (Finset.Subset.antisymm hemp hsub4)
        obtain ⟨w1, hw1d⟩ := hne_diff
        have hw1U : w1 ∈ U := (Finset.mem_sdiff.mp hw1d).1
        have hw1not : w1 ∉ ({a, b, c, d} : Finset _) := (Finset.mem_sdiff.mp hw1d).2
        have hw1ne : (Nc w1).Nonempty := Finset.card_pos.mp (by rw [hU_deg2 w1 hw1U]; omega)
        obtain ⟨w2, hw2_in⟩ := hw1ne
        have hw2U : w2 ∈ U := hNc_in_U w1 hw1U w2 hw2_in
        have hw12 : w1 ≠ w2 := (Finset.mem_filter.mp hw2_in).2.1.symm
        have hdw12 : dist w1 w2 ≠ 1 := (Finset.mem_filter.mp hw2_in).2.2
        have hw2not : w2 ∉ ({a, b, c, d} : Finset _) := by
          intro hw2mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw2mem
          have hw1F : w1 ∈ F := (Finset.mem_sdiff.mp hw1U).1
          rcases hw2mem with h2a | h2b | h2c | h2d
          · have h1 : w1 ∈ Nc a := Finset.mem_filter.mpr ⟨hw1F, h2a ▸ hw12, by rw [dist_comm]; exact h2a ▸ hdw12⟩
            rw [hNca] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 hw1not
            rcases h1 with rfl | rfl <;> exact hw1not (by simp)
          · have h1 : w1 ∈ Nc b := Finset.mem_filter.mpr ⟨hw1F, h2b ▸ hw12, by rw [dist_comm]; exact h2b ▸ hdw12⟩
            rw [hNcb] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 hw1not
            rcases h1 with rfl | rfl <;> exact hw1not (by simp)
          · have h1 : w1 ∈ Nc c := Finset.mem_filter.mpr ⟨hw1F, h2c ▸ hw12, by rw [dist_comm]; exact h2c ▸ hdw12⟩
            rw [hNcc] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 hw1not
            rcases h1 with rfl | rfl <;> exact hw1not (by simp)
          · have h1 : w1 ∈ Nc d := Finset.mem_filter.mpr ⟨hw1F, h2d ▸ hw12, by rw [dist_comm]; exact h2d ▸ hdw12⟩
            rw [hNcd] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 hw1not
            rcases h1 with rfl | rfl <;> exact hw1not (by simp)
        exact hno_3match_outside w1 hw1U w2 hw2U hw1not hw2not hw12 hdw12
    · push_neg at hdcd
      have ha_in_Ncc : a ∈ Nc c := Finset.mem_filter.mpr ⟨haF, hac, by rwa [dist_comm]⟩
      have hNcc_erase : ((Nc c).erase a).card = 1 := by
        rw [Finset.card_erase_of_mem ha_in_Ncc, hU_deg2 c hcU]
      obtain ⟨w1, hw1_eq⟩ := Finset.card_eq_one.mp hNcc_erase
      have hw1_in_Ncc : w1 ∈ Nc c := Finset.mem_of_mem_erase (hw1_eq ▸ Finset.mem_singleton_self w1)
      have hw1a : w1 ≠ a := Finset.ne_of_mem_erase (hw1_eq ▸ Finset.mem_singleton_self w1)
      have hw1U : w1 ∈ U := hNc_in_U c hcU w1 hw1_in_Ncc
      have hw1F : w1 ∈ F := (Finset.mem_sdiff.mp hw1U).1
      have hw1c : w1 ≠ c := (Finset.mem_filter.mp hw1_in_Ncc).2.1
      have hdcw1 : dist c w1 ≠ 1 := (Finset.mem_filter.mp hw1_in_Ncc).2.2
      have hw1b : w1 ≠ b := by
        intro h; rw [h] at hdcw1; exact hdcw1 (by rwa [dist_comm])
      have hw1d : w1 ≠ d := by
        intro h; rw [h] at hdcw1; exact hdcw1 hdcd
      have hw1not4 : w1 ∉ ({a, b, c, d} : Finset _) := by
        simp [hw1a, hw1b, hw1c, hw1d]
      have hNcc : Nc c = {a, w1} := by
        have h1 : insert a ((Nc c).erase a) = Nc c := Finset.insert_erase ha_in_Ncc
        rw [hw1_eq] at h1
        exact h1.symm
      have hNcw1_sub : Nc w1 ⊆ {c, d} := by
        intro z hz
        have hzU : z ∈ U := hNc_in_U w1 hw1U z hz
        have hzw1 : z ≠ w1 := (Finset.mem_filter.mp hz).2.1
        have hdw1z : dist w1 z ≠ 1 := (Finset.mem_filter.mp hz).2.2
        have hz4 : z ∈ ({a, b, c, d} : Finset _) := by
          by_contra hznot
          exact hno_3match_outside w1 hw1U z hzU hw1not4 hznot hzw1.symm hdw1z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
        rcases hz4 with hza | hzb | hzc | hzd
        · have h1 : w1 ∈ Nc a := Finset.mem_filter.mpr ⟨hw1F, hw1a, by rw [dist_comm]; exact hza ▸ hdw1z⟩
          rw [hNca] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h | h
          · exact False.elim (hw1b h)
          · exact False.elim (hw1c h)
        · have h1 : w1 ∈ Nc b := Finset.mem_filter.mpr ⟨hw1F, hw1b, by rw [dist_comm]; exact hzb ▸ hdw1z⟩
          rw [hNcb] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h | h
          · exact False.elim (hw1a h)
          · exact False.elim (hw1d h)
        · exact Or.inl hzc
        · exact Or.inr hzd
      have hNcw1 : Nc w1 = {c, d} :=
        Finset.eq_of_subset_of_card_le hNcw1_sub
          (by rw [Finset.card_pair hdc.symm, hU_deg2 w1 hw1U])
      have hd_in_Ncw1 : d ∈ Nc w1 := hNcw1 ▸ by simp
      have hdw1d : dist w1 d ≠ 1 := (Finset.mem_filter.mp hd_in_Ncw1).2.2
      have hNcd : Nc d = {b, w1} := by
        have hsub : ({b, w1} : Finset _) ⊆ Nc d := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hbF, hdb.symm, by rwa [dist_comm]⟩
          · exact Finset.mem_filter.mpr ⟨hw1F, hw1d, by rwa [dist_comm]⟩
        exact (Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hw1b.symm, hU_deg2 d hdU])).symm
      have hU_eq5 : U = {a, b, c, d, w1} := by
        have hsub5 : ({a, b, c, d, w1} : Finset _) ⊆ U := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
        refine Finset.Subset.antisymm ?_ hsub5
        intro w2 hw2U
        by_contra hw2not5
        have hw2F : w2 ∈ F := (Finset.mem_sdiff.mp hw2U).1
        have hw2not4 : w2 ∉ ({a, b, c, d} : Finset _) := by
          intro h; apply hw2not5
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto
        have hw2ne : (Nc w2).Nonempty := Finset.card_pos.mp (by rw [hU_deg2 w2 hw2U]; omega)
        obtain ⟨w3, hw3_in⟩ := hw2ne
        have hw3U : w3 ∈ U := hNc_in_U w2 hw2U w3 hw3_in
        have hw23 : w2 ≠ w3 := (Finset.mem_filter.mp hw3_in).2.1.symm
        have hdw23 : dist w2 w3 ≠ 1 := (Finset.mem_filter.mp hw3_in).2.2
        have hw3not4 : w3 ∉ ({a, b, c, d} : Finset _) := by
          intro h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h3a | h3b | h3c | h3d
          · have h1 : w2 ∈ Nc a := Finset.mem_filter.mpr ⟨hw2F, h3a ▸ hw23, by rw [dist_comm]; exact h3a ▸ hdw23⟩
            rw [hNca] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h2 | h2 <;> exact hw2not5 (by simp [h2])
          · have h1 : w2 ∈ Nc b := Finset.mem_filter.mpr ⟨hw2F, h3b ▸ hw23, by rw [dist_comm]; exact h3b ▸ hdw23⟩
            rw [hNcb] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h2 | h2 <;> exact hw2not5 (by simp [h2])
          · have h1 : w2 ∈ Nc c := Finset.mem_filter.mpr ⟨hw2F, h3c ▸ hw23, by rw [dist_comm]; exact h3c ▸ hdw23⟩
            rw [hNcc] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h2 | h2 <;> exact hw2not5 (by simp [h2])
          · have h1 : w2 ∈ Nc d := Finset.mem_filter.mpr ⟨hw2F, h3d ▸ hw23, by rw [dist_comm]; exact h3d ▸ hdw23⟩
            rw [hNcd] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h2 | h2 <;> exact hw2not5 (by simp [h2])
        exact hno_3match_outside w2 hw2U w3 hw3U hw2not4 hw3not4 hw23 hdw23
      rw [hU_eq5, Finset.card_insert_of_notMem (by simp [hab, hac, hda.symm, hw1a.symm]),
        Finset.card_insert_of_notMem (by simp [hbc, hdb.symm, hw1b.symm]),
        Finset.card_insert_of_notMem (by simp [hdc.symm, hw1c.symm]),
        Finset.card_pair hw1d.symm]
  have hI_card8 : I.card = 8 := by
    have hdiff : U.card = F.card - I.card := Finset.card_sdiff_of_subset hI_sub
    have hle : I.card ≤ F.card := Finset.card_le_card hI_sub
    omega
  refine ⟨I, hI_sub, hI_card8, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hI_adj x hx y (hI_sub hy) hxy
  · intro x hx y hy
    have hxF : x ∈ F := (Finset.mem_sdiff.mp hx).1
    have hxnotI : x ∉ I := (Finset.mem_sdiff.mp hx).2
    have hxy : y ≠ x := fun h => hxnotI (h ▸ hy)
    rw [dist_comm]
    exact hI_adj y hy x hxF hxy
