import OMAReductions.R_Green75_green_75_variants_exists_constant_R2_H2_R1

open Green75

private lemma cross_collinear {u v x y z : ℝ × ℝ} (huv : u ≠ v)
    (hx : cross u v x = 0) (hy : cross u v y = 0) (hz : cross u v z = 0) :
    cross x y z = 0 := by
  have h1 : (v.1 - u.1) * cross x y z = 0 := by
    unfold cross at hx hy hz ⊢
    linear_combination (y.1 - x.1) * (hz - hx) - (z.1 - x.1) * (hy - hx)
  have h2 : (v.2 - u.2) * cross x y z = 0 := by
    unfold cross at hx hy hz ⊢
    linear_combination (y.2 - x.2) * (hz - hx) - (z.2 - x.2) * (hy - hx)
  by_cases hdx : v.1 - u.1 = 0
  · have hdy : v.2 - u.2 ≠ 0 := by
      intro h
      exact huv (Prod.ext (sub_eq_zero.mp hdx).symm (sub_eq_zero.mp h).symm)
    exact (mul_eq_zero.mp h2).resolve_left hdy
  · exact (mul_eq_zero.mp h1).resolve_left hdx

private lemma line_inter_base {a b p q x : ℝ × ℝ} (hab : a ≠ b)
    (hp : cross a b p = 0) (hq : cross a b q ≠ 0)
    (hx : cross p q x = 0) (hxab : cross a b x = 0) :
    x = p := by
  by_contra hxp
  have hpq : p ≠ q := fun h => hq (h ▸ hp)
  have hpxa : cross p x a = 0 := cross_collinear hab hp hxab (cross_self_left a b)
  have hpxb : cross p x b = 0 := cross_collinear hab hp hxab (cross_self_right a b)
  have hpxq : cross p x q = 0 := cross_collinear hpq (cross_self_left p q) hx (cross_self_right p q)
  exact hq (cross_collinear (Ne.symm hxp) hpxa hpxb hpxq)

private lemma two_lines_inter_unique {a b p₁ p₂ q₁ q₂ x y : ℝ × ℝ} (hab : a ≠ b)
    (hp12 : p₁ ≠ p₂) (hp1 : cross a b p₁ = 0) (hp2 : cross a b p₂ = 0)
    (hq1 : cross a b q₁ ≠ 0) (hq2 : cross a b q₂ ≠ 0)
    (hx1 : cross p₁ q₁ x = 0) (hy1 : cross p₁ q₁ y = 0)
    (hx2 : cross p₂ q₂ x = 0) (hy2 : cross p₂ q₂ y = 0) :
    x = y := by
  by_contra hxy
  have hp1q1 : p₁ ≠ q₁ := fun h => hq1 (h ▸ hp1)
  have hp2q2 : p₂ ≠ q₂ := fun h => hq2 (h ▸ hp2)
  have hxyp1 : cross x y p₁ = 0 := cross_collinear hp1q1 hx1 hy1 (cross_self_left p₁ q₁)
  have hxyq1 : cross x y q₁ = 0 := cross_collinear hp1q1 hx1 hy1 (cross_self_right p₁ q₁)
  have hxyp2 : cross x y p₂ = 0 := cross_collinear hp2q2 hx2 hy2 (cross_self_left p₂ q₂)
  have hp12q1 : cross p₁ p₂ q₁ = 0 := cross_collinear hxy hxyp1 hxyp2 hxyq1
  have hp12a : cross p₁ p₂ a = 0 := cross_collinear hab hp1 hp2 (cross_self_left a b)
  have hp12b : cross p₁ p₂ b = 0 := cross_collinear hab hp1 hp2 (cross_self_right a b)
  exact hq1 (cross_collinear hp12 hp12a hp12b hp12q1)

private lemma bonferroni {α β : Type*} [DecidableEq β] (C : ℕ) (P : Finset α)
    (S : α → Finset β)
    (hcard : ∀ p ∈ P, C + 1 ≤ (S p).card)
    (hinter : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → (S p₁ ∩ S p₂).card ≤ 1) :
    P.card * (2 * C + 3) ≤ 2 * (P.biUnion S).card + P.card * P.card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.card_insert_of_notMem hp, Finset.biUnion_insert]
    have ih' := ih (fun x hx => hcard x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy hxy => hinter x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
    have hsp : C + 1 ≤ (S p).card := hcard p (Finset.mem_insert_self p P)
    have hcap : (S p ∩ P.biUnion S).card ≤ P.card := by
      calc (S p ∩ P.biUnion S).card
          = (P.biUnion fun p' => S p ∩ S p').card := by rw [Finset.inter_biUnion]
        _ ≤ ∑ p' ∈ P, (S p ∩ S p').card := Finset.card_biUnion_le
        _ ≤ ∑ _p' ∈ P, 1 := Finset.sum_le_sum fun p' hp' =>
            hinter p (Finset.mem_insert_self p P) p' (Finset.mem_insert_of_mem hp')
              (fun h => hp (h ▸ hp'))
        _ = P.card := by simp
    have hunion := Finset.card_union_add_card_inter (S p) (P.biUnion S)
    have hmul1 : (P.card + 1) * (2 * C + 3) = P.card * (2 * C + 3) + (2 * C + 3) := by ring
    have hmul2 : (P.card + 1) * (P.card + 1) = P.card * P.card + 2 * P.card + 1 := by ring
    omega

theorem OMA.solution : OMA.R_Green75_green_75_variants_exists_constant_R2_H2_R1.H1 := by
  classical
  intro C k X a b hab hk
  let L := X.filter fun x => cross a b x = 0
  let M := L.filter fun p => ∃ q ∈ X,
    cross a b q ≠ 0 ∧ C + 2 ≤ (X.filter fun x => cross p q x = 0).card
  obtain ⟨P, hPM, hPcard⟩ := Finset.exists_subset_card_eq hk
  let prop : ℝ × ℝ → Prop := fun p => ∃ q ∈ X,
    cross a b q ≠ 0 ∧ C + 2 ≤ (X.filter fun x => cross p q x = 0).card
  let S : ℝ × ℝ → Finset (ℝ × ℝ) := fun p =>
    if h : prop p then (X.filter fun x => cross p h.choose x = 0).erase p else ∅
  have hPprop : ∀ p ∈ P, p ∈ X ∧ cross a b p = 0 ∧ prop p := by
    intro p hp
    obtain ⟨hpL, hprop⟩ := Finset.mem_filter.mp (hPM hp)
    obtain ⟨hpX, hp0⟩ := Finset.mem_filter.mp hpL
    exact ⟨hpX, hp0, hprop⟩
  have hcard : ∀ p ∈ P, C + 1 ≤ (S p).card := by
    intro p hp
    obtain ⟨hpX, _, hprop⟩ := hPprop p hp
    have hspec := hprop.choose_spec
    have hSp : S p = (X.filter fun x => cross p hprop.choose x = 0).erase p := dif_pos hprop
    rw [hSp, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpX, cross_self_left p _⟩)]
    omega
  have hinter : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → (S p₁ ∩ S p₂).card ≤ 1 := by
    intro p₁ hp₁ p₂ hp₂ hp12
    obtain ⟨_, hp10, hprop1⟩ := hPprop p₁ hp₁
    obtain ⟨_, hp20, hprop2⟩ := hPprop p₂ hp₂
    have hSp1 : S p₁ = (X.filter fun x => cross p₁ hprop1.choose x = 0).erase p₁ := dif_pos hprop1
    have hSp2 : S p₂ = (X.filter fun x => cross p₂ hprop2.choose x = 0).erase p₂ := dif_pos hprop2
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_inter, hSp1, hSp2] at hx hy
    exact two_lines_inter_unique hab hp12 hp10 hp20
      hprop1.choose_spec.2.1 hprop2.choose_spec.2.1
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx.1)).2
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy.1)).2
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx.2)).2
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy.2)).2
  have hbonf := bonferroni C P S hcard hinter
  rw [hPcard] at hbonf
  have hdisj : Disjoint (P.biUnion S) L := by
    rw [Finset.disjoint_left]
    intro x hx hxL
    obtain ⟨p, hp, hxSp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨_, hp0, hprop⟩ := hPprop p hp
    have hSp : S p = (X.filter fun x => cross p hprop.choose x = 0).erase p := dif_pos hprop
    rw [hSp] at hxSp
    have hne : x ≠ p := Finset.ne_of_mem_erase hxSp
    have hxline : cross p hprop.choose x = 0 :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxSp)).2
    have hxab : cross a b x = 0 := (Finset.mem_filter.mp hxL).2
    exact hne (line_inter_base hab hp0 hprop.choose_spec.2.1 hxline hxab)
  have hsub : P.biUnion S ∪ L ⊆ X := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxU | hxL
    · obtain ⟨p, hp, hxSp⟩ := Finset.mem_biUnion.mp hxU
      obtain ⟨_, _, hprop⟩ := hPprop p hp
      have hSp : S p = (X.filter fun x => cross p hprop.choose x = 0).erase p := dif_pos hprop
      rw [hSp] at hxSp
      exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxSp)).1
    · exact (Finset.mem_filter.mp hxL).1
  have htotal : (P.biUnion S).card + L.card ≤ X.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  change 2 * L.card + k * (2 * C + 3) ≤ 2 * X.card + k * k
  omega
