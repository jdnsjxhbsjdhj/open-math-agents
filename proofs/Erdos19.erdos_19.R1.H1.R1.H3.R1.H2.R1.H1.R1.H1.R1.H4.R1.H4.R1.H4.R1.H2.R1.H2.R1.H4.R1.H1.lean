import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1`

Balanced 7-colouring of `L_3` (one 4-block `b₁` and ten triples, every point on at most three
blocks of `L_3`): colour `6` holds only `b₁`, every colour holds at most two blocks.

Plan.  Let `T` be the set of the ten triples and call two triples *related* when they are
disjoint.  A triple meets at most `6` other blocks, so every triple is related to at least `3`
triples.  A graph argument (`classes_or_seven`) gives either six classes of size at most `2`
that cover `T`, each class a related pair or a single triple, or seven pairwise intersecting
triples.  Seven pairwise intersecting triples are impossible (`no_seven`): they would saturate
seven points, and `b₁` and two more triples do not fit on the six points that remain.
-/

namespace E19H42BetaColor

open Finset

/-- A triple meets at most six other blocks when every point is on at most three blocks. -/
theorem meet_le_six (L3 : Finset (Finset (Fin 13)))
    (hdeg : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3)
    (a : Finset (Fin 13)) (ha : a ∈ L3) (ha3 : a.card = 3) :
    ((L3.erase a).filter fun b => ¬ Disjoint a b).card ≤ 6 := by
  classical
  have hsub : ((L3.erase a).filter fun b => ¬ Disjoint a b) ⊆
      a.biUnion fun v => (L3.filter fun b => v ∈ b).erase a := by
    intro b hb
    rw [mem_filter, mem_erase] at hb
    obtain ⟨⟨hne, hbL⟩, hnd⟩ := hb
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hva, hvb⟩ := hnd
    exact mem_biUnion.mpr ⟨v, hva, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hbL, hvb⟩⟩⟩
  have h2 : ∀ v ∈ a, ((L3.filter fun b => v ∈ b).erase a).card ≤ 2 := by
    intro v hv
    have hmem : a ∈ L3.filter fun b => v ∈ b := mem_filter.mpr ⟨ha, hv⟩
    rw [card_erase_of_mem hmem]
    have := hdeg v
    omega
  have hsum : ∑ v ∈ a, ((L3.filter fun b => v ∈ b).erase a).card ≤ ∑ _v ∈ a, 2 :=
    sum_le_sum h2
  rw [sum_const, ha3, smul_eq_mul] at hsum
  have h1 := card_le_card hsub
  have h3 : (a.biUnion fun v => (L3.filter fun b => v ∈ b).erase a).card
      ≤ ∑ v ∈ a, ((L3.filter fun b => v ∈ b).erase a).card := card_biUnion_le
  omega

/-- Classes of size at most two that cover `T` give a colouring with six colours. -/
theorem colouring_of_classes {α : Type*} [DecidableEq α] (T : Finset α)
    (R : α → α → Prop) (𝒞 : Finset (Finset α)) (h6 : 𝒞.card ≤ 6)
    (hcov : T ⊆ 𝒞.biUnion id)
    (hC : ∀ C ∈ 𝒞, C.card ≤ 2 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → R a b) :
    ∃ col : α → Fin 6, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → col a = col b → R a b) ∧
      ∀ c : Fin 6, (T.filter fun a => col a = c).card ≤ 2 := by
  classical
  have hcard : Fintype.card (↥𝒞) ≤ Fintype.card (Fin 6) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact h6
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hch : ∀ a ∈ T, ∃ C, C ∈ 𝒞 ∧ a ∈ C := by
    intro a ha
    have h := hcov ha
    rw [mem_biUnion] at h
    obtain ⟨C, hC1, hC2⟩ := h
    exact ⟨C, hC1, hC2⟩
  choose! cl hcl using hch
  obtain ⟨col, hcol⟩ : ∃ col : α → Fin 6,
      ∀ a, ∀ h : cl a ∈ 𝒞, col a = e ⟨cl a, h⟩ :=
    ⟨fun a => if h : cl a ∈ 𝒞 then e ⟨cl a, h⟩ else 0, fun a h => dif_pos h⟩
  have hsame : ∀ a ∈ T, ∀ b ∈ T, col a = col b → cl a = cl b := by
    intro a ha b hb hab
    rw [hcol a (hcl a ha).1, hcol b (hcl b hb).1] at hab
    have h := e.injective hab
    exact congrArg Subtype.val h
  refine ⟨col, ?_, ?_⟩
  · intro a ha b hb hab hc
    have heq := hsame a ha b hb hc
    have hb' : b ∈ cl a := by rw [heq]; exact (hcl b hb).2
    exact (hC _ (hcl a ha).1).2 a (hcl a ha).2 b hb' hab
  · intro c
    rcases (T.filter fun a => col a = c).eq_empty_or_nonempty with h0 | ⟨a0, ha0⟩
    · rw [h0]; simp
    · rw [mem_filter] at ha0
      refine le_trans (card_le_card ?_) (hC _ (hcl a0 ha0.1).1).1
      intro b hb
      rw [mem_filter] at hb
      have heq := hsame a0 ha0.1 b hb.1 (ha0.2.trans hb.2.symm)
      rw [heq]; exact (hcl b hb.1).2

/-- Graph step: ten vertices, every vertex related to at least three others.  Either six classes
of size at most two cover the vertices (each class of size two is a related pair), or seven
vertices are pairwise unrelated. -/
theorem classes_or_seven {α : Type*} [DecidableEq α] (T : Finset α)
    (R : α → α → Prop) [DecidableRel R]
    (hsymm : ∀ a b, R a b → R b a) (hirr : ∀ a ∈ T, ¬ R a a)
    (hT : T.card = 10)
    (hdeg : ∀ a ∈ T, 3 ≤ (T.filter fun b => R a b).card) :
    (∃ 𝒞 : Finset (Finset α), 𝒞.card ≤ 6 ∧ T ⊆ 𝒞.biUnion id ∧
      ∀ C ∈ 𝒞, C.card ≤ 2 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → R a b) ∨
    (∃ F, F ⊆ T ∧ F.card = 7 ∧ ∀ a ∈ F, ∀ b ∈ F, ¬ R a b) := by
  classical
  have pair_ok : ∀ p q : α, R p q →
      ∀ a ∈ ({p, q} : Finset α), ∀ b ∈ ({p, q} : Finset α), a ≠ b → R a b := by
    intro p q hpq a ha b hb hab
    rw [mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha, hb]; exact hpq
    · rw [ha, hb]; exact hsymm _ _ hpq
    · exact absurd (ha.trans hb.symm) hab
  -- assemble: at most four pair classes and at most two left-over vertices
  have mk : ∀ (P : Finset (Finset α)) (Lf : Finset α), P.card ≤ 4 → Lf.card ≤ 2 →
      (∀ x ∈ T, x ∈ Lf ∨ ∃ C ∈ P, x ∈ C) →
      (∀ C ∈ P, C.card ≤ 2 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → R a b) →
      ∃ 𝒞 : Finset (Finset α), 𝒞.card ≤ 6 ∧ T ⊆ 𝒞.biUnion id ∧
        ∀ C ∈ 𝒞, C.card ≤ 2 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → R a b := by
    intro P Lf hP hLf hcov hPc
    refine ⟨P ∪ Lf.image (fun x => ({x} : Finset α)), ?_, ?_, ?_⟩
    · have h1 := card_union_le P (Lf.image (fun x => ({x} : Finset α)))
      have h2 : (Lf.image (fun x => ({x} : Finset α))).card ≤ Lf.card := card_image_le
      omega
    · intro x hx
      rw [mem_biUnion]
      rcases hcov x hx with h | ⟨C, hC, hxC⟩
      · exact ⟨{x}, mem_union_right _ (mem_image.mpr ⟨x, h, rfl⟩), mem_singleton_self x⟩
      · exact ⟨C, mem_union_left _ hC, hxC⟩
    · intro C hC
      rcases mem_union.mp hC with h | h
      · exact hPc C h
      · obtain ⟨x, _, hxC⟩ := mem_image.mp h
        rw [← hxC]
        refine ⟨by simp, ?_⟩
        intro a ha b hb hab
        rw [mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab
  by_cases hno4 : ∀ S, S ⊆ T → S.card = 4 → ∃ a ∈ S, ∃ b ∈ S, R a b
  · -- greedy: four related pairs
    left
    have hpick : ∀ S, S ⊆ T → 4 ≤ S.card → ∃ p q, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ R p q := by
      intro S hS h4
      obtain ⟨S', hS', hc⟩ := exists_subset_card_eq h4
      obtain ⟨a, ha, b, hb, hab⟩ := hno4 S' (hS'.trans hS) hc
      refine ⟨a, b, hS' ha, hS' hb, ?_, hab⟩
      intro h
      rw [← h] at hab
      exact hirr a (hS (hS' ha)) hab
    obtain ⟨p0, q0, hp0, hq0, hn0, hr0⟩ := hpick T (Subset.refl _) (by omega)
    have hc1 : ((T.erase p0).erase q0).card = 8 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hn0.symm, hq0⟩), card_erase_of_mem hp0, hT]
    have hs1 : (T.erase p0).erase q0 ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
    obtain ⟨p1, q1, hp1, hq1, hn1, hr1⟩ := hpick _ hs1 (by omega)
    have hc2 : ((((T.erase p0).erase q0).erase p1).erase q1).card = 6 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hn1.symm, hq1⟩), card_erase_of_mem hp1, hc1]
    have hs2 : (((T.erase p0).erase q0).erase p1).erase q1 ⊆ T :=
      ((erase_subset _ _).trans (erase_subset _ _)).trans hs1
    obtain ⟨p2, q2, hp2, hq2, hn2, hr2⟩ := hpick _ hs2 (by omega)
    have hc3 : ((((((T.erase p0).erase q0).erase p1).erase q1).erase p2).erase q2).card = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hn2.symm, hq2⟩), card_erase_of_mem hp2, hc2]
    have hs3 : (((((T.erase p0).erase q0).erase p1).erase q1).erase p2).erase q2 ⊆ T :=
      ((erase_subset _ _).trans (erase_subset _ _)).trans hs2
    obtain ⟨p3, q3, hp3, hq3, hn3, hr3⟩ := hpick _ hs3 (by omega)
    have hc4 : ((((((((T.erase p0).erase q0).erase p1).erase q1).erase p2).erase q2).erase
        p3).erase q3).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hn3.symm, hq3⟩), card_erase_of_mem hp3, hc3]
    refine mk {{p0, q0}, {p1, q1}, {p2, q2}, {p3, q3}}
      ((((((((T.erase p0).erase q0).erase p1).erase q1).erase p2).erase q2).erase p3).erase q3)
      card_le_four (le_of_eq hc4) ?_ ?_
    · intro x hx
      by_cases h0 : x = p0
      · right; exact ⟨{p0, q0}, by simp, by simp [h0]⟩
      by_cases h0' : x = q0
      · right; exact ⟨{p0, q0}, by simp, by simp [h0']⟩
      by_cases h1 : x = p1
      · right; exact ⟨{p1, q1}, by simp, by simp [h1]⟩
      by_cases h1' : x = q1
      · right; exact ⟨{p1, q1}, by simp, by simp [h1']⟩
      by_cases h2 : x = p2
      · right; exact ⟨{p2, q2}, by simp, by simp [h2]⟩
      by_cases h2' : x = q2
      · right; exact ⟨{p2, q2}, by simp, by simp [h2']⟩
      by_cases h3 : x = p3
      · right; exact ⟨{p3, q3}, by simp, by simp [h3]⟩
      by_cases h3' : x = q3
      · right; exact ⟨{p3, q3}, by simp, by simp [h3']⟩
      left
      exact mem_erase.mpr ⟨h3', mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h2', mem_erase.mpr ⟨h2,
        mem_erase.mpr ⟨h1', mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0', mem_erase.mpr ⟨h0, hx⟩⟩⟩⟩⟩⟩⟩⟩
    · intro C hC
      rw [mem_insert, mem_insert, mem_insert, mem_singleton] at hC
      rcases hC with h | h | h | h
      · rw [h]; exact ⟨card_le_two, pair_ok _ _ hr0⟩
      · rw [h]; exact ⟨card_le_two, pair_ok _ _ hr1⟩
      · rw [h]; exact ⟨card_le_two, pair_ok _ _ hr2⟩
      · rw [h]; exact ⟨card_le_two, pair_ok _ _ hr3⟩
  · -- four pairwise unrelated vertices `S`
    push Not at hno4
    obtain ⟨S, hST, hS4, hSind⟩ := hno4
    obtain ⟨X, hXdef⟩ : ∃ X : Finset α, X = S.biUnion fun a => T.filter fun x => R a x :=
      ⟨_, rfl⟩
    have hXmem : ∀ x, x ∈ X ↔ ∃ a ∈ S, x ∈ T ∧ R a x := by
      intro x
      rw [hXdef, mem_biUnion]
      constructor
      · rintro ⟨a, ha, hx⟩; exact ⟨a, ha, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
      · rintro ⟨a, ha, hx1, hx2⟩; exact ⟨a, ha, mem_filter.mpr ⟨hx1, hx2⟩⟩
    have hXT : X ⊆ T := by
      intro x hx
      obtain ⟨a, _, hx1, _⟩ := (hXmem x).mp hx
      exact hx1
    have hSX : Disjoint S X := by
      rw [Finset.disjoint_left]
      intro x hxS hxX
      obtain ⟨a, ha, _, hx2⟩ := (hXmem x).mp hxX
      exact hSind a ha x hxS hx2
    have hNsub : ∀ a ∈ S, (T.filter fun x => R a x) ⊆ X := by
      intro a ha x hx
      exact (hXmem x).mpr ⟨a, ha, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    by_cases hX4 : 4 ≤ X.card
    · -- Hall's theorem: match `S` into its neighbours
      left
      obtain ⟨t, htdef⟩ : ∃ t : ↥S → Finset α, ∀ s, t s = T.filter fun x => R s.1 x :=
        ⟨fun s => T.filter fun x => R s.1 x, fun _ => rfl⟩
      have hcS : (univ : Finset ↥S).card = 4 := by
        rw [card_univ, Fintype.card_coe, hS4]
      have hall : ∀ s : Finset ↥S, s.card ≤ (s.biUnion t).card := by
        intro s
        by_cases hs : s = univ
        · have hu : (univ : Finset ↥S).biUnion t = X := by
            ext x
            rw [mem_biUnion, hXmem]
            constructor
            · rintro ⟨a, _, ha⟩
              rw [htdef] at ha
              exact ⟨a.1, a.2, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
            · rintro ⟨a, ha, hx1, hx2⟩
              refine ⟨⟨a, ha⟩, mem_univ _, ?_⟩
              rw [htdef]
              exact mem_filter.mpr ⟨hx1, hx2⟩
          rw [hs, hu, hcS]; exact hX4
        · have hlt : s.card < (univ : Finset ↥S).card :=
            card_lt_card (ssubset_univ_iff.mpr hs)
          rw [hcS] at hlt
          rcases s.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
          · rw [h0]; simp
          · have h1 : 3 ≤ (t a).card := by
              rw [htdef]; exact hdeg a.1 (hST a.2)
            have h2 : (t a).card ≤ (s.biUnion t).card :=
              card_le_card (subset_biUnion_of_mem t ha)
            omega
      obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
      have hfT : ∀ s, f s ∈ T := by
        intro s
        have h := hft s
        rw [htdef] at h
        exact (mem_filter.mp h).1
      have hfR : ∀ s : ↥S, R s.1 (f s) := by
        intro s
        have h := hft s
        rw [htdef] at h
        exact (mem_filter.mp h).2
      have hfS : ∀ s, f s ∉ S := fun s h => hSind s.1 s.2 (f s) h (hfR s)
      have hW : S ∪ univ.image f ⊆ T := by
        intro x hx
        rcases mem_union.mp hx with h | h
        · exact hST h
        · obtain ⟨s, _, hs⟩ := mem_image.mp h
          rw [← hs]; exact hfT s
      have hd : Disjoint S (univ.image f) := by
        rw [Finset.disjoint_left]
        intro x hxS hxf
        obtain ⟨s, _, hs⟩ := mem_image.mp hxf
        rw [← hs] at hxS
        exact hfS s hxS
      have hWc : (S ∪ univ.image f).card = 8 := by
        rw [card_union_of_disjoint hd, card_image_of_injective _ hf, hcS, hS4]
      have hLf : (T \ (S ∪ univ.image f)).card = 2 := by
        have h := card_sdiff_add_card_eq_card hW
        omega
      refine mk (univ.image fun s : ↥S => ({s.1, f s} : Finset α)) (T \ (S ∪ univ.image f))
        ?_ (le_of_eq hLf) ?_ ?_
      · have h : (univ.image fun s : ↥S => ({s.1, f s} : Finset α)).card
            ≤ (univ : Finset ↥S).card := card_image_le
        omega
      · intro x hx
        by_cases hxW : x ∈ S ∪ univ.image f
        · right
          rcases mem_union.mp hxW with h | h
          · exact ⟨{x, f ⟨x, h⟩}, mem_image.mpr ⟨⟨x, h⟩, mem_univ _, rfl⟩, by simp⟩
          · obtain ⟨s, _, hs⟩ := mem_image.mp h
            exact ⟨{s.1, f s}, mem_image.mpr ⟨s, mem_univ _, rfl⟩, by simp [hs]⟩
        · left; exact mem_sdiff.mpr ⟨hx, hxW⟩
      · intro C hC
        obtain ⟨s, _, hs⟩ := mem_image.mp hC
        rw [← hs]
        exact ⟨card_le_two, pair_ok _ _ (hfR s)⟩
    · -- all four vertices of `S` have the same three neighbours `X`
      have hXle : X.card ≤ 3 := by omega
      have hNX : ∀ a ∈ S, (T.filter fun x => R a x) = X := by
        intro a ha
        exact eq_of_subset_of_card_le (hNsub a ha) (le_trans hXle (hdeg a (hST ha)))
      have hSne : S.Nonempty := by
        rw [← card_pos]; omega
      obtain ⟨a₀, ha₀⟩ := hSne
      have hX3 : X.card = 3 := by
        have h := hdeg a₀ (hST ha₀)
        rw [hNX a₀ ha₀] at h
        omega
      have hRX : ∀ a ∈ S, ∀ x ∈ X, R a x := by
        intro a ha x hx
        rw [← hNX a ha] at hx
        exact (mem_filter.mp hx).2
      have hXR : ∀ a ∈ S, ∀ x ∈ T, R a x → x ∈ X := by
        intro a ha x hx hR
        exact (hXmem x).mpr ⟨a, ha, hx, hR⟩
      have hSXT : S ∪ X ⊆ T := union_subset hST hXT
      have hSXc : (S ∪ X).card = 7 := by
        rw [card_union_of_disjoint hSX, hS4, hX3]
      have hYc : (T \ (S ∪ X)).card = 3 := by
        have h := card_sdiff_add_card_eq_card hSXT
        omega
      by_cases hY : ∃ y ∈ T \ (S ∪ X), ∃ y' ∈ T \ (S ∪ X), R y y'
      · left
        obtain ⟨y, hy, y', hy', hyy⟩ := hY
        have hyT : y ∈ T := (mem_sdiff.mp hy).1
        have hne : y ≠ y' := by
          intro h
          rw [← h] at hyy
          exact hirr y hyT hyy
        obtain ⟨a0, S', _, hS', hS'c⟩ := card_eq_succ.mp hS4
        obtain ⟨a1, a2, a3, _, _, _, hS'eq⟩ := card_eq_three.mp hS'c
        obtain ⟨x0, x1, x2, _, _, _, hXeq⟩ := card_eq_three.mp hX3
        have hSeq : S = {a0, a1, a2, a3} := by rw [← hS', hS'eq]
        have ha0S : a0 ∈ S := by rw [hSeq]; simp
        have ha1S : a1 ∈ S := by rw [hSeq]; simp
        have ha2S : a2 ∈ S := by rw [hSeq]; simp
        have hx0 : x0 ∈ X := by rw [hXeq]; simp
        have hx1 : x1 ∈ X := by rw [hXeq]; simp
        have hx2 : x2 ∈ X := by rw [hXeq]; simp
        have hLfc : (insert a3 (((T \ (S ∪ X)).erase y).erase y')).card ≤ 2 := by
          have h1 : (((T \ (S ∪ X)).erase y).erase y').card = 1 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hy'⟩), card_erase_of_mem hy, hYc]
          have h2 := card_insert_le a3 (((T \ (S ∪ X)).erase y).erase y')
          omega
        refine mk {{a0, x0}, {a1, x1}, {a2, x2}, {y, y'}}
          (insert a3 (((T \ (S ∪ X)).erase y).erase y')) card_le_four hLfc ?_ ?_
        · intro x hx
          by_cases hxS : x ∈ S
          · rw [hSeq, mem_insert, mem_insert, mem_insert, mem_singleton] at hxS
            rcases hxS with h | h | h | h
            · right; exact ⟨{a0, x0}, by simp, by simp [h]⟩
            · right; exact ⟨{a1, x1}, by simp, by simp [h]⟩
            · right; exact ⟨{a2, x2}, by simp, by simp [h]⟩
            · left; rw [h]; exact mem_insert_self _ _
          · by_cases hxX : x ∈ X
            · rw [hXeq, mem_insert, mem_insert, mem_singleton] at hxX
              right
              rcases hxX with h | h | h
              · exact ⟨{a0, x0}, by simp, by simp [h]⟩
              · exact ⟨{a1, x1}, by simp, by simp [h]⟩
              · exact ⟨{a2, x2}, by simp, by simp [h]⟩
            · by_cases hxy : x = y
              · right; exact ⟨{y, y'}, by simp, by simp [hxy]⟩
              · by_cases hxy' : x = y'
                · right; exact ⟨{y, y'}, by simp, by simp [hxy']⟩
                · left
                  refine mem_insert_of_mem (mem_erase.mpr ⟨hxy', mem_erase.mpr ⟨hxy,
                    mem_sdiff.mpr ⟨hx, ?_⟩⟩⟩)
                  intro h
                  exact (mem_union.mp h).elim hxS hxX
        · intro C hC
          rw [mem_insert, mem_insert, mem_insert, mem_singleton] at hC
          rcases hC with h | h | h | h
          · rw [h]; exact ⟨card_le_two, pair_ok _ _ (hRX a0 ha0S x0 hx0)⟩
          · rw [h]; exact ⟨card_le_two, pair_ok _ _ (hRX a1 ha1S x1 hx1)⟩
          · rw [h]; exact ⟨card_le_two, pair_ok _ _ (hRX a2 ha2S x2 hx2)⟩
          · rw [h]; exact ⟨card_le_two, pair_ok _ _ hyy⟩
      · right
        push Not at hY
        have hd : Disjoint S (T \ (S ∪ X)) := by
          rw [Finset.disjoint_left]
          intro x hxS hxY
          exact (mem_sdiff.mp hxY).2 (mem_union_left _ hxS)
        refine ⟨S ∪ (T \ (S ∪ X)), union_subset hST sdiff_subset, ?_, ?_⟩
        · rw [card_union_of_disjoint hd, hS4, hYc]
        · intro a ha b hb hR
          rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
          · exact hSind a ha b hb hR
          · exact (mem_sdiff.mp hb).2 (mem_union_right _ (hXR a ha b (mem_sdiff.mp hb).1 hR))
          · exact (mem_sdiff.mp ha).2
              (mem_union_right _ (hXR b hb a (mem_sdiff.mp ha).1 (hsymm _ _ hR)))
          · exact hY a ha b hb hR

/-- Seven pairwise intersecting triples are impossible. -/
theorem no_seven (L3 : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hdeg : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3)
    (b₁ : Finset (Fin 13)) (hb₁ : b₁ ∈ L3) (hb₁4 : b₁.card = 4)
    (F : Finset (Finset (Fin 13))) (hF : F ⊆ L3.erase b₁) (hF7 : F.card = 7)
    (h3 : ∀ a ∈ L3.erase b₁, a.card = 3)
    (hint : ∀ a ∈ F, ∀ b ∈ F, ¬ Disjoint a b)
    (z z' : Finset (Fin 13)) (hz : z ∈ L3.erase b₁) (hz' : z' ∈ L3.erase b₁)
    (hzF : z ∉ F) (hz'F : z' ∉ F) (hzz : z ≠ z') : False := by
  classical
  have hFL : F ⊆ L3 := hF.trans (erase_subset _ _)
  -- at every point of a member of `F` there are three members of `F`
  have hpt : ∀ a ∈ F, ∀ v ∈ a, 3 ≤ (F.filter fun b => v ∈ b).card := by
    intro a ha v hv
    have hg2 : ∀ w ∈ a, ((F.erase a).filter fun b => w ∈ b).card ≤ 2 := by
      intro w hw
      have hsub : ((F.erase a).filter fun b => w ∈ b) ⊆ (L3.filter fun b => w ∈ b).erase a := by
        intro b hb
        rw [mem_filter, mem_erase] at hb
        exact mem_erase.mpr ⟨hb.1.1, mem_filter.mpr ⟨hFL hb.1.2, hb.2⟩⟩
      have hmem : a ∈ L3.filter fun b => w ∈ b := mem_filter.mpr ⟨hFL ha, hw⟩
      have h1 := card_le_card hsub
      rw [card_erase_of_mem hmem] at h1
      have h2 := hdeg w
      omega
    have hcov : F.erase a ⊆ a.biUnion fun w => (F.erase a).filter fun b => w ∈ b := by
      intro b hb
      have hbF := (mem_erase.mp hb).2
      have hnd := hint a ha b hbF
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨w, hwa, hwb⟩ := hnd
      exact mem_biUnion.mpr ⟨w, hwa, mem_filter.mpr ⟨hb, hwb⟩⟩
    have h6a : (F.erase a).card = 6 := by rw [card_erase_of_mem ha, hF7]
    have h6b := card_le_card hcov
    have h6c : (a.biUnion fun w => (F.erase a).filter fun b => w ∈ b).card
        ≤ ∑ w ∈ a, ((F.erase a).filter fun b => w ∈ b).card := card_biUnion_le
    have ha3 : a.card = 3 := h3 a (hF ha)
    have hsum := Finset.add_sum_erase a (fun w => ((F.erase a).filter fun b => w ∈ b).card) hv
    have hrest : ∑ w ∈ a.erase v, ((F.erase a).filter fun b => w ∈ b).card
        ≤ ∑ _w ∈ a.erase v, 2 :=
      sum_le_sum fun w hw => hg2 w (mem_of_mem_erase hw)
    rw [sum_const, card_erase_of_mem hv, ha3, smul_eq_mul] at hrest
    have hsum' : ((F.erase a).filter fun b => v ∈ b).card
        + ∑ w ∈ a.erase v, ((F.erase a).filter fun b => w ∈ b).card
        = ∑ w ∈ a, ((F.erase a).filter fun b => w ∈ b).card := hsum
    have hv2 : 2 ≤ ((F.erase a).filter fun b => v ∈ b).card := by
      omega
    have hins : (F.filter fun b => v ∈ b) = insert a ((F.erase a).filter fun b => v ∈ b) := by
      ext b
      rw [mem_filter, mem_insert, mem_filter, mem_erase]
      constructor
      · rintro ⟨hb, hvb⟩
        by_cases hba : b = a
        · left; exact hba
        · right; exact ⟨⟨hba, hb⟩, hvb⟩
      · rintro (hba | ⟨⟨_, hb⟩, hvb⟩)
        · rw [hba]; exact ⟨ha, hv⟩
        · exact ⟨hb, hvb⟩
    have hnot : a ∉ (F.erase a).filter fun b => v ∈ b := by
      intro h
      exact (mem_erase.mp (mem_filter.mp h).1).1 rfl
    rw [hins, card_insert_of_notMem hnot]
    omega
  -- hence every block through such a point is in `F`
  have hallF : ∀ a ∈ F, ∀ v ∈ a, ∀ c ∈ L3, v ∈ c → c ∈ F := by
    intro a ha v hv c hc hvc
    have hsub : (F.filter fun b => v ∈ b) ⊆ (L3.filter fun b => v ∈ b) :=
      filter_subset_filter _ hFL
    have heq := eq_of_subset_of_card_le hsub (le_trans (hdeg v) (hpt a ha v hv))
    have hmem : c ∈ L3.filter fun b => v ∈ b := mem_filter.mpr ⟨hc, hvc⟩
    rw [← heq] at hmem
    exact (mem_filter.mp hmem).1
  have hdisj : ∀ c ∈ L3, c ∉ F → Disjoint c (F.biUnion id) := by
    intro c hc hcF
    rw [Finset.disjoint_left]
    intro v hvc hvU
    rw [mem_biUnion] at hvU
    obtain ⟨a, ha, hva⟩ := hvU
    exact hcF (hallF a ha v hva c hc hvc)
  -- the members of `F` cover at least seven points
  have hU7 : 7 ≤ (F.biUnion id).card := by
    have h21 : ∑ a ∈ F, ∑ v ∈ F.biUnion id, (if v ∈ a then (1 : ℕ) else 0) = 21 := by
      have hone : ∀ a ∈ F, ∑ v ∈ F.biUnion id, (if v ∈ a then (1 : ℕ) else 0) = 3 := by
        intro a ha
        rw [← card_filter]
        have hfa : (F.biUnion id).filter (fun v => v ∈ a) = a := by
          ext v
          rw [mem_filter, mem_biUnion]
          exact ⟨fun h => h.2, fun h => ⟨⟨a, ha, h⟩, h⟩⟩
        rw [hfa]; exact h3 a (hF ha)
      rw [sum_congr rfl hone, sum_const, hF7, smul_eq_mul]
    rw [sum_comm] at h21
    have hle : ∑ v ∈ F.biUnion id, ∑ a ∈ F, (if v ∈ a then (1 : ℕ) else 0)
        ≤ ∑ _v ∈ F.biUnion id, 3 := by
      apply sum_le_sum
      intro v _
      rw [← card_filter]
      exact le_trans (card_le_card (filter_subset_filter _ hFL)) (hdeg v)
    rw [h21, sum_const, smul_eq_mul] at hle
    omega
  have hzL : z ∈ L3 := (mem_erase.mp hz).2
  have hz'L : z' ∈ L3 := (mem_erase.mp hz').2
  have hb₁F : b₁ ∉ F := fun h => (mem_erase.mp (hF h)).1 rfl
  have d1 := hdisj b₁ hb₁ hb₁F
  have d2 := hdisj z hzL hzF
  have d3 := hdisj z' hz'L hz'F
  have hW : Disjoint (b₁ ∪ z ∪ z') (F.biUnion id) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨d1, d2⟩, d3⟩
  have hWc : 7 ≤ (b₁ ∪ z ∪ z').card := by
    have e1 := card_union_add_card_inter b₁ z
    have e2 := card_union_add_card_inter (b₁ ∪ z) z'
    have i1 : (b₁ ∩ z).card ≤ 1 := hlin b₁ hb₁ z hzL (fun h => (mem_erase.mp hz).1 h.symm)
    have i2 : ((b₁ ∪ z) ∩ z').card ≤ 2 := by
      rw [union_inter_distrib_right]
      have j0 := card_union_le (b₁ ∩ z') (z ∩ z')
      have j1 : (b₁ ∩ z').card ≤ 1 :=
        hlin b₁ hb₁ z' hz'L (fun h => (mem_erase.mp hz').1 h.symm)
      have j2 : (z ∩ z').card ≤ 1 := hlin z hzL z' hz'L hzz
      omega
    have c1 := h3 z hz
    have c2 := h3 z' hz'
    omega
  have hcu := card_union_of_disjoint hW
  have hle : ((b₁ ∪ z ∪ z') ∪ F.biUnion id).card ≤ 13 := by
    have h := card_le_card (subset_univ ((b₁ ∪ z ∪ z') ∪ F.biUnion id))
    rw [card_univ, Fintype.card_fin] at h
    exact h
  omega

end E19H42BetaColor

open Finset in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  classical
  intro L L3 hsize hlin hcov hL3 h12 hb₁ex hdeg
  obtain ⟨b₁, hb₁L, hb₁4, hb3⟩ := hb₁ex
  have hL3L : L3 ⊆ L := filter_subset _ _
  have hb₁L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hT3 : ∀ a ∈ L3.erase b₁, a.card = 3 := by
    intro a ha
    rw [mem_erase] at ha
    have h1 : 3 ≤ a.card := (mem_filter.mp ha.2).2
    have h2 := hb3 a (hL3L ha.2) ha.1
    omega
  have hTc : (L3.erase b₁).card = 10 := by rw [card_erase_of_mem hb₁L3, hL3]
  have hlin3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hab => hlin a (hL3L ha) b (hL3L hb) hab
  have hirr : ∀ a ∈ L3.erase b₁, ¬ Disjoint a a := by
    intro a ha hd
    have h := hT3 a ha
    rw [disjoint_self_iff_empty] at hd
    rw [hd] at h
    simp at h
  have hdegT : ∀ a ∈ L3.erase b₁,
      3 ≤ ((L3.erase b₁).filter fun b => Disjoint a b).card := by
    intro a ha
    have haL3 := (mem_erase.mp ha).2
    have h6 := E19H42BetaColor.meet_le_six L3 hdeg a haL3 (hT3 a ha)
    have hsplit := card_filter_add_card_filter_not (s := (L3.erase b₁).erase a)
      (fun b => Disjoint a b)
    have h9 : ((L3.erase b₁).erase a).card = 9 := by rw [card_erase_of_mem ha, hTc]
    have hA : (((L3.erase b₁).erase a).filter fun b => ¬ Disjoint a b).card ≤ 6 := by
      refine le_trans (card_le_card ?_) h6
      intro b hb
      rw [mem_filter, mem_erase] at hb ⊢
      exact ⟨⟨hb.1.1, (mem_erase.mp hb.1.2).2⟩, hb.2⟩
    have hB : (((L3.erase b₁).erase a).filter fun b => Disjoint a b).card
        ≤ ((L3.erase b₁).filter fun b => Disjoint a b).card :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    omega
  rcases E19H42BetaColor.classes_or_seven (L3.erase b₁) (fun a b => Disjoint a b)
      (fun a b h => h.symm) hirr hTc hdegT with ⟨𝒞, h6, hcovC, hC⟩ | ⟨F, hFT, hF7, hFind⟩
  · obtain ⟨col, hprop, hbal⟩ := E19H42BetaColor.colouring_of_classes (L3.erase b₁)
      (fun a b => Disjoint a b) 𝒞 h6 hcovC hC
    have h4uniq : ∀ A ∈ L3, A.card = 4 → A = b₁ := by
      intro A hA h4
      by_contra hne
      have h := hb3 A (hL3L hA) hne
      omega
    have hTmem : ∀ A : ↥L3, A.1.card ≠ 4 → A.1 ∈ L3.erase b₁ := by
      intro A h
      refine mem_erase.mpr ⟨?_, A.2⟩
      intro he
      rw [he] at h
      exact h hb₁4
    obtain ⟨c3, hc3def⟩ : ∃ c3 : ↥L3 → Fin 7, ∀ A : ↥L3,
        (A.1.card = 4 → c3 A = 6) ∧ (A.1.card ≠ 4 → (c3 A).val = (col A.1).val) := by
      refine ⟨fun A => if A.1.card = 4 then (6 : Fin 7)
        else ⟨(col A.1).val, by have := (col A.1).isLt; omega⟩, ?_⟩
      intro A
      constructor
      · intro h; exact if_pos h
      · intro h
        show (if A.1.card = 4 then (6 : Fin 7)
          else ⟨(col A.1).val, by have := (col A.1).isLt; omega⟩).val = (col A.1).val
        rw [if_neg h]
    have hlt6 : ∀ A : ↥L3, A.1.card ≠ 4 → (c3 A).val < 6 := by
      intro A h
      rw [(hc3def A).2 h]
      exact (col A.1).isLt
    have hval6 : ((6 : Fin 7) : ℕ) = 6 := rfl
    refine ⟨c3, ?_, ?_, ?_⟩
    · intro A B hAB hne heq
      by_cases hA : A.1.card = 4
      · by_cases hB : B.1.card = 4
        · exact hAB (Subtype.ext ((h4uniq _ A.2 hA).trans (h4uniq _ B.2 hB).symm))
        · have h1 := hlt6 B hB
          rw [← heq, (hc3def A).1 hA, hval6] at h1
          omega
      · by_cases hB : B.1.card = 4
        · have h1 := hlt6 A hA
          rw [heq, (hc3def B).1 hB, hval6] at h1
          omega
        · have hv : (col A.1).val = (col B.1).val := by
            rw [← (hc3def A).2 hA, ← (hc3def B).2 hB, heq]
          have hd := hprop A.1 (hTmem A hA) B.1 (hTmem B hB)
            (fun he => hAB (Subtype.ext he)) (Fin.ext hv)
          exact (Finset.not_disjoint_iff_nonempty_inter.mpr hne) hd
    · intro A
      constructor
      · intro h
        by_contra hA
        have h1 := hlt6 A hA
        rw [h, hval6] at h1
        omega
      · exact (hc3def A).1
    · intro c
      by_cases hc : c = 6
      · have hsub : (univ.filter fun A : ↥L3 => c3 A = c) ⊆ {⟨b₁, hb₁L3⟩} := by
          intro A hA
          rw [mem_filter] at hA
          rw [mem_singleton]
          apply Subtype.ext
          by_contra hne
          have h4 : A.1.card ≠ 4 := fun h => hne (h4uniq _ A.2 h)
          have h1 := hlt6 A h4
          rw [hA.2, hc, hval6] at h1
          omega
        have h1 := card_le_card hsub
        rw [card_singleton] at h1
        omega
      · have hc6 : c.val < 6 := by
          have h1 := c.isLt
          have h2 : c.val ≠ 6 := fun h => hc (Fin.ext h)
          omega
        have hmap : ((univ.filter fun A : ↥L3 => c3 A = c).image Subtype.val) ⊆
            (L3.erase b₁).filter fun a => col a = ⟨c.val, hc6⟩ := by
          intro a ha
          obtain ⟨A, hA, hAa⟩ := mem_image.mp ha
          rw [mem_filter] at hA
          have h4 : A.1.card ≠ 4 := by
            intro h4
            have h := (hc3def A).1 h4
            rw [hA.2] at h
            exact hc h
          rw [← hAa, mem_filter]
          refine ⟨hTmem A h4, Fin.ext ?_⟩
          show (col A.1).val = c.val
          rw [← (hc3def A).2 h4, hA.2]
        have h1 : ((univ.filter fun A : ↥L3 => c3 A = c).image Subtype.val).card
            = (univ.filter fun A : ↥L3 => c3 A = c).card :=
          card_image_of_injective _ Subtype.val_injective
        have h2 := card_le_card hmap
        have h3 := hbal ⟨c.val, hc6⟩
        omega
  · exfalso
    have hrest : ((L3.erase b₁) \ F).card = 3 := by
      have h := card_sdiff_add_card_eq_card hFT
      omega
    obtain ⟨z, hz, z', hz', hzz⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((L3.erase b₁) \ F).card)
    exact E19H42BetaColor.no_seven L3 hlin3 hdeg b₁ hb₁L3 hb₁4 F hFT hF7 hT3 hFind z z'
      (mem_sdiff.mp hz).1 (mem_sdiff.mp hz').1 (mem_sdiff.mp hz).2 (mem_sdiff.mp hz').2 hzz
