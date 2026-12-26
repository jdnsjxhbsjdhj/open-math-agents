import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R2

open EuclideanGeometry Finset
open scoped Classical

private theorem lowFiberCard {α β : Type*} (W : Finset α) (f : α → β)
    (havg : W.card ≤ 2 * (W.image f).card) :
    W.card ≤ 4 * (W.filter fun p => (W.filter fun q => f q = f p).card ≤ 2).card := by
  let P := W.image f
  let fiber (b : β) := W.filter (fun p => f p = b)
  let G := P.filter (fun b => (fiber b).card ≤ 2)
  let B := P.filter (fun b => ¬ (fiber b).card ≤ 2)
  let W₀ := W.filter (fun p => (fiber (f p)).card ≤ 2)
  have hsum : W.card = ∑ b ∈ P, (fiber b).card :=
    card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem f hx)
  have hpartition : G.card + B.card = P.card := card_filter_add_card_filter_not (s := P) _
  have hsplit : (∑ b ∈ G, (fiber b).card) + (∑ b ∈ B, (fiber b).card) = W.card := by
    rw [hsum]
    exact sum_filter_add_sum_filter_not _ _ _
  have hG : G.card ≤ ∑ b ∈ G, (fiber b).card := by
    calc
      G.card = ∑ _ ∈ G, 1 := by simp
      _ ≤ _ := sum_le_sum fun b hb => by
        obtain ⟨p, hp, hpb⟩ := mem_image.1 (mem_filter.1 hb).1
        exact card_pos.2 ⟨p, mem_filter.2 ⟨hp, hpb⟩⟩
  have hB : 3 * B.card ≤ ∑ b ∈ B, (fiber b).card := by
    calc
      3 * B.card = ∑ _ ∈ B, 3 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun b hb => by
        have hb' := (mem_filter.1 hb).2
        omega
  have hgood : G.card ≤ W₀.card := by
    calc
      _ ≤ (W₀.image f).card := by
        apply card_le_card
        intro b hb
        obtain ⟨hbP, hbG⟩ := mem_filter.1 hb
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hbP
        exact mem_image_of_mem _ (mem_filter.2 ⟨hp, hbG⟩)
      _ ≤ _ := card_image_le
  change W.card ≤ 2 * P.card at havg
  change W.card ≤ 4 * W₀.card
  omega

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R2.H1 := by
  classical
  intro S W q hWS hq hW havg
  let f (p : ℝ²) := line[ℝ, q, p]
  have hfilter (p : ℝ²) :
      W.filter (fun x => f x = f p) = W.filter (fun x => x ∈ f p) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, he⟩
      exact ⟨hx, he ▸ right_mem_affineSpan_pair ℝ q x⟩
    · rintro ⟨hx, hxp⟩
      exact ⟨hx, affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ q p) hxp (hW x hx).1.symm⟩
  let W₀ := W.filter (fun p => (W.filter (fun x => x ∈ f p)).card ≤ 2)
  refine ⟨W₀, filter_subset _ _, ?_, ?_⟩
  · have h := lowFiberCard W f havg
    simpa only [hfilter] using h
  · intro p hp
    obtain ⟨hpW, hp₂⟩ := mem_filter.1 hp
    refine ⟨hp₂, ?_⟩
    by_contra h
    push Not at h
    have hsub : S.filter (fun x => x ∈ f p) ⊆ insert q (W.filter (fun x => x ∈ f p)) := by
      intro x hx
      obtain ⟨hxS, hxp⟩ := mem_filter.1 hx
      by_cases hxq : x = q
      · exact mem_insert.2 (Or.inl hxq)
      · have hxW : x ∈ W := by
          by_contra hxW
          exact h x (mem_sdiff.2 ⟨hxS, hxW⟩) hxq hxp
        exact mem_insert_of_mem (mem_filter.2 ⟨hxW, hxp⟩)
    have h4 : (S.filter (fun x => x ∈ f p)).card = 4 :=
      OMA.R_Erdos101_erdos_101_R1.four_points (hW p hpW).2
    have hle := (card_le_card hsub).trans (card_insert_le _ _)
    omega
