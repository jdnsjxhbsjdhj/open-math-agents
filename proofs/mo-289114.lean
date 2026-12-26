import OMAStatements.S_mo_289114

theorem OMA.solution : type_of% @OMA.S_mo_289114.main := by
  intro q T hT G
  have dc : ∀ S : Finset (Finset (Fin (3*q))),
      ∑ i : Fin (3*q), (S.filter (fun t => i ∈ t)).card = ∑ t ∈ S, t.card := by
    intro S
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.card_filter]
    simp
  constructor
  · rintro ⟨C, hCT, hC⟩
    have h1 : ∑ t ∈ C, t.card = 3 * q := by
      rw [← dc C]
      simp [hC]
    have h2 : ∑ t ∈ C, t.card = 3 * C.card := by
      rw [Finset.sum_congr rfl (fun t ht => hT t (hCT ht))]
      simp [mul_comm]
    refine ⟨C, fun t ht => Finset.mem_union_left _ (hCT ht), by omega, fun _ => 1, ?_⟩
    intro i
    have := hC i
    rw [← Finset.sum_filter, Finset.sum_const, this]
    simp
  · rintro ⟨S, hSG, hSq, a, ha⟩
    have hcov : ∀ i, 1 ≤ (S.filter (fun t => i ∈ t)).card := by
      intro i
      by_contra hlt
      have h0 : (S.filter (fun t => i ∈ t)) = ∅ := by
        apply Finset.card_eq_zero.mp; omega
      have := ha i
      rw [← Finset.sum_filter, h0] at this
      simp at this
    have hle : ∀ t ∈ S, t.card ≤ 3 := by
      intro t ht
      rcases Finset.mem_union.mp (hSG ht) with h | h
      · rw [hT t h]
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
        simp
    have hsum : ∑ t ∈ S, t.card ≤ 3 * S.card := by
      calc ∑ t ∈ S, t.card ≤ ∑ t ∈ S, 3 := Finset.sum_le_sum hle
        _ = 3 * S.card := by simp [mul_comm]
    have hlow : 3 * q ≤ ∑ i : Fin (3*q), (S.filter (fun t => i ∈ t)).card := by
      calc 3 * q = ∑ i : Fin (3*q), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hcov i)
    rw [dc S] at hlow
    have hone : ∀ i, (S.filter (fun t => i ∈ t)).card = 1 := by
      have heq : ∑ i : Fin (3*q), 1 = ∑ i : Fin (3*q), (S.filter (fun t => i ∈ t)).card := by
        rw [dc S]; simp; omega
      intro i
      exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => hcov i)).mp heq i (Finset.mem_univ i)).symm
    have h3 : ∑ t ∈ S, 3 = ∑ t ∈ S, t.card := by
      simp; omega
    have hall : ∀ t ∈ S, t.card = 3 := by
      intro t ht
      exact ((Finset.sum_eq_sum_iff_of_le hle).mp h3.symm t ht)
    refine ⟨S, ?_, hone⟩
    intro t ht
    rcases Finset.mem_union.mp (hSG ht) with h | h
    · exact h
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      have := hall _ ht
      simp at this
